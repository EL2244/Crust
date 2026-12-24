import MoulinUnaided.Proof.Majority.Claim
import MoulinUnaided.Whole.Commit.Check
import MoulinUnaided.Whole.Commit.Seed
import MoulinUnaided.Whole.KeyTests
import MoulinUnaided.Whole.Leak
/-! # Real commitments to check shares, under keys named at the final check

This module defines the game after the final check with real commitments to check shares in Reveal and Zero. Each run
that passes the final check gets commitment keys of its own for the set S of old parties, and a call of the final
check that names no keys gets an empty reply. The ideal preprocessing F_prep serves the runs, and the simulator talks
to the ideal signer F_sign. Beyond the protocol, the adversary receives a value that gives keys and trapdoors for each
name, and it names keys by those names at the final check. -/
open Moulin Moulin.Engine Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Face After draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Value Bits Opens Bound com sigma fit gap)
open MoulinUnaided.Whole.SeedLayer (Taking pulled lower Narrow)
open MoulinUnaided.Whole.CheckLayer (Reading reading valued up Reply Low Log net look ran held retag waived Inner Notes padded simulated)
open scoped ENNReal
open _root_.Common (Layer Nothing onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α τ Q ι Y : Type} {R : Q → Type}

variable (β : ℕ → Reading G)
/-- The tag `t`, updated by `CheckLayer.upTag` with the reading that `β` gives for the run of `t`. -/
def upTag (t : Box.Tag G) : Box.Tag G := CheckLayer.upTag (β t.2.1) t
def lift (s : Box.State G) : Box.State G := { s with
  place := fun r j => upMember (β r) (s.place r j), requests := s.requests.map fun a => upWave (β a.run) a
  tags := s.tags.map (upTag β) }

variable (K : ℕ → ComKeys (eng G))
/-- The party steps with keys `K` and readings `β` for each run. A message to an honest party runs `CheckLayer.takes` with the
keys, the reading, and the set S of old parties of its run. A message to a corrupt party gets an empty reply. Relayed messages
get the reading of their run added, a view of the state gets it removed, and other calls pass on unchanged. -/
def layer : (x : Join.Ask G) → CheckLayer.Log G → Prog (CheckLayer.Low G) Low.Reply (CheckLayer.Reply x × CheckLayer.Log G)
  | .up ⟨.net r j y, _⟩, log => if j ∈ G.C then pure (((none, none), []), log) else do
    let v : PadLayer.Reply (look (G := G)) ← call (Low.pass look)
    takes (β r) (K r) r j y (v.1.1 r j) (← call (Low.seats r)) log
  | .up ⟨.relay r j L, h⟩, log => (fun m => ((m, []), log)) <$> call (Low.pass (.up ⟨.relay r j (L.map (up (β r))), h⟩))
  | .up ⟨.look, _⟩, log => (fun v : PadLayer.Reply (look (G := G)) => ((((fun r j => (v.1.1 r j).map (up (-β r)),
      v.1.2.1.map fun a => (a.1, a.2.1, a.2.2.map (up (-β a.2.1))), v.1.2.2.map (upTag (-β))), v.2), []), log)) <$> call (Low.pass look)
  | x, log => (fun m => ((m, []), log)) <$> call (Low.pass x)

/-- The server with real commitments. A commitment of party `j` in run `r` adds fresh noise to the party's held value and
commits to the digits that `sigma` gives for the sum under key `K r j`, with fresh uniform bits. An opening writes the stored value into the newest tag of the
state of `h`, and it returns the stored value
and bits. With `text = true`, the set S comes from the state of `h` and waivers act on it; otherwise the set S comes from
the notes and waivers change nothing. -/
def commits (text : Bool) (h : CheckLayer.Inner G τ R) : (x : CheckLayer.Low G) → Notes G × τ → Prog Q R (x.Reply × Notes G × τ)
  | .pass x, (n, w) => (fun r => (r.1, (if text then n.1 else ran x r.1 n.1, n.2), r.2)) <$> h.answer x w
  | .seats r, (n, w) => pure (if text then (h.get w).runs[r]?.elim ∅ (·.parties) else n.1.getD r ∅, n, w)
  | .commit r j, (n, w) => do
    let σ := held ((h.get w).place r j).stage + (← sample (h.noise w r j)); let b ← sample (unif Bits)
    pure (com (K r j) (sigma (coords σ)) b, (n.1, update n.2 r (update (n.2 r) j (σ, b))), w)
  | .opening r j _, (n, w) => pure (n.2 r j, n, h.put w (retag (h.get w) (n.2 r j).1))
  | .waive r j l, (n, w) => pure ((), n, if text then h.put w (waived (h.get w) r j l) else w)
/-- The party steps of `layer`, served by `commits`. The state holds the log, the notes, and the state of `h`. -/
def host (text : Bool) (h : CheckLayer.Inner G τ R) (x : Join.Ask G) (z : CheckLayer.Log G × Notes G × τ) : Prog Q R (CheckLayer.Reply x × CheckLayer.Log G × Notes G × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer β K x z.1).serve (commits K text h) z.2
/-- For each run that passed the final check, in order, the set S of old parties and the name of its keys. -/
abbrev Rings (G : Box.Setup) (ι : Type) := List (Finset (Box.Party G) × ι)
/-- The keys of run `r`. At parties of the run's set S, they are the keys that `key` gives for the run's name. They are
zero at other parties and for runs that are not in `l`. -/
def Rings.keys (l : Rings G ι) (key : ι → ComKeys (eng G)) (r : ℕ) : ComKeys (eng G) :=
  fun j => l[r]?.elim 0 fun y => if j ∈ y.1 then key y.2 j else 0
/-- This serves calls that may name keys through `h`, which reads the list of keys kept so far. A call of the final check
that names no keys gets an empty reply and changes nothing. If the call names `i` and passes, the set S of old parties
and `keep` of S and `i` join the list. Other calls ignore the name. -/
def naming (h : Rings G ι → (x : Join.Ask G) → τ → Prog Q R (CheckLayer.Reply x × τ)) (keep : Finset (Box.Party G) → ι → ι) :
    (x : Join.Ask G × Option ι) → Rings G ι × τ → Prog Q R (CheckLayer.Reply x.1 × Rings G ι × τ)
  | (.gate .., none), z => pure ((none, []), z)
  | (.gate sid a u out, some i), z => (fun r => (r.1, if r.1.1.isSome then z.1 ++ [(a.t.old, keep a.t.old i)] else z.1, r.2)) <$>
      h z.1 (.gate sid a u out) z.2
  | (x, _), z => (fun r => (r.1, z.1, r.2)) <$> h z.1 x z.2
/-- The keys `k` at the parties of `P`, and zero at all other parties. -/
def only (P : Finset (Box.Party G)) (k : ComKeys (eng G)) : ComKeys (eng G) := fun j => if j ∈ P then k j else 0

/-- The state of the game. It holds the set S of old parties and the keys of each run that passed the final check, the
log, the notes, and the state of `PadLayer.padded`. -/
abbrev Post (G : Box.Setup) := Rings G (ComKeys (eng G)) × CheckLayer.Log G × Notes G × PadLayer.State G
/-- The game after the final check with pads and real commitments, where `pads` goes to `PadLayer.padded` and `PadLayer.enter`. Each
run that passes the final check keeps its named keys, restricted to its set S of old parties. Honest parties commit
under those keys, and no values from commitments are read. The outcome is `last` on the final state. -/
def bound (pads : Bool) (last : α → Box.State G → X Bool) : Taking (CheckLayer.face G) α :=
  ⟨Post G, Ora, Ora.Ans, Ora.law, (fun y => (((), y.1), [], start y.2)) <$> (PadLayer.padded pads last).init,
    naming (fun l => host 0 (l.keys id) true CheckLayer.padded) only,
    fun v e z => (fun r => (r.1, if r.1.isSome then z.1 ++ [(e.t.old, only e.t.old v.2)] else z.1, z.2.1, z.2.2.1, r.2)) <$>
      PadLayer.enter pads v.1 e z.2.2.2, fun b z => last b z.2.2.2.w.1⟩
variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
/-- An adversary of the games in this module. It receives a value of type `Y`, makes calls that may name keys by a name in
`ι`, and returns an `α`. The same adversary runs in the game with the ideal preprocessing F_prep and against the
simulator for the ideal signer F_sign. -/
abbrev Caller (G : Box.Setup) (ι Y α : Type) := Y × Unit → Prog (Join.Ask G × Option ι) (fun x => CheckLayer.Reply x.1) α
def chance (last : α → Box.State G → X Bool) (B : Caller G ι Y α) : ℝ := (pulled (bound false last) ring k).ideal.chance B

/-- The reading of each run: what the trapdoor for the name of its keys in `ring y` reads. It is zero for runs that are
not in `l`. -/
def Rings.values (l : Rings G ι) (y : Y) (r : ℕ) : Reading G := l[r]?.elim 0 fun z => reading (ring y z.2).2
def opensLate : (x : CheckLayer.Low G) → List (Finset (Box.Party G)) × (ℕ → Box.Party G → Value) →
    Prog (Join.Ask G ⊕ Empty) (Two PadLayer.Reply Nothing) (x.Reply × List (Finset (Box.Party G)) × (ℕ → Box.Party G → Value))
  | .opening r j σ, n => (fun b => ((σ, b), n)) <$> sample (fit (K r j) (sigma (coords σ)) (n.2 r j))
  | x, n => CheckLayer.opensLate 0 x n
def late : Layer (Y × Unit) (fun x : Join.Ask G × Option ι => CheckLayer.Reply x.1) α Unit (PadLayer.Reply (G := G)) α :=
  ⟨Y × Rings G ι × CheckLayer.Log G × List (Finset (Box.Party G)) × (ℕ → Box.Party G → Value), Empty, Nothing, fun z => z.elim,
    fun _ => (fun y => ((y, ()), y, [], [], [], 0)) <$> draws k,
    fun x z => (fun r => (r.1, z.1, r.2)) <$> naming (fun l x w => let K := l.keys (ring z.1 · |>.1)
      (fun r => (r.1.1, r.1.2, r.2)) <$> (layer (l.values ring z.1) K x w.1).serve (opensLate K) w.2) (fun _ i => i) x z.2,
    fun b _ => pure b⟩
/-- A simulator for the ideal signer F_sign. It draws a value by `k`, gives it to the adversary, and serves each call by
`simulated`. It uses real commitments under the named keys and readings from their trapdoors, and it ends with `out`. -/
def own (out : α → Sim G → Box.Boxed Output) :
    Layer (Y × Unit) (fun x : Join.Ask G × Option ι => CheckLayer.Reply x.1) α Unit Proof.Box.Call.Reply Output :=
  ⟨Y × Rings G ι × CheckLayer.Log G × Notes G × PadLayer.Kept G × Sim G, Empty, Nothing, fun z => z.elim,
    fun _ => (fun y => ((y, ()), y, [], start (([], fun _ => (∅, 0)), .init))) <$> draws k,
    fun x z => Box.below ((fun r => (r.1, z.1, r.2)) <$> naming (fun l =>
      host (l.values ring z.1) (l.keys (ring z.1 · |>.1)) false simulated) (fun _ i => i) x z.2),
    fun b z => Box.below (out b z.2.2.2.2.2)⟩

def Good (ε : ℝ) : Prop := 0 ≤ ε ∧ (∀ y ∈ (distM 0 k).support, ∀ i, Bound (ring y i)) ∧
  ∃ γ : Y → ℝ≥0∞, (∀ y i ρ, ∑ j ∈ G.on ρ \ G.C, .ofReal (gap ((ring y i).1 j)) ≤ γ y) ∧
    mean (distM 0 k) γ ≤ .ofReal ε
def hides (G : Box.Setup) (ε : ℝ) : ℝ := (2 * G.R + G.B + 2 * G.Rh) * ε
def Carried : Prop := ∀ (G : Box.Setup) (α : Type) (last : α → Box.State G → X Bool),
  (∀ B, (tops (bound true last)).chance B = (tops (bound false last)).chance B) ∧ Narrow (bound false last) ∧
  (bound false last).ideal.Profile (Ask.isOra ·.1) (fun _ => false) (fun _ => 1) ∧
  ∀ (ι Y : Type) (ring : Y → ι → _) k, Maj.Unread (pulled (bound false last) ring k) ∧
    (G.Ok → (∀ t, t.Ok → (placing (kindOf (G := eng G) t)).Ok (kindOf t)) →
      (pulled (bound false last) ring k).IdealRules (layoutOf placing G.cls))
def Unlisted (last : α → Box.State G → X Bool) : Prop := ∀ β b s, last b (lift β s) = last b s
def Hidden : Prop := ∀ (G : Box.Setup) (α ι Y : Type) ring k ε (last : α → Box.State G → X Bool) (B : Caller G ι Y α),
  Good ring k ε → Unlisted last → chance ring k last B ≤ (PadLayer.padded false last).ideal.chance ((late ring k).run B) + hides G ε
def Simulated : Prop := ∀ (G : Box.Setup) (ι Y : Type) ring k ε, G.Ok → Good ring k ε →
  (∀ B : Caller G ι Y Claim, (PadLayer.padded false (Box.verdict Unmet)).ideal.chance ((late ring k).run B) ≤
    (Proof.Box.signs G.caps).chance ((own ring k fun o m => pure (Sim.last o m)).run B) + checks G + hides G ε) ∧
  ∀ B : Caller G ι Y Leak, (PadLayer.padded false leaked).ideal.chance ((late ring k).run B) ≤
    (Proof.Box.signs G.caps).chance ((own ring k Sim.leak).run B) + checks G + 1 / q ^ 1280 + hides G ε
def Passing : Prop := ∀ (G : Box.Setup) (α ι Y : Type) (ring : Y → ι → _) k, let o : Join.Ask G × Option ι → Bool := (Ask.isOra ·.1);
  (let L := late (G := G) (α := α) ring k;
    (∃ ans, L.Reads o Ask.isOra (fun _ => ()) ans id) ∧
    L.Steps o (Sum.elim Ask.isOra fun _ => true) (fun _ => True) 0 ∧
    L.Steps o (onBelow (!·.isOra)) (fun _ => True) 2) ∧
  (∀ out : α → Sim G → Box.Boxed Output, (∀ c b m, Law.Calls c (out b m) 1) → let L := own ring k out;
    (∃ ans, L.Reads o Proof.Box.Call.isOra (fun _ => ()) ans id) ∧
    L.Steps o (Sum.elim Proof.Box.Call.isOra fun _ => true) (fun _ => True) (131 * 1024) ∧
    L.Steps o (onBelow (!Proof.Box.Call.isOra ·)) (fun _ => True) (131 * 32)) ∧
  Unlisted (Box.verdict (G := G) Unmet) ∧ Unlisted (Box.verdict (G := G) Unsigned) ∧ Unlisted (brokenAt (G := G)) ∧
  Unlisted (leaked (G := G)) ∧ Unlisted (unfitAt (G := G))
end MoulinUnaided.Whole.CheckKeys
