import ExactSeeds.Robust.Statement.Parties
import ExactSeeds.Robust.Statement.Simulator
/-! # The robust form on points: the simulator and the claims

The simulator answers for the honest holders with the help of `Robust.host`, the ideal engine of `Statement.Protocol`. It keeps the order of
acts of the parties. It reads the known streams, the named points of `C⁺` on carried wires, and the points of `C` on all else, with those of
`C⁺` on the key at bare places. It has no key and no hidden stream, and only values that the ideal engine shows. It calls `H'` as the parties
do, reads none of the adversary's calls and sets no answer. It runs the adversary once, and passes its calls on.

A place under a word *completes* at the honest message number `D + 1` under one digest, for `D = |O| - |σ| - |C ∩ O|`. Earlier messages are
uniform. At a completion the true reply is uniform at a masked place, and the ideal engine shows it at an open place. Later points follow
by interpolation. A bare point is the point of the polynomial through the value shown and the points of `C⁺`. In a tally each entry is
uniform but the last, which makes the honest sum the known offset in each ring where all rows are true. A party passes only if its
test passes and it may pass. Accounts are simulated as in `RobustTools`.

The claims follow Theorem 1 of `proofs/exact-robust.md`, for runs over ideal batches. `Realizes` bounds the statistical distance of results and
records, and `ToValues` and `OnPoints` follow. The ideal engine shows more than the functionality of that file, as `Robust/Statement/Protocol`
lists. The reduction decides `Admits`, `Capped` and the look-ups in the table of `H'` on whole functions, and in `OnPoints` the profile's predicate for
messages. No cost is counted for this.

**Not covered here:** the terms for keys and the PRF and for signatures on summaries, batches in rounds, key generation, naming and
progress, soundness of accounts, certificates, adaptive corruption, quantum calls and running time. `Robust/Statement/Standard` has
approvals, counts of calls, premises and sizes. The claims of this file would also hold for parties that never reach Release or never
give an account. That honest runs sign and accounts end is not claimed in this file. -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common Common.Regularity
open RobustTools (Committing Checks Accounting Veiling veil)
open Shares (Rg)
open Protocol (Val)
open scoped BigOperators

namespace Engine
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
variable (G) in
/-- What the simulator keeps: the messages by digest and sender, the true reply at each place that has completed, the tallies, and the
answers on summaries. -/
structure Log where
  (sent : G.Dg → G.H → Option G.Packet) (record : Name → G.One) (tally : G.tallies.State) (said : G.accounts.veils.Said)
def Log.start : G.Log := ⟨fun _ _ => none, 0, .start _, fun _ _ _ => none⟩
/-- The points of a holder from named points and known streams alone. These are its true points if it is corrupt. -/
def Mem.store (m : G.Mem ρ) (l : G.H) : G.Store := Engine.store (m.named l) m.streams l

section Simulator
variable (A : Mat) (t : Vec 6 Fq) (m : G.Mem ρ) (x : G.Log) (v : G.Sight) (j : G.H)
/-- The honest online parties that have sent under the digest of the view. -/
def Log.earlier : Finset G.H := {l ∈ v.O \ G.corrupt | x.sent v.g l ≠ none}
/-- All honest online parties but `j` have sent under it. -/
def Log.Last : Prop := ∀ l ∈ (v.O \ G.corrupt).erase j, x.sent v.g l ≠ none
/-- The message of `j` completes the element. A bare place shows with each honest point. -/
def Log.Completes {c : Rg} : G.Elem c → Prop
  | .packed n => #(x.earlier v) = RobustTools.room v.O (v.zone t (.packed n : G.Elem c)) G.corrupt
  | .bare _ => True
  | _ => x.Last v j
/-- It completes the place. -/
def Log.Ends (a : Fin G.most) : G.Spot → Prop
  | .plain c y => ∃ e : G.Elem c, (a, y) ∈ v.places t e ∧ x.Completes t v j e
  | y => v.Holds t a y ∧ x.Last v j
/-- The errors at Fetch: replies less true replies. Among `3f + 1` Shift does not read these wires. -/
def Log.errors (s : G.Seen) (side : Bool) : PerSlot (ℕ → Fp) := fun P i h =>
  if k : v.full = false ∧ OnSide side P ∧ i < Γ.σ.count P ∧ h < P.height then
    s.got (.plain .short (.fetch ⟨P, i, k.2.2.1⟩ ⟨h, k.2.2.2⟩)) - x.record s.name (.plain .short (.fetch ⟨P, i, k.2.2.1⟩ ⟨h, k.2.2.2⟩))
  else 0
/-- The rows of the test in this ring are true, and so are its levels and its places of Open if it folds. -/
def Log.Sound (y : G.Test) (c : Rg) : Prop :=
  (∀ i z, y.covers i c z → x.record (y.seen i).name (.plain c z) = (y.seen i).got (.plain c z)) ∧
  (y.Folds c → (∀ n i, x.record (y.seen 0).name (.level y.au c n i) = (y.seen 0).got (.level y.au c n i)) ∧
    ∀ s, x.record (y.seen 0).name (.opened y.au c s) = (y.seen 0).got (.opened y.au c s))
/-- The true replies, from what the ideal engine has shown on each attempt and uniform values `u` at masked places. -/
def truth (shown : Fin G.most → Robust.Answer ρ) (u : G.Msg) : G.Msg := fun a =>
  let value : Val := match shown a with | .value y => y | _ => .residues 0
  fun
  | .plain .two (.top k i) => match shown a with | .tops w => Shares.bitOf (w k) i | _ => 0
  | .plain .two (.mark s) => match value with | .marks φ => φ s.1 s.2 | _ => 0
  | .plain .short (.shift s) => match value with | .shifts y => y s.1 s.2 | _ => 0
  | .plain .long (.low k) | .plain .long (.band k) => match value with | .residues y => y k | _ => 0
  | .plain .long (.release i) => match shown a with | .response z => z i | _ => 0
  | y => u a y
/-- The message of `j` and the new log, from the true replies `τ` and uniform points `u`. -/
def Log.forms (τ : G.Msg) (u : G.Packet) : G.Packet × G.Log :=
  let record : Name → G.One := fun name y =>
    if h : ∃ a : Fin G.most, (v.seen a).name = name ∧ x.Ends t v j a y then τ h.choose y else x.record name y
  let known (l : G.H) := v.message A t l (m.store l)
  let lead := record ((v.folding t).seen 0).name
  let msg : G.Packet := fun c e =>
    let value (y) := v.factor t y e * G.up c (record (v.seen y.1).name (.plain c y.2))
    let before (l : G.H) := (x.sent v.g l).getD 0 c e
    let last (total : e.P) := if x.Last v j then total - ∑ l ∈ G.corrupt ∩ v.O, known l c e - ∑ l ∈ x.earlier v, before l else u c e
    if v.Sends t e then
      match e, value, before, last with
      | .packed n, value, before, _ =>
        if #(x.earlier v) < RobustTools.room v.O (v.zone t (.packed n : G.Elem c)) G.corrupt then u c (.packed n) else
          RobustTools.extend (G.slots c) (v.zone t (.packed n : G.Elem c)) (fun s => ∑ y ∈ v.places t (.packed n) with v.home c y = s, value y)
            (G.corrupt ∩ v.O ∪ x.earlier v) (fun l => if l ∈ G.corrupt then known l c (.packed n) else before l) j
      | .summed n, value, _, last => last (∑ y ∈ v.places t (.summed n), value y)
      | .bare z, value, _, _ => ∑ y ∈ v.places t (.bare z),
          (G.pts c).fill ((G.slots c).a (v.home c y)) G.plus.1 (value y) (known · c (.bare z)) j
      | .level n i, _, _, last => last (lead (.level v.au c n i))
      | .opened s, _, _, last => last (lead (.opened v.au c s))
    else 0
  (msg, { x with sent := update x.sent v.g (update (x.sent v.g) j (some msg)), record := record })
variable {Q : Type} {R : Q → Type} (ideal : Robust.Ask Γ ρ → Prog Q R (Robust.Answer ρ)) (oracle : (z : G.Hash) → Prog Q R z.Ans)
/-- What the ideal engine shows on the attempt at position `a` in this round. -/
def Log.shows (last : Robust.Answer ρ) (a : ℕ) : Prog Q R (Robust.Answer ρ) :=
  match v.task, v.step t with
  | .run .., .top => if v.Active a then ideal (.top (v.seen a).name) else pure .refused
  | .run r _, .shift side =>
    if v.Active a ∧ x.Last v j ∧ v.Ends t then ideal (.look r v.view a (x.errors v (v.seen a) side)) else pure .refused
  | .run r _, .mark _ => if v.Active a ∧ x.Last v j then ideal (.look r v.view a 0) else pure .refused
  | _, _ => pure last
/-- The simulator. -/
def simulator : G.Side ρ Q R G.Log :=
  let code {α : Type} (p : G.tallies.Code α) : Prog Q R α := p.via fun z => oracle (.tally z)
  { rules y x := (·, x) <$> ideal y
    sends m j v last x := do
      let shown ← each G.most fun a => x.shows t v j ideal last a
      pure (x.forms A t m v j (truth shown (← sample (unif G.Msg))) (← sample (unif G.Packet)))
    commits m j v y x := if x.tally.Open v.g j (v.frame y) then
      (fun r => (r.1, { x with tally := r.2 })) <$> code (x.tally.draw v.g j (v.frame y) fun c =>
        if x.Sound y c then some (-∑ l ∈ G.corrupt ∩ v.O, v.entry A y l (m.store l) c, ⊥) else none) else pure (none, x)
    reveals j g root x := pure ((x.tally.reveal g j root).1, { x with tally := (x.tally.reveal g j root).2 })
    passes j g E x := (fun r => (r.1, { x with tally := r.2 })) <$> code (x.tally.test g True j E)
    proves _ _ st S x := (·, x) <$> Checks.talk S (fun r g e => oracle (.fold r g e)) (fun t => sample (Accounting.drawn S t))
      (Checks.depth S + 2) st []
    answers m l y sm x := do
      let z := x.said.next y.j sm l (fun i c => y.Δ c (m.store i, cells m.streams i c) +
        veil (G.ptsK c) ((G.slotsK c).a 0) y.j (m.streams.veil y.j sm c) i) (← sample (unif G.accounts.veils.Vals))
      pure (z, { x with said := x.said.note y.j sm l z }) }
end Simulator

variable (G ρ) (W : World)
/-- A program with the simulator behind it. It calls the oracles of the world and the ideal engine, and it calls `H'`. -/
def through {α : Type} (pk : Online.Key) (B : G.Caller ρ W α) :
    Prog ((W.Q ⊕ Robust.Ask Γ ρ) ⊕ G.Hash) (Two (Two W.R fun _ => Robust.Answer ρ) Hash.Ans) α :=
  let out (z : W.Q ⊕ Robust.Ask Γ ρ) := call (R := Two (Two W.R fun _ => Robust.Answer ρ) (Hash.Ans (G := G))) (Sum.inl z)
  let oracle (z : G.Hash) := call (R := Two (Two W.R fun _ => Robust.Answer ρ) Hash.Ans) (Sum.inr z)
  Prod.fst <$> B.serve (front (fun y => out (.inl y)) oracle (fun x => (W.hash x).via fun y => out (.inl y)) pk
    (simulator pk.1.2 pk.2 (fun y => out (.inr y)) oracle)) (Mem.start G ρ, Log.start)
/-- The same program as a program of the ideal engine, with `H'` as a table of uniform answers. -/
def simulated {α : Type} (pk : Online.Key) (B : G.Caller ρ W α) : Prog (W.Q ⊕ Robust.Ask Γ ρ) (Two W.R fun _ => Robust.Answer ρ) α :=
  aside G.uniform (G.through ρ W pk B)
/-- The forger of the game over the ideal engine. -/
def toValues (B : G.Forger ρ W) : Robust.Forger W Γ ρ := fun pk => G.simulated ρ W pk (B pk)
variable {ρ} in
/-- A program against the ideal engine, under the key `s`. -/
def onValues {α : Type} (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (B : Prog (W.Q ⊕ Robust.Ask Γ ρ) (Two W.R fun _ => Robust.Answer ρ) α) : W.Prog (Ends ρ α) :=
  (fun y => (y.1, y.2.signed, y.2.given, y.2.values)) <$>
    B.serve (host Γ ρ C cap (fun y => call y) W.hash (a, image a.2 s) (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ))

/-! ## Counts and the bound -/

/-- The adversary's own calls of `H'` on names and chains, on commitments, on roots and on summaries; the steps of honest parties (starts,
audits and replies); offers; replies with a root and with a list; accounts and answers. -/
structure Counts where (chains leaves tops summaries steps offers roots lists accounts answers : ℕ)
variable {G ρ W} in
/-- The program keeps to the counts. -/
structure Counts.Bound (n : Counts) {α : Type} (B : G.Caller ρ W α) : Prop where
  chains : B.Calls (fun | .inl (.inr (.name _)) | .inl (.inr (.audit _)) | .inl (.inr (.chain ..)) => true | _ => false) n.chains
  leaves : B.Calls (fun | .inl (.inr (.tally (.commit ..))) => true | _ => false) n.leaves
  tops : B.Calls (fun | .inl (.inr (.tally (.root ..))) => true | _ => false) n.tops
  summaries : B.Calls (fun | .inl (.inr (.summary _)) => true | _ => false) n.summaries
  steps : B.Calls (fun | .inr (.start ..) | .inr (.audit ..) | .inr (.reply ..) => true | _ => false) n.steps
  offers : B.Calls (fun | .inr (.offer _) => true | _ => false) n.offers
  roots : B.Calls (fun | .inr (.reply _ _ _ _ (some _) _) => true | _ => false) n.roots
  lists : B.Calls (fun | .inr (.reply _ _ _ _ _ (some _)) => true | _ => false) n.lists
  accounts : B.Calls (fun | .inr (.account ..) => true | _ => false) n.accounts
  answers : B.Calls (fun | .inr (.answer ..) => true | _ => false) n.answers
/-- The calls that give weights and coins. Each step of an honest party makes one at most. -/
def Counts.calls (n : Counts) : ℕ := n.chains + n.steps
/-- The calls that may hold the salt of another party. -/
def tries (n : Counts) : ℕ := n.leaves + Γ.N * n.lists
/-- `Q_h`: all these calls, the digests named in them, and the digests of offers. A name that an honest party hashes holds at most `2 most` or
10 digests, and a call on a root holds `N`. -/
def all (n : Counts) : ℕ := (11 + 2 * G.most) * n.calls + n.offers + (tries (Γ := Γ) n + n.steps + (Γ.N + 1) * (n.tops + n.lists) + n.roots) +
  (n.summaries + n.accounts + n.answers)
/-- The chance that the coins of one call hide a false reply. -/
def perCall : ℝ := 14 / Fintype.card (G.K .two) + 14 / Fintype.card (G.K .short) + 2 / Fintype.card (G.K .long)
/-- The error `ε_run` of section 2 of `proofs/yedoma.md`, where the tests `Q_t` are the roots that honest parties take, and the term for
salts of Lemma T. -/
def bound (n : Counts) : ℝ :=
  3 * G.all n ^ 2 / Fintype.card G.Dg + n.roots / G.least + n.calls * G.perCall + tries (Γ := Γ) n / Fintype.card G.Salt
/-- The profile and the engine are valid, and `C⁺` holds `C`. -/
structure Fits : Prop where
  profile : Γ.Valid
  engine : G.Valid
  corrupt : G.corrupt ⊆ G.plus.1
end Engine
open Engine

/-! ## The claims -/

/-- **Theorem 1, for runs over ideal batches.** Under each hash, matrix and key, a program gets the same result from the holders on points
as from the simulator over the ideal engine, with the same signed messages, given pairs and drawn values, within `bound`. -/
def Realizes : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (α : Type) (B : G.Caller ρ (.plain H expandA) α) (n : Counts), G.Fits → n.Bound B →
  let W : World := .plain H expandA
  statDist (W.env.law (G.onPoints ρ W cap a s B)) (W.env.law (onValues W G.corrupt cap a s (G.simulated ρ W (a, image a.2 s) B))) ≤ G.bound n
/-- **A forger on points is a forger over the ideal engine,** within `bound`, in the ordinary and in the strong game. -/
def ToValues : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (cap : ℕ) (strong : Bool)
    (B : G.Forger ρ (.plain H expandA)) (n : Counts), G.Fits → (∀ pk, n.Bound (B pk)) →
  let W : World := .plain H expandA
  W.Pr (G.game ρ W cap strong B) ≤ W.Pr (Robust.game W Γ ρ G.corrupt cap strong (G.toValues ρ W B)) + G.bound n
/-- **From points to the stock signer,** for one key over ideal batches, where `Q` attempts go on. -/
def OnPoints : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (Q L : ℕ)
    (B : G.Forger ρ (.plain H expandA)) (n : Counts), G.Fits → (∀ pk, n.Bound (B pk)) → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ ρ G.corrupt Q (G.toValues ρ W B))
  W.Pr (G.game ρ W Q false B) ≤ G.bound n + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (G.game ρ W Q true B) ≤ G.bound n + S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
/-- **The rows of an account are the messages.** On each store, with the inner forms for their wires, the row of an element is the weighted
term plus the word less the message, and the row of an entry is the entry on this store less the entry that was revealed. -/
def RowsAreMessages : Prop := ∀ (Γ : Profile) (G : Engine Γ) (A : Mat) (t : Vec 6 Fq) (u : G.Sight) (c : Rg) (j : G.H) (h : G.Store), G.Valid →
  let wire (z) (v : G.Store) := (u.innerForm A t c z).eval v
  (∀ (m : G.Packet) (e : G.Elem c), u.Sends t e → (u.row A t id wire j m e).eval h = e.emb (u.message A t j h c e - m c e)) ∧
    ∀ x ∈ u.check t, ∀ m, x.Uses c → (u.entryRow A t id wire j x m).eval h = u.entry A x j h c - m c
end ExactSeeds.Robust
