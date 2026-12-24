import MoulinUnaided.Statement.EngineWire
import MoulinUnaided.Statement.EngineSharedDrawn
/-! # From real messages to the engine's network

The compiler turns an adversary on real messages into one in the engine's network, in the form where a naming gives each
task its matrices (`Statement/EngineShared`). It runs the channel code itself, on uniform tags and ciphertexts and on
commitments that it can open at will. It reads each toss from the network and writes it into `G` at the total. At toss 2 of a
key generation or resharing it writes unused matrices of the network's string at the new seed, so the trapdoors of the
engine's simulator lie where later sessions read them.

*Losses.* With at most `tries` starts of key generations and resharings, failed ones included, there are `256 (tries + 1)` names, half of them with a trapdoor.
The engine's terms count these names in place of the memberships. One call of `G` makes the compiler draw a whole toss or all
matrices of a seed, and the solvers draw a matrix and a trapdoor for each name. This work is not counted. `EngineParts`
gives the form in which a call of `G` draws one part. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
open MoulinUnaided.Engine.Shared (Naming)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (L : Limits)

/-! ## Names of matrices -/
/-- A name of a matrix: slot `a`, index `k + 1`, and whether it has a trapdoor. Slot 0 holds the constants, and slot `a > 0` the
matrices of key generation or resharing number `a`. -/
def slot (a k : ℕ) (b : Prop) : Fin ((L.tries + 1) * (128 * 2)) :=
  finProdFinEquiv (Fin.ofNat _ a, finProdFinEquiv (Fin.ofNat 128 k, if b then 1 else 0))
/-- The party with index `k + 1` in the committee that generates the key is corrupt. -/
def Marked (G : Setup) (k : ℕ) : Prop := ∃ j ∈ G.on L.first ∩ G.C, G.point j - 1 = k
/-- A corrupt signer reads a name with a trapdoor, and an honest one a name without. -/
def naming (G : Setup) : Naming G where
  N := ⟨(L.tries + 1) * (128 * 2), 0, 0, 0, 0, {x | x.modNat.modNat = 1}, 0, 0, 0⟩
  name t j := let at' (home no : ℕ) := if j ∈ G.on home then slot L no (G.point j - 1) (j ∈ G.C)
      else slot L 0 (G.point j - 1) (Marked L G (G.point j - 1))
    match t.kind with | .make ρ => at' ρ 0 | .batch _ home no _ | .hand _ home no _ => at' home no
  cover := univ.image fun x : Fin (L.tries + 1) × Fin 128 => univ.filter fun y : Fin ((L.tries + 1) * (128 * 2)) =>
    y.divNat = x.1 ∧ y.modNat.divNat ≠ x.2 ∧ y.modNat.modNat = 1

/-! ## The compiler -/
/-- Programs that move in the engine's network. -/
abbrev Net (F : Face G) := Prog (Moulin.Engine.Move F) Moulin.Engine.Move.Reply
def move (x : Moulin.Engine.Move F) : Net F x.Reply := call x
/-- The parties' code is that of the network. The state counts the messages that a run has left before its last echo, once this is known, since the
network does not mark the last echo. The received sum goes on as the error of the dealt points. -/
def relay : (x : Op F) → (ℕ → Option ℕ) → Net F (x.Ans × (ℕ → Option ℕ))
  | .base x, n => (·, n) <$> move (.base x)
  | .look, n => (·, n) <$> move .look
  | .pass c v, n => (·, n) <$> move (.pass c v)
  | .start j t _, n => do
    let l ← move .look; let m ← move (.start j t)
    pure (m.map fun m => ⟨m.1, none, m.2⟩, update n l.length (if j ∈ t.old then none else some 8))
  | .step c r held _ y, n => do
    let m ← move (.reply c r held y)
    let some (i, d, e) := (← move .look)[c]? | pure (none, n)
    pure (m.map fun m => ⟨m.1, if n c = some 0 then some .final else e.filter (i ∈ ·.senders d.1), m.2⟩,
      update n c (if e = some .three then some 1 else (n c).map (· - 1)))
/-- The named keys, the tags, the ciphertexts and the tables of the tosses. -/
structure Tables (Γ : Suite G) where
  (named : Named Γ) (tags : Input G (Digest G) (Name G) → Option Γ.Tag) (sealed : Name G × Party G × Party G → Option Dealt)
  (toss : Tosses.State Γ.plan)
/-- The matrices of a seed: those of the string `S` in slot `a` at the points of the receivers, and `u` at all other points. -/
def planted (S : Crs (naming L G).N) (a : ℕ) (t : Task G) (u : Matrices) : Matrices := fun k =>
  if h : ∃ j ∈ t.new, G.point j = k + 1 then S.W (slot L a k (h.choose ∈ G.C)) else u k
/-- The ideal tosses, where a late opening reads the value from the network and plants the matrices. -/
def tossing (S : Crs (naming L G).N) : (x : Tosses.Call Γ.plan) → Tosses.State Γ.plan → Net F (x.Ans × Tosses.State Γ.plan)
  | .reveal (s, e) i d, z => match z.vowed ((s, e), i) with
    | some (c, none) => do
      let y ← move (.coin e d); let l ← move .look
      let v ← sample Γ.plan.μ; let u ← sample Γ.plan.ν
      let a := earlier (l.take ((s.2 i).elim id id)) + 1
      sample (Tosses.opening (P := Γ.plan) (s, e) i d c
        (y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)) (planted L S a s.1 u) z)
    | _ => sample (Tosses.host false (.reveal (s, e) i d) z)
  | x, z => sample (Tosses.host false x z)
/-- Tags and ciphertexts between honest parties are uniform, and a tag passes if it was made. -/
def simulated (S : Crs (naming L G).N) : (x : Prim Γ) → Tables Γ → Net F (x.Ans × Tables Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then pure ((z.named.read i j y).1, z) else
      (fun r => (r.1, { z with tags := r.2 })) <$> sample (Tags.host false (.make y) z.tags)
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    pure (if j ∈ G.C then (z.named.read i j y).1 = t else z.tags y = some t, z)
  | .encrypt s i j m, z => if j ∈ G.C then pure (m + (z.named.read i j (.inr (s, i, j))).2, z) else
      (fun r => (r.1, { z with sealed := r.2 })) <$> sample (value (unif _) z.sealed (s, i, j))
  | .receive s i sum, z => pure (sum - ∑ j ∈ s.1.old.erase i,
      if j ∈ G.C then (z.named.read i j (.inr (s, j, i))).2 else (z.sealed (s, j, i)).getD 0, z)
  | .key n i j k, z => pure ((), { z with named := z.named.set n i j k })
  | .toss x, z => (fun r => (r.1, { z with toss := r.2 })) <$> tossing L S x z.toss
def compiling (S : Crs (naming L G).N) : (x : Op F ⊕ Prim Γ) → (ℕ → Option ℕ) × Tables Γ →
    Net F (Two (Op.Ans F) (Prim.Ans Γ) x × (ℕ → Option ℕ) × Tables Γ)
  | .inl x, z => (fun r => (r.1, r.2, z.2)) <$> relay x z.1
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> simulated L S x z.2
/-- **The compiler.** It runs the adversary once, with the same channel code. -/
def compile (A : Attacker F Γ α) (x : F.I × Crs (naming L G).N) : Net F α :=
  Prod.fst <$> (wired L A (x.1, (naming L G).str x.2 ⟨.make L.first⟩)).serve (compiling L x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)

/-! ## Claims -/
/-- The later protocol reads dealt points at receivers alone. -/
def Blind (K : Rest G α) : Prop := ∀ v (e : Outputs G) (y : Party G → Dealt) w,
  K.enter v { e with given := fun j => if j ∈ e.t.new then e.given j else y j } w = K.enter v e w
/-- The adversary hands `n` messages to honest parties and makes `q` calls of `G` at most. The cap `R` of the network on tosses
is a device of its model, and it enters no bound. -/
structure Bounded (A : Attacker F Γ α) (n q : ℕ) : Prop where
  messages : ∀ x, (A x).Calls (· matches .begin .. | .reply .. | .pass ..) n
  hashes : ∀ x, (A x).Calls (· matches .G _) q
  tosses : n ≤ G.R
/-- **The names suit the engine's theorem.** -/
def Names : Prop := ∀ (G : Setup) (L : Limits), G.Ok → (naming L G).Ok
/-- **An adversary on real messages gives one in the engine's network.** -/
def Compiles : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → let P := K.after ρ.lay
  chance ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compile L A) + cost ρ L P A n q
/-- **So the engine on real messages realizes ideal preprocessing.** The trapdoors lie in the matrices that the compiler
plants, and the solvers run the written draw `D` in the final call of the functionality. -/
def Realizes : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → D.Right ρ.lay →
  let P := D.after ρ.lay; let ν := naming L G; let B := compile L A
  chance ρ L (K.after ρ.lay) A ≤ Engine.Shared.trapdoorTerms ν ρ P B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTerms ν ρ P B + P.ideal.chance ((Engine.Shared.simulator ν ρ).run B)) + cost ρ L (K.after ρ.lay) A n q
/-- With tags of 256 bits the guesses cost under `2^-149` at `2^72` messages and `2^180` calls of `G`. -/
def Figure : Prop := ∀ (G : Setup) (Γ : Suite G) (n q : ℕ), Fintype.card Γ.Tag = 2 ^ 256 → n ≤ 2 ^ 72 → q ≤ 2 ^ 180 →
  guesses Γ n q ≤ 1 / 2 ^ 149
end MoulinUnaided.EngineWire
