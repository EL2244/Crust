import Seed.OwnKeys.Statement.Scheme
/-! # A sealed message stays secret until t slots are opened

The game of one view. To corrupt a party and to see its vote are one move here, since both show its release. The
adversary opens parties at any time, picks the salt after it has seen the digests, and picks the table: a party has no
slot, a slot under its own key (if it was not opened before the salt), or, if it was opened, a slot under any key. At most t - 1 parties with a slot are ever
opened. It gets the verdicts of plain and deciding readers, which hold the true releases of any set of parties and any
releases that it supplies, on all but the challenge. The five hash functions are random oracles with classical calls.

The assumption is IND-CCA security of the KEM, for ML-KEM-1024 its standard claim, and k.fails is then the failure
rate of FIPS 203 (Table 1). The adversary can seal other messages itself. Secrecy of n messages or views at once
follows by a hybrid at a factor n, which is left to proofs/seed-forms-steps.md (Proposition 10). Roots and signed batches are left to proofs/own-key-timelock.md
(after Theorem 5), and whole runs under quantum calls to proofs/own-key-timelock-runs.md. -/
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset

inductive Entry (W EK : Type) | none | own | other (e : EK × W)
inductive Call (N : ℕ) (V W L Lb EK C : Type)
  | digests | keys (salt : W) | corrupt (j : Fin N) | fix (tb : Fin N → Entry W EK) (t : ℕ)
  | challenge (l : Lb) (M₀ M₁ : W)
  | verdict (l : Lb) (b : Sealed N V W L C) (S : Finset (Fin N)) (g : Fin N → Option W) (deciding : Bool)
  | announce (y : Fin N × W) | seed (y : W × Fin N × W) | expand (y : V) | mask (y : Lb × V)
  | wrap (y : (Lb × W × L) × Fin N × C × W)
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type}
abbrev Call.Reply (Sd : Type) : Call N V W L Lb EK C → Type
  | .digests => Fin N → W | .keys _ => Fin N → Option EK | .corrupt _ => Option W | .fix .. => Unit
  | .challenge .. => Option (Sealed N V W L C) | .verdict .. => Option (Verdict W)
  | .announce _ => W | .seed _ => Sd | .expand _ => (Fin N → V) × (Fin N → W) | .mask _ => W × L | .wrap _ => V × W
abbrev Adversary (N : ℕ) (V W L Lb Sd EK C : Type) := Prog (Call N V W L Lb EK C) (Call.Reply Sd) Bool

/-- What the calls have fixed: the opened parties, the salt with the parties opened before it, the table and the
challenge. -/
structure State (N : ℕ) (W Lb EK : Type) where
  opened : Finset (Fin N) := ∅
  salt : Option (W × Finset (Fin N)) := none
  table : Option ((Fin N → Entry W EK) × ℕ) := none
  held : Option (Lb × W × W) := none
/-- Fewer than t parties of A have a slot. -/
def Few (A : Finset (Fin N)) (tb : Fin N → Entry W EK) (t : ℕ) : Prop := #{j ∈ A | tb j ≠ .none} < t
/-- The rules of the game. A call that breaks them changes nothing. -/
def Call.step : Call N V W L Lb EK C → State N W Lb EK → State N W Lb EK
  | .keys a, s => if s.salt = none then {s with salt := some (a, s.opened)} else s
  | .corrupt j, s => if ∀ y ∈ s.table, Few (insert j s.opened) y.1 y.2 then {s with opened := insert j s.opened} else s
  | .fix tb t, s => if s.table = none ∧ Few s.opened tb t ∧ ∃ a ∈ s.salt, ∀ j,
      (tb j = .own → j ∉ a.2) ∧ ∀ e, tb j = .other e → j ∈ s.opened then {s with table := some (tb, t)} else s
  | .challenge l M₀ M₁, s => if s.held = none ∧ s.table ≠ none then {s with held := some (l, M₀, M₁)} else s
  | _, s => s
/-- The table that the state names, given the parties' own keys and digests. -/
def State.view (s : State N W Lb EK) (own : Fin N → EK × W) : Option (Table N W EK) := do
  let a ← s.salt; let y ← s.table
  pure ⟨a.1, fun j => match y.1 j with | .none => none | .own => some (own j) | .other e => some e, y.2⟩
/-- Party j has a slot under its own key. -/
def State.Owns (s : State N W Lb EK) (j : Fin N) : Prop := ∃ y ∈ s.table, y.1 j = .own

variable [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] (x : Fin N → F) (k : Kem Sd W EK DK C W)
/-- The answer to a call in the state s that it leaves, on the releases r, the sender's secret σ and the oracles H. The
challenge seals M₁ if β holds and else M₀. -/
def answer (β : Bool) (r : Fin N → W) (σ : V) (H : Hashes N V W L Lb Sd C) (s : State N W Lb EK) :
    (u : Call N V W L Lb EK C) → u.Reply Sd :=
  let key j := (k.keygen (H.seed ((s.salt.map (·.1)).getD 0, j, r j))).1
  let view := s.view fun j => (key j, H.announce (j, r j))
  let sealed := view.bind fun tb => s.held.map fun h => (h.1, sealWith x k H tb h.1 σ (if β then h.2.2 else h.2.1))
  fun
  | .digests => fun j => H.announce (j, r j)
  | .keys _ => fun j => if ∀ a ∈ s.salt, j ∉ a.2 then some (key j) else none
  | .corrupt j => if j ∈ s.opened then some (r j) else none
  | .fix .. => ()
  | .challenge .. => sealed.map (·.2)
  | .verdict l b S g d => if sealed = some (l, b) then none else
      view.map fun tb => read x k H tb l b (fun j => if j ∈ S ∧ s.Owns j then some (r j) else g j) d
  | .announce y => H.announce y | .seed y => H.seed y | .expand y => H.expand y | .mask y => H.mask y
  | .wrap y => H.wrap y

/-! ## The reduction to IND-CCA -/
/-- Values that the reduction draws: releases, oracles, and for each party a digest, a key seed, a coefficient, coins
and the parts e and h of its slot, with w and v. -/
structure Fresh (N : ℕ) (V W L Lb Sd C : Type) where
  (r : Fin N → W) (H : Hashes N V W L Lb Sd C) (digest : Fin N → W) (seed : Fin N → Sd)
  (a : (Fin N → V) × (Fin N → W)) (wv : W × L) (eh : Fin N → V × W)
/-- The answers of a game that holds no secret σ and no bit. It shows drawn digests, keys ek and a drawn challenge, whose
slot j holds ct j if j owns it, and plants fitting answers in the oracles: digests at opened parties, seeds at those opened after the salt, and
pads for a sharing of 0. dec j decapsulates under party j's key. A message with the challenge's head is never accepted. -/
def simulate (y : Fresh N V W L Lb Sd C) (ek : Fin N → EK) (ct : Fin N → C × W) (dec : Fin N → C → W)
    (s : State N W Lb EK) : (u : Call N V W L Lb EK C) → u.Reply Sd :=
  let view := s.view fun j => (ek j, y.digest j)
  let slot j := view.bind fun tb => (tb.entry j).map fun e => if s.Owns j then ct j else k.encaps e.1 (y.a.2 j)
  let head := s.held.map fun h => (h.1, y.wv)
  let H : Hashes N V W L Lb Sd C := {y.H with
    announce := fun p => if p.1 ∈ s.opened ∧ p.2 = y.r p.1 then y.digest p.1 else y.H.announce p
    seed := fun p => if p.2.1 ∈ s.opened ∧ p.2.2 = y.r p.2.1 ∧ ∃ a ∈ s.salt, a.1 = p.1 ∧ p.2.1 ∉ a.2 then y.seed p.2.1
      else y.H.seed p
    wrap := fun p => if head = some p.1 ∧ slot p.2.1 = some p.2.2 then
      ((y.eh p.2.1).1 - poly ((s.table.map (·.2)).getD 0) 0 y.a.1 (x p.2.1), (y.eh p.2.1).2) else y.H.wrap p}
  let sealed := s.held.map fun h => (h.1, (fun j => (slot j).map fun c => (c.1, y.eh j)), y.wv)
  fun
  | .digests => y.digest
  | .keys _ => fun j => if ∀ a ∈ s.salt, j ∉ a.2 then some (ek j) else none
  | .corrupt j => if j ∈ s.opened then some (y.r j) else none
  | .fix .. => ()
  | .challenge .. => sealed.map (·.2)
  | .verdict l b S g d => if sealed = some (l, b) then none else view.map fun tb =>
      judge x H tb l b (fun j => if j ∈ S ∧ s.Owns j then (b.1 j).map fun c => dec j c.1 else keyFrom k H tb b g j) d
        fun σ M => head ≠ some (l, b.2) ∧ sealWith x k H tb l σ M = b
  | .announce p => H.announce p | .seed p => H.seed p | .expand p => H.expand p | .mask p => H.mask p
  | .wrap p => H.wrap p

variable [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]
instance : Finite (Hashes N V W L Lb Sd C) := .of_injective
  (fun H => (H.announce, H.seed, H.expand, H.mask, H.wrap)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by simpa using h
instance : Fintype (Hashes N V W L Lb Sd C) := .ofFinite _
instance : Nonempty (Hashes N V W L Lb Sd C) := ⟨by constructor <;> exact Classical.arbitrary _⟩
instance : Finite (Fresh N V W L Lb Sd C) := .of_injective
  (fun y => (y.r, y.H, y.digest, y.seed, y.a, y.wv, y.eh)) fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by
    simpa using h
instance : Fintype (Fresh N V W L Lb Sd C) := .ofFinite _
instance : Nonempty (Fresh N V W L Lb Sd C) := ⟨by constructor <;> exact Classical.arbitrary _⟩

/-- The chance that 𝒜 returns true when the challenge follows the bit β. -/
def guess (𝒜 : Adversary N V W L Lb Sd EK C) (β : Bool) : ℝ :=
  chance (fun (d : (Fin N → W) × V × Hashes N V W L Lb Sd C) u s =>
    (answer x k β d.1 d.2.1 d.2.2 (u.step s) u, u.step s)) {} 𝒜 fun b _ _ => b
/-- The reduction for party j plants ek and (c, κ) at j and runs 𝒜 once. A verdict takes one call of decapsulation, or
reads κ on a copy of c. It says whether 𝒜 called wrap at (j, c, κ) before it opened j. It reads its tables at a few points
for each call, so it can draw them as it goes. -/
def toCca (𝒜 : Adversary N V W L Lb Sd EK C) (j : Fin N) (ek : EK) (c : C × W) : Prog C (fun _ => W) Bool := do
  let y ← sample (unif (Fresh N V W L Lb Sd C))
  let key := Function.update (fun i => (k.keygen (y.seed i)).1) j ek
  let ct := Function.update (fun i => k.encaps (key i) (y.a.2 i)) j c
  let reply κ := simulate x k y key ct (Function.update (fun i => k.decaps (k.keygen (y.seed i)).2) j fun _ => κ)
  let out ← 𝒜.serve (fun u (s : State N W Lb EK × Bool) => match u with
    | .verdict l b S g d => (fun κ => (reply κ s.1 (.verdict l b S g d), s)) <$>
        match b.1 j with
        | some z => if z.1 = c.1 then pure c.2 else call z.1
        | none => pure 0
    | .wrap p => pure (reply 0 s.1 (.wrap p), s.1, s.2 || decide (p.2 = (j, c) ∧ j ∉ s.1.opened))
    | u => pure (reply 0 (u.step s.1) u, u.step s.1, s.2)) ({}, false)
  pure out.2.2

/-- Secrecy. q bounds the calls of the oracles together with the verdicts. -/
def Hidden : Prop := (∀ j, x j ≠ 0) → ∀ (𝒜 : Adversary N V W L Lb Sd EK C) (q : ℕ),
  𝒜.Calls (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .verdict ..) q →
    |guess x k 𝒜 true - guess x k 𝒜 false| ≤
      ∑ j, (k.cca (toCca x k 𝒜 j) true - k.cca (toCca x k 𝒜 j) false) + N * k.fails +
        3 * N * q / Fintype.card W + q / Fintype.card V + (q + Fintype.card V) / Fintype.card L
end Seed.OwnKeys
