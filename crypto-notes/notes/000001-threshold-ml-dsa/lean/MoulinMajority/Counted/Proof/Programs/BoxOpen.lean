import MoulinMajority.Counted.Proof.Programs.BoxGate
import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.BoxTries
open Cost Moulin Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {E : Library} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

theorem opened_made : Made (2 ^ 12) fun c => ∀ E (x : Mat × Pair × Proof.Quotient) w,
    _root_.Cost.both mat (_root_.Cost.both secret (table (sized (wd (2 ^ 20))))) x w → Ev E w (opened x.1 x.2.1 x.2.2) (table fp) c (2 ^ 35) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by unfold opened ringMul; infer_instance)
      (fun _ t i => ⟨(t i).1, (t i).1 ▸ (Small.out _).trans (by decide +kernel)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem reduced_made : Made (2 ^ 8) fun c => ∀ E (x : Vec 6 Fp) w, table fp x w → Ev E w (Proof.reduced x) (vec 6) c (2 ^ 22) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by unfold Proof.reduced; infer_instance) (fun _ t i => ⟨(t i).1, (t i).1 ▸ Small.out _⟩)
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evReduced {x ρ} [h : Ev E v x ρ c m] [t : _root_.Cost.Sub ρ (table fp)] :
    Ev E v (Proof.reduced x) (vec 6) (.comp reduced_made.code c) (m + 2 ^ 22 + 1) := h.useAs' t (reduced_made.spec E x)
theorem lives_iff (b : Bool × Bool) (T) : Lives b T ↔ (b.1 = true ∧ b.2 = true) ∧ ∀ c, (T c).val < 2 ^ 20 * q := by
  simp [Lives, Prod.ext_iff]
abbrev alive : _root_.Cost.Rep (Option (PK × Vec 6 Fq)) := maybe (_root_.Cost.both pkey any)
def living (x : (Shared.Gauss.Key × Mat) × (Bool × Bool) × Vec 6 Fp) : Option (PK × Vec 6 Fq) :=
  if Lives x.2.1 x.2.2 then some (⟨x.1.1, x.1.2, high (Proof.reduced x.2.2)⟩, Proof.reduced x.2.2) else none
theorem living_made : Made (2 ^ 11) fun c => ∀ E x w, _root_.Cost.both (_root_.Cost.both bytes32 mat) (_root_.Cost.both (_root_.Cost.both (sized 2) (sized 2)) (table fp)) x w →
    Ev E w (living x) alive c (2 ^ 25) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (Ev.into' (by unfold living; simp only [lives_iff]; infer_instance)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

theorem weigh_made : Made (2 ^ 10) fun c => ∀ E (x : Weights × Vec 5 ℤ) w, _root_.Cost.both (sized (2 ^ 18)) (table (sized 24)) x w →
    Ev E w (weigh x.1 x.2) (table (sized 64)) c (2 ^ 31) :=
  ⟨_, fun E x w p => by
    have h₀ : Ev E w x (_root_.Cost.both (table (sized (8 * (5 * 256) + 2))) (table (sized 24))) _ _ :=
      ((loadVec (ev_fst' p.1)).two (ev_snd'' p.2)).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩
    have h := h₀.once (f := fun z => weigh z.1 z.2) (r' := table (sized _)) fun _ => by unfold weigh; infer_instance
    exact h.mono (fun _ t i => sized_le (by decide +kernel) (t i)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem refitPair {x : Pair} (h : pairOf' a x v) (e : a ≤ b) (e' : a ≤ 64) :
    Ev E v x (pairs b) (.pair (.comp (refitCode (5 * 256) .id) .fst) (.comp (refitCode (6 * 256) .id) .snd)) (2 ^ 19) := by
  refine (((refit (ev_fst' h.1)).two (refit (ev_snd'' h.2))).as ?_).le (by decide +kernel)
  rintro _ ⟨_, _, rfl, g, g'⟩
  refine ⟨⟨fun i => sized_le e (g.1 i), fun i => sized_le e (g'.1 i)⟩, ?_⟩
  have := g.2; have := g'.2
  simp only [Val.size, wd_eq, Nat.reduceMul, sz] at *; omega
theorem residue_made : Made (2 ^ 12) fun c => ∀ E (x : (Row × Pair) × Both Fp × Pair) w,
    _root_.Cost.both (_root_.Cost.both row (pairOf' 48)) (_root_.Cost.both offset (pairOf' 70)) x w → Ev E w (residue x.1.1 (modP x.1.2 - x.2.1) x.2.2) (pairs 50) c (2 ^ 27) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have h : Ev E w (fun k => (-(q * x.1.1.lift1) * (x.1.2.1 k - x.2.1.1 k) - x.2.2.1 k : Fp).valMinAbs,
      fun k => (-(q * x.1.1.lift2) * (x.1.2.2 k - x.2.1.2 k) - x.2.2.2 k : Fp).valMinAbs) (pairOf' (wd Moulin.P + 3)) _ _ := inferInstance
    exact (h.comp fun u g => refitPair g (by decide +kernel) (by decide +kernel)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evResidue {r x a d ρ} [h : Ev E v ((r, x), a, d) ρ c m] [t : _root_.Cost.Sub ρ (_root_.Cost.both (_root_.Cost.both row (pairOf' 48)) (_root_.Cost.both offset (pairOf' 70)))] :
    Ev E v (residue r (modP x - a) d) (pairs 50) (.comp residue_made.code c) (m + 2 ^ 27 + 1) :=
  h.useAs' t (residue_made.spec E ((r, x), a, d))
local instance (priority := 430) evFitsBoth {x : α × β} {r r'} [h : Ev E v x (fits b (_root_.Cost.both r r')) c m] : Ev E v x (_root_.Cost.both r r') c m :=
  h.as fun _ g => g.1
def fresh (z : (Row × Pair) × (Coin × Fp) × Both Fp × Pair) : Box.Attempt :=
  let e := residue z.1.1 (modP z.1.2 - z.2.2.1) z.2.2.2; ⟨z.1.2, z.2.1.1.gn, z.2.1.2, z.2.2.1, e, z.2.2.2 + e, .made⟩
theorem fresh_made : Made (2 ^ 13 + 2 ^ 10) fun c => ∀ E z w,
    _root_.Cost.both (_root_.Cost.both row (pairOf' 48)) (_root_.Cost.both (_root_.Cost.both coins fp) (_root_.Cost.both offset (pairOf' 70))) z w → Ev E w (fresh z) aTry c (2 ^ 28) :=
  ⟨_, fun E z w p => by
    have : Has _ z w := ⟨p⟩
    have h := Ev.once (E := E) (v := w) (x := (z, residue z.1.1 (modP z.1.2 - z.2.2.1) z.2.2.2))
      (f := fun y => (y.1.1.2, y.1.2.1.1.gn, y.1.2.1.2, y.1.2.2.1, y.2, (y.1.2.2.2.1 + y.2.1, y.1.2.2.2.2 + y.2.2), Stage.made))
      (r := _root_.Cost.both (_root_.Cost.both (_root_.Cost.both row (pairOf' 48)) (_root_.Cost.both (_root_.Cost.both coins fp) (_root_.Cost.both offset (pairOf' 70)))) (pairs 50)) (r' := tryShape)
      inferInstance fun _ => Ev.into' inferInstance
    exact Ev.le (h.as (e' := fresh z) (r' := aTry) fun _ g => g) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evFresh {z ρ} [h : Ev E v z ρ c m] [t : _root_.Cost.Sub ρ (_root_.Cost.both (_root_.Cost.both row (pairOf' 48)) (_root_.Cost.both (_root_.Cost.both coins fp) (_root_.Cost.both offset (pairOf' 70))))] :
    Ev E v (fresh z) aTry (.comp fresh_made.code c) (m + 2 ^ 28 + 1) := h.useAs' t (fresh_made.spec E z)
end MoulinMajority.Counted.Programs.Box
