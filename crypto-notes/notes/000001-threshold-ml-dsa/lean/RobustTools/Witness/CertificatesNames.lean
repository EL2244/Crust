import RobustTools.Witness.Certificates
/-! # A bad world under one name leaves the claims in force under another

The four holders of the other witnesses now serve two names of keys. Under `false` the adversary stores values that lie on no line, and
under `true` a world that meets the premise. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Judging Polynomial Proof.Signed Signed

namespace Signed
abbrev Twice := Text Bool (Fin 4) (Bool ⊕ Bool) (Unit → ZMod 5) (ZMod 5) (ZMod 5) Unit
def spelled (x : Twice) : Bytes := List.replicate ((exists_injective_nat Twice).choose x) 0
theorem spelled_injective : Injective spelled := fun _ _ h =>
  (exists_injective_nat Twice).choose_spec (by simpa [spelled] using congrArg List.length h)
abbrev two : Judging 4 1 where
  Kid := Bool
  Dg := Bool ⊕ Bool
  Rg := Unit
  Summary := Bool
  Parts := Bool
  Val := ZMod 5
  Extra := Unit
  K _ := ZMod 5
  pts _ := fourPoints
  keys := ()
  slot := 0
  prover s := if s then 0 else 3
  members d := if d then {0, 3} else {0, 1}
  read _ := id
  code := spelled
  corrupt := {3}
def good : two.World := ⟨fun s _ _ _ => if s then 0 else 1, fun _ l => 2 + fourPoints.x l, fun _ _ => 2⟩
def bad : two.World := ⟨fun _ _ l _ => if l = 0 then 0 else 1, fun _ _ => 0, fun _ _ => 0⟩
theorem good_ok : good.Ok :=
  ⟨fun s _ _ => Lies.const _ _ _ (if s then 0 else 1), fun _ => ⟨2, ⟨C 2 + X, by compute_degree, by simp, fun _ _ => by simp [good]⟩, fun _ _ => rfl⟩⟩
theorem bad_not_ok : ¬ bad.Ok := fun h => by
  obtain ⟨g, hg, e⟩ := h.1 true (.inl true) ()
  have h0 := e 0 (by simp)
  have h1 := e 1 (by simp)
  have h2 := e 2 (by simp)
  rw [eq_X_add_C_of_natDegree_le_one hg] at h0 h1 h2
  simp only [eval_add, eval_mul, eval_C, eval_X, bad, fourPoints] at h0 h1 h2
  revert h0 h1 h2
  generalize g.coeff 1 = a
  generalize g.coeff 0 = b
  revert a b
  decide
/-- Both worlds are stored. -/
def stored : Bool → Option two.World := fun κ => some (if κ then good else bad)
/-- The adversary stores both worlds, and three honest holders answer under the good name on a false account of holder 3. -/
def beside : two.Adversary blank Nothing :=
  asks [.store false bad, .store true good, .secret 3, .value true 0 false (), .value true 1 false (), .value true 2 false ()]
    (.account true 3 (.inl false) () (fun _ _ => 1) (fun _ => ()) () {0, 1, 2} (C 1) 3)
end Signed

/-- **Two names.** With the logged service and the identity as hash, no adversary gets an honest party named or makes a guard fall under a
name whose world meets `Ok`. A run stores a world that fails `Ok` under one name, and a certificate under the other name, whose world
meets it, names the corrupt prover. -/
theorem otherName : two.Ok ∧
    (∀ B : two.Adversary blank Nothing, ∀ y ∈ (result True (play (plainly id) B)).support,
      ¬ (∃ z ∈ y.1, z.1 ∉ two.corrupt ∧ y.2.1.Sound z.2) ∧ ¬ ∃ κ, y.2.1.fallen κ ∧ y.2.1.Sound κ) ∧
    result True ((fun y => (y.1, y.2.1.Sound true, y.2.1.Sound false)) <$> play (plainly id) beside) = .pure (some (3, true), True, False) := by
  have ok : two.Ok := ⟨by decide, spelled_injective⟩
  refine ⟨ok, fun B y hy => not_or.1 fun wrong => ?_, ?_⟩
  · obtain ⟨_, _, _, _, ne, a, a'⟩ := play_clash ok _ B y hy wrong
    exact ne ((hashed B y hy _ a).trans (hashed B y hy _ a').symm)
  · have r := Runs.cons (J := two) (logs := True) (h := parties (plainly id))
      (store (κ := false) (ω := bad) (st := fun _ => none) (seen := []) (vo := []) (fa := fun _ => False) (b := book 4) rfl rfl) <|
      .cons (store (κ := true) (ω := good) (st' := stored) (by simp) (by funext κ; cases κ <;> simp [stored])) <|
      .cons (secret (j := 3) (by decide)) <|
      .cons (value (κ := true) (l := 0) (x := false) (ω := good) (by decide) rfl (passes (.inl (.inl rfl)))) <|
      .cons (value (κ := true) (l := 1) (x := false) (ω := good) (by decide) rfl (passes (.inl (.inl rfl)))) <|
      .cons (value (κ := true) (l := 2) (x := false) (ω := good) (by decide) rfl (passes (.inl (.inl rfl)))) .nil
    rw [← playWith_eq, guarded_strict, result, Env.law_map, beside, law_play r (names_account (by decide) (by simp)
      (fun l hl => ⟨passes (.inr ?_), by simp⟩) (passes (.inl (.inl rfl))) (by simp)), PMF.pure_map]
    · refine congrArg _ (Prod.ext rfl (Prod.ext (eq_true fun ω h => ?_) (eq_false fun h => bad_not_ok (h bad rfl))))
      obtain rfl : good = ω := Option.some.inj h
      exact good_ok
    · simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl <;> simp [good]

end RobustTools.Witness
