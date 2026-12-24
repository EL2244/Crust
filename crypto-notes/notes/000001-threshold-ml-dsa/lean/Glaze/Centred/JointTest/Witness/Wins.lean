import Glaze.Centred.JointTest.Statement.Core
-- A copy of `Glaze.Finer.JointTest.Witness.Wins` for lists of rows, files and three widths.
/-! # The game on attempts can be won

Under the key zero an adversary forges for certain. So the event of `Forges` can occur, and the bound rests on the key. -/
noncomputable section
namespace JointTest.Witness
open Common Common.KeyOnly Classical Function

/-- An event that holds under each fixed table of the hash holds under the random oracle. -/
theorem sure (p : P Prop) : ∀ T : Bytes → Option Out,
    (∀ g : Bytes → Out, (∀ x o, T x = some o → g x = o) → ∀ a ∈ (fixed g p).support, a) → ∀ a ∈ (law p T).support, a := by
  induction p with
  | ret a => intro T h; exact h (fun x => (T x).getD 0) fun x o e => by simp [e]
  | draw q k ih =>
    intro T h a ha
    obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact ih b T (fun g hg a ha => h g hg a ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩)) a ha
  | ask x k ih =>
    intro T h a ha
    unfold law at ha
    split at ha
    · rename_i o e
      exact ih o T (fun g hg a ha => h g hg a (by show a ∈ (fixed g (k (g x))).support; rwa [hg x o e])) a ha
    · rename_i e
      obtain ⟨o, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      refine ih o _ (fun g hg a ha => h g (fun y o' e' => hg y o' ?_) a ?_) a ha
      · by_cases c : y = x
        · rw [c, e] at e'; cases e'
        · rw [update_of_ne c]; exact e'
      · show a ∈ (fixed g (k (g x))).support
        rwa [hg x o (by simp)]
theorem pr_one (p : P Prop) (h : ∀ g : Bytes → Out, ∀ a ∈ (fixed g p).support, a) : Pr p = 1 := by
  have s := sure p (fun _ => none) fun g _ => h g
  have : (law p fun _ => none).support = {True} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun a ha => eq_true (s a ha)⟩
  rw [Pr, (PMF.apply_eq_one_iff _ _).2 this]; rfl

variable (T : Test)
/-- Signs the empty message with the response zero and no hint. -/
def zeroSigner : T.Player (Bytes × Sig) := fun _ => do
  let k : Public ← call (R := Two (fun _ => Out) T.Reply) (.inr (.inl ()))
  let mu ← digest (fun y => call (R := Two (fun _ => Out) T.Reply) (.inl y)) k.pk []
  let y ← call (R := Two (fun _ => Out) T.Reply) (.inl (mu ++ w1Encode 0))
  pure ([], ⟨take 48 y, 0, fun _ => false⟩)
theorem w0 (a : Rho × Mat) (c : Fin 256 → ℤ) : (fun i => useHint false (((PK.of a 0).A.app 0 - scale c fun i => (((PK.of a 0).t1 i).val * 2 ^ 13 : Fq)) i)) = 0 := by
  funext i
  simp [PK.of, high_form, modpm, Mat.app, ringMul, scale, useHint_form, decompose_form]
set_option maxRecDepth 8000 in
theorem zero_forges (N : Test.Counts) (κ : T.Known) : T.forgery N (pure (κ, 0)) (zeroSigner T) = 1 := by
  refine pr_one _ fun g a ha => ?_
  obtain ⟨m, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨d, hd, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
  have z : image m.2 0 = 0 := by funext i; simp [image, Mat.app, modq, ringMul]
  let pk : PK := Key.pub (m, 0) |>.pk
  let mu := take 64 (g (take 64 (g pk.encode) ++ []))
  let ct := take 48 (g (mu ++ w1Encode 0))
  have e : a = (((size (centred (0 : Common.Vec 5 Fq)) < 524288 - 196 ∧ ct = take 48 (g (mu ++ w1Encode fun i => useHint false
      ((pk.A.app 0 - scale (sampleInBall (g ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ weight (fun _ => false) ≤ 55) ∧
      ([] : Bytes) ∉ ([] : List Bytes)) := (PMF.mem_support_pure_iff _ _).1 ha
  have p : pk = PK.of m 0 := by simp only [pk, Key.pub, Public.pk, z]
  rw [e]
  refine ⟨⟨⟨?_, ?_⟩, by simp [weight]⟩, by simp⟩
  · have : centred (0 : Common.Vec 5 Fq) = 0 := by funext i; simp [centred]
    rw [this]; simp [size]
  · rw [p, w0]
theorem counted : (zeroSigner T).Calls 3 1 := fun _ =>
  ⟨⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩,
   ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩

/-- **The game can be won.** In each design, under the key zero, three calls of the hash and one call of the game forge for certain. -/
def Wins : Prop := ∀ T : Test, (zeroSigner T).Calls 3 1 ∧ ∀ N κ, T.forgery N (pure (κ, 0)) (zeroSigner T) = 1
theorem wins : Wins := fun T => ⟨counted T, zero_forges T⟩

end JointTest.Witness
