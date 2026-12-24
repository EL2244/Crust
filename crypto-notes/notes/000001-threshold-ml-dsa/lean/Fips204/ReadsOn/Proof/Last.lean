import Fips204.ReadsOn.Proof.Standard
noncomputable section
namespace ReadsOn
open Common Fips204.LongBall
open Fips204 (Xof)

/-- The verifier's answer at a fixed hash. -/
def passes (H : Bytes → Out) (ω : ℕ) (k : PK) (m : Bytes) (s : Sig) : Prop := let mu := take 64 (H (take 64 (H k.encode) ++ m))
  (size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H (mu ++ Common.w1Encode fun i => useHint (s.h i)
    ((k.A.app s.z - scale (Common.sampleInBall (H s.ct)) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ weight s.h ≤ ω
theorem accepts_pure {Q : Type} {R : Q → Type} (H ω k m s) :
    accepts (fun x => (pure (H x) : Prog Q R Out)) ω k m s = pure (passes H ω k m s) := rfl
theorem passes_fixed {H ω k m s} (h : passes H ω k m s) : fixed H (accepts call ω k m s) = PMF.pure True :=
  (show _ = PMF.pure (passes H ω k m s) from rfl).trans (congrArg _ (eq_true h))
theorem passes_whole {X : Xof} {ω k m s} (h : passes (whole X) ω k m s) : passes X.out ω k m s ∨ RunsOut X.out s.ct := by
  refine or_iff_not_imp_right.2 fun n => ?_
  have a1 : whole X k.encode = X.out _ := whole_eq X fun l => by
    rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack, List.length_ofFn] at l; omega
  have a2 (o m) : whole X (take 64 o ++ m) = X.out _ := whole_eq X fun l => by
    rw [List.length_append, take, List.length_take, List.length_ofFn] at l; omega
  simpa only [passes, a1, a2, whole_eq X (x := s.ct) fun l e => n ⟨l, e⟩] using h
variable {Q α : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R α) {f g : α → Prop}
theorem pr_never (h : ∀ a, ¬ f a) : E.Pr (f <$> p) = 0 := by simp [Env.Pr, Env.law_map, PMF.map_apply, h]
theorem pr_imp (i : ∀ a, f a → g a) : E.Pr (f <$> p) ≤ E.Pr (g <$> p) :=
  (E.pr_le_add_of_imp p (C := fun _ => False) fun a _ h => .inl (i a h)).trans_eq (by rw [pr_never E p fun _ => id, add_zero])
end ReadsOn
