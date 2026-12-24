import Faest.QProof.HopGateDefs
import Faest.QProof.HopGateEv
namespace Faest
open Prog hiding pure bind
namespace HG0
variable {m d : Nat} {α : Type}
theorem qnorm_eq (ψ : QState d) : qnorm ψ = lsum (List.finRange d) fun w => ψ w * ψ w := sumFin_eq _ _
theorem qnorm_nn (ψ : QState d) : 0 ≤ qnorm ψ := by
  rw [qnorm_eq]; exact lsum_nonneg fun _ _ => sq_pos _
theorem qnorm_tri (ψ χ : QState d) : Tri (qnorm (qadd ψ χ)) (qnorm ψ) 1 (qnorm χ) := by
  simp only [qnorm_eq]
  refine Tri.lsum fun w _ => ?_
  have := Tri.sq (ψ w) (χ w)
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] at this
  exact this
theorem qf_mul {c : Rat} (h0 : 0 ≤ c) (h1 : c ≤ 1) : QF fun ψ : QState d => c * qnorm ψ where
  nonneg ψ := Rat.mul_nonneg h0 (qnorm_nn ψ)
  le ψ := by
    have := Rat.mul_le_mul_of_nonneg_right h1 (qnorm_nn ψ); rwa [Rat.one_mul] at this
  tri ψ χ t ht := by
    have := Rat.mul_le_mul_of_nonneg_left (qnorm_tri ψ χ t ht) h0
    grind
  neg ψ := by simp only [qnorm_eq]; congr 2; funext w; grind
theorem ev_mul_right (p : Prog (RO m) α) (H : Fn m) (f : α → Rat) (c : Rat) :
    p.ev H (fun a => f a * c) = p.ev H f * c := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev, ih, avg_mul_right]
  | query q k ih => exact ih _
theorem b2r_range (b : Bool) : 0 ≤ b2r b ∧ b2r b ≤ 1 := by cases b <;> simp [b2r] <;> decide
theorem qnorm_cut (b : Fin d → Bool) (ψ : QState d) :
    qnorm (cut b true ψ) + qnorm (cut b false ψ) = qnorm ψ := by
  simp only [qnorm_eq, ← lsum_add]
  exact lsum_congr fun w _ => by unfold cut; cases b w <;> simp <;> grind
theorem qnorm_perm (ψ : QState d) (π : Fin d → Fin d) (h : ∀ w, π (π w) = w) :
    qnorm (fun w => ψ (π w)) = qnorm ψ := by
  simp only [qnorm_eq]
  have hp : ((List.finRange d).map π).Perm (List.finRange d) :=
    perm_elems (nodup_map_of_inj (List.nodup_finRange d) fun a b e => by rw [← h a, e, h b])
      fun a => List.mem_map.2 ⟨π a, List.mem_finRange _, h a⟩
  rw [← lsum_perm hp fun w => ψ w * ψ w, lsum_map]
theorem qnorm_qinit : qnorm (qinit d) ≤ 1 := by
  cases d with
  | zero => rw [qnorm_eq]; simp; decide
  | succ d =>
    rw [qnorm_eq, lsum_congr (g := fun w : Fin (d + 1) => ind (w = 0)) fun w _ => by
      unfold qinit; by_cases h : w = 0
      · subst h; simp [ind_true]
      · have h' : ¬ w.val = 0 := fun e => h (Fin.ext e)
        rw [ind_false h, ite_eq_right h']; simp, lsum_ind_eq_of_nodup (List.nodup_finRange _)]
    exact ind_le_one _
end HG0
namespace Ctx
namespace HG
open HG0
variable {C : Ctx}
theorem finK_QF {d : Nat} {α : Type} (pk : α → C.View → Prog C.O Bool) (r s H) :
    QF (finK (d := d) C pk r s H) := by
  have e : finK (d := d) C pk r s H = fun ψ => (finP C pk r s).ev H b2r * qnorm ψ :=
    funext fun ψ => ev_mul_right _ _ _ _
  rw [e]
  refine qf_mul ?_ ?_
  · have := ev_mono (finP C pk r s) H (f := fun _ => 0) (g := b2r) fun b => (b2r_range b).1
    rwa [ev_const] at this
  · have := ev_mono (finP C pk r s) H (f := b2r) (g := fun _ => 1) fun b => (b2r_range b).2
    rwa [ev_const] at this
theorem ev_coins (n : Nat) (H : Fn C.P.M) (f : Om C n → Rat) : (coins C n).ev H f = avg f := by
  simp only [coins, ev_bind, ev_bits, ev_vec_bits, ev_pure]
  rw [avg_prod]; refine avg_congr fun iv => ?_
  rw [avg_prod]; refine avg_congr fun nodes => ?_
  rw [avg_prod, avg_comm]; refine avg_congr fun coms => ?_
  rw [avg_prod, avg_comm]
end HG
end Ctx
end Faest
