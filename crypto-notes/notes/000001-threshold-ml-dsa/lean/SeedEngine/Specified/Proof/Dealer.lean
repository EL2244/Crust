import SeedEngine.Specified.Proof.DealerAgree
import SeedEngine.Setup.Proof.Dealt
/-! The dealer of the specification realizes the ideal step. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing Promise
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace Deals

variable {P : Setup.Setting} (D : Dealing P)

theorem agree_step (d : ℕ) (c : D.Post ⊕ P.Look) (u v) (n : ℕ) (l : (Sum.elim Post.deals (fun _ => false) c).toNat ≤ n) (i : Agree D d n u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Agree D d (n - (Sum.elim Post.deals (fun _ => false) c).toNat) r.2 r'.2)
      (1 ^ (Sum.elim Post.deals (fun _ => false) c).toNat)
      ((Sum.elim Post.deals (fun _ => false) c).toNat * ((d - 1 : ℕ) * (Fintype.card P.Dg : ℝ≥0∞)⁻¹)) (near D c u) (far D c v) := by
  obtain ⟨s, T⟩ := u
  obtain ⟨⟨⟨s', T'⟩, f⟩, N⟩ := v
  rw [one_pow]
  rcases c with (⟨m, j, τ⟩ | ⟨τ, runs⟩ | m | z) | c
  · rw [near_wait, far_wait]; exact (Coupled.pure ⟨rfl, i.waits m j τ⟩).mono (fun _ _ => id) le_rfl zero_le
  · by_cases h : Ready τ runs s'
    · rw [near_deal D (i.ready.2 h), far_deal D h]
      intro F F' h1 hF
      rw [mean_map, mean_bind, mean_unif_prod, mean_unif_prod, one_mul]
      refine (mean_le_add_bad _ (B := fun x => x ∈ Tab.dom N) (fun _ => mean_le_one _ fun _ => h1 _) fun x _ new => ?_).trans
        (add_le_add le_rfl ?_)
      · have new : N x = none := not_not.1 new
        rw [mean_merge τ]
        refine mean_mono _ fun k _ => ?_
        rw [ro_none _ new, mean_map, mean_map]
        refine mean_mono _ fun t _ => hF _ _ ⟨?_, i.deals l h new k t⟩
        refine congrArg (fun g => some (x, g)) (funext fun y => ?_)
        simp only [merge]; split_ifs <;> rfl
      · refine (mean_ind_mem_le _ (fun a => (unif_apply a).le) _ (d - 1) ?_).trans_eq (by simp [Post.deals])
        rw [ENat.coe_sub]
        exact ENat.le_sub_of_add_le_right (by simp) ((add_le_add le_rfl (Nat.cast_le.2 l)).trans i.size)
    · rw [near_idle D fun k => h (i.ready.1 k), far_idle D h]
      refine (Coupled.pure ⟨rfl, i.tab, i.runs, i.fit, le_trans ?_ i.size⟩).mono (fun _ _ => id) le_rfl zero_le
      exact add_le_add le_rfl (Nat.cast_le.2 (Nat.sub_le ..))
  · by_cases h : ∃ h k, s'.2 m = .sent h k ∧ ¬ Taken s' h
    · obtain ⟨h, k, e, t⟩ := h
      rw [near_take D ((i.runs m).trans (congrArg _ e)) fun z => t (i.taken.1 z), far_take D e t]
      exact (Coupled.pure ⟨rfl, i.takes e⟩).mono (fun _ _ => id) le_rfl zero_le
    · push Not at h
      rw [far_refuse D h, near_refuse D fun a k e => i.taken.2 ?_]
      · exact (Coupled.pure ⟨rfl, i⟩).mono (fun _ _ => id) le_rfl zero_le
      · have := (i.runs m).symm.trans e
        dsimp only at this
        cases g : s'.2 m <;> rw [g] at this <;> cases this
        exact h _ _ g
  · obtain rfl : T = T' := i.tab
    rw [near_hash, far_hash]
    exact (coupled_self _ fun _ => ⟨rfl, rfl, i.runs, i.fit, i.size⟩).mono (fun _ _ => id) le_rfl zero_le
  · rw [near_look, i.looks]; exact (Coupled.pure ⟨rfl, i⟩).mono (fun _ _ => id) le_rfl zero_le

/-- Uniform names and keys give the ideal step on dealt pair keys, unless a name repeats. -/
theorem uniform_le {A : D.Network Prop} {d : ℕ} (h : A.Calls (Sum.elim Post.deals fun _ => false) d) :
    mean (lawWith (drawn (unif (Lot P)) (Hash.law D)) (opened D A) fun _ => none) (fun r => ind r.1) ≤
      (underKeys D.F).law (dealt Post.opens (dealtSimulator D) id A) True + d * ((d - 1 : ℕ) * (Fintype.card P.Dg : ℝ≥0∞)⁻¹) := by
  rw [dealt_eq, opened, mean_lawWith_map, mean_lawWith_serve]
  refine (Coupled.run_mean (κ := 1) le_rfl (agree_step D d) (.of_calls h) (F := ind) ?_ ind_le_one).trans_eq (by rw [one_pow, one_mul])
  exact ⟨rfl, fun _ => rfl, ⟨fun _ => 0, fun _ => ⟨rfl, rfl, id⟩, nofun⟩, by simp [Tab.size, Tab.dom]⟩
end Deals
open Deals

theorem dealtFresh : DealtFresh := fun P _ D A d q hd hq => by
  have fin (X : Type) [Fintype X] [Nonempty X] : (Fintype.card X : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have a := toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (fin _))
    ((fresh_le D ((numbered D A).below (opened_deals D hd) (Nat.zero_add d).le) (opened_hashes D hq)).trans
      (add_le_add (derived_le D A) le_rfl))
  have b := Many.many (F := D.derive) (Y := fun _ => P.K) (n := d) (masters D A) (masters_handles D hd)
  have c := toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (fin _))) ((random_le D A).trans ((uniform_le D hd).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le d 1)) le_rfl)))))
  have e := dealer P _ id D.F _ _ Post.opens (dealtSimulator D) A
  rw [terms_eq] at b
  rw [← fresh_eq] at a
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at a c
  have b' : ((underKeys (Y := fun _ => P.K) D.derive).law (masters D A) True).toReal =
      (mean (lawWith (ro fun _ => unif P.K) (masters D A) fun _ => none) fun r => ind r.1).toReal +
        prfTerms (Y := fun _ => P.K) D.derive d (masters D A) := b
  rw [Env.Pr] at e
  rw [dealtTerms, dealtCost, div_eq_mul_inv, div_eq_mul_inv]
  push_cast at a
  linarith

end SeedEngine.Specified.Proof
