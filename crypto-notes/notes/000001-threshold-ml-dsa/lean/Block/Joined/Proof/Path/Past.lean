import Block.Engine.Proof.RunCap
import Block.Engine.Proof.Witness.CalmPlan
import Block.Engine.Proof.Witness.CalmProg
import Block.Engine.Proof.Witness.SumAns
import Block.Engine.Witness.Game
/-! # A well-formed account for each task whose program gives outputs -/
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine.Witness
open Classical Finset MoulinBlock.Engine.Witness.Calm
variable {G : Setup} {β : Type}

theorem truly_last {val g y} {F : Rounds G (Option β)} : ∀ {say} (h : Heard G), F.Lists say → (truly val g y F h).1 ≠ none →
    (truly val g y F h).2.1.g = h.g ∧ (truly val g y F h).2.1.y = if say then y else h.y := by
  induction F with
  | done b => intro say h hL hb; rw [hL (Option.isSome_iff_ne_none.2 hb)]; exact ⟨rfl, rfl⟩
  | step a b v k ih =>
    rintro say h ⟨rfl, rfl, hL⟩ hb
    rw [truly_step] at hb ⊢
    exact ih _ _ (hL _) hb
theorem past_zero (hR : Reaches) {t : Task G} {L : Layout G} {n} (g : Coin) (hG : G.Ok) (ht : t.Ok) (hF : L.Fits t)
    (hP : Plain t L n) (hL : Lives t L) : ∃ (a : Account G) (u : Secrets) (out : Results), a.t = t ∧ a.L = L ∧ a.Ok out ∧
      (honest t.old).head? = some a.h ∧ a.lo none = 0 ∧ a.Agrees u u ∧ (t.to.isSome → a.last.g = g) ∧ a.σ none = 0 := by
  obtain ⟨z, σ, hz⟩ := hL
  obtain ⟨s, -, τ, c, hD, -, hf, rfl, -⟩ := hR G t L n g z σ hG ht hF hP
  let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
  let X : Crew G := ⟨τ, c, g⟩
  have hn : (X.ran D).1 ≠ none := hz D g (fun j => (τ j).x) hD rfl rfl hf
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨h, hh⟩ : ∃ h, (honest t.old).head? = some h := by
    obtain ⟨j, hj⟩ := honest_old hG ht
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have hm : h ∈ t.old \ G.C := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hv : X.val D = L.exact z := congrArg _ hf
  have last := truly_last (F := program D.L (X.shown D) (X.g0 D) (X.coins D).1.2) _ (hF.lists (X.shown D) (X.g0 D) _) (ran_eq X D ▸ hn)
  rw [← ran_eq] at last
  let a : Account G := ⟨t, L, h, X.shown D, X.g0 D, (X.coins D).1.2, (X.ran D).2.2, (X.ran D).2.1, 0, 0, 0⟩
  let u : Secrets := (z, ∑ j ∈ t.old, (τ j).x.loose)
  have holds {ρ} (hρ : ρ ∈ t.to) (i) : a.holds u i = X.given D i := by
    have e : t.to = some ρ := hρ
    rw [Account.holds, show a.off i = 0 from rfl, add_zero, sum_eq_single_of_mem (some h)
      (mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.1 hm).1)) fun o _ ho => ?_]
    · refine Prod.ext (funext fun p => ?_) (funext fun l => ?_)
      · rw [given_fst X (D := D) hρ, hv]
        simp only [Account.dealt, a, e, Option.elim_some, Account.name, Account.loose, if_true, u, Pi.zero_apply, sum_const_zero, sub_zero,
          Prod.fst_sum, Prod.snd_sum, Sum.nth_sum, Finset.sum_apply]
        rfl
      · rw [given_snd X (D := D) hρ]
        simp only [Account.dealt, a, e, Option.elim_some, Account.loose, if_true, u, Prod.fst_sum, Prod.snd_sum, Sum.nth_sum,
          Finset.sum_apply]
        rfl
    · have n0 {α : Type} [Zero α] (e) : nth (0 : Fin 127 → α) e = 0 := by unfold nth; split <;> rfl
      simp only [Account.dealt, a, e, Option.elim_some, Account.name, Account.loose, if_neg ho, Pi.zero_apply, Prod.fst_zero,
        Prod.snd_zero, n0, mul_zero, sum_const_zero, add_zero, Int.cast_zero, base, one_on]
      rfl
  refine ⟨a, u, out, rfl, rfl, ⟨hG, ht, hF, hm, fun _ _ => ⟨rfl, rfl⟩, ?_⟩, hh, rfl, ⟨fun p c hs => ?_, ?_, fun ρ hρ =>
    ⟨fun i hi => ?_, fun _ _ => rfl⟩⟩, fun e => last.1.trans (if_pos e), rfl⟩
  · have := truly_ran (X.val D) X.g (fun i => if i ∈ D.t.new then said X.g (X.given D i) else 0)
      (program D.L (X.shown D) (X.g0 D) (X.coins D).1.2) ⟨X.g0 D, 0, []⟩
    rwa [← ran_eq, ho] at this
  · exact (if_pos hs).trans (congrFun hv _)
  · intro y hy
    rw [show a.L.exact u.1 = X.val D from hv.symm]
    exact truly_true _ _ _ _ _ y hy
  · have e : t.to.isSome = true := by rw [Option.mem_def.1 hρ]; rfl
    have hi' : i ∈ D.t.new := by rw [Task.new, show D.t.to = some ρ from hρ]; exact (mem_sdiff.1 hi).1
    rw [holds hρ, show a.last.g = X.g from last.1.trans (if_pos e), show a.last.y = _ from last.2.trans (if_pos e)]
    exact (if_pos hi').symm
theorem past_of (hR : Reaches) {t : Task G} {L : Layout G} {n} (g : Coin) (hG : G.Ok) (ht : t.Ok) (hF : L.Fits t)
    (hP : Plain t L n) (hL : Lives t L) : ∃ (a : Account G) (u : Secrets) (out : Results), a.t = t ∧ a.L = L ∧ a.Ok out ∧
      (honest t.old).head? = some a.h ∧ a.lo none = 0 ∧ a.Agrees u u ∧ (t.to.isSome → a.last.g = g) :=
  let ⟨a, u, out, h1, h2, h3, h4, h5, h6, h7, _⟩ := past_zero hR g hG ht hF hP hL
  ⟨a, u, out, h1, h2, h3, h4, h5, h6, h7⟩
end MoulinBlock.Engine.Witness
