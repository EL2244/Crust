import QuantumRewinding.WiderInstances
/-! The basic model inside the wider model; the extraction bound with later strings. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- One string, in the first round; v₀ is a leaf. -/
abbrev wide (M : QuantumRewinding.Data) : Data := { M with
  pl i := if i = 0 then univ else ∅
  pos ρ _ i := if i = 0 then M.pos ρ else ∅
  bot := False
  Dn ρ m f := M.Dn ρ m (f 0)
  B z c R f := M.B z c R (f 0)
  Ext z c R f := M.Ext z c R (f 0)
  Om z c R f := M.Om z c R (f 0) }
def wideT {M : QuantumRewinding.Data} (t : QuantumRewinding.Tree M) : Tree (wide M) := ⟨t.htr, fun i => if i = 0 then t.lb else 0, t.lk, t.len, t.sel⟩
theorem wide_hyp {M : QuantumRewinding.Data} (h : M.Hyp) : (wide M).Hyp := { h with
  pos_sub := fun ρ β i => by simp only []; split_ifs <;> simp
  B_loc := fun z c R f f' m m' ch ch' e a b => by
    simp only [e 0 (Nat.zero_le _)]; exact h.B_loc z c R _ m m' ch ch' a b
  Om_loc := fun z c R f f' m m' ch ch' e a b => by
    simp only [e 0 (Nat.zero_le _)]; exact h.Om_loc z c R _ m m' ch ch' a b
  check_dn := fun ρ β m f k a b => h.Dn_loc ρ _ _ _ _ a (b 0 (h.rd_pos _)) (h.check_dn ρ β k)
  B_dens := fun z c R f => h.B_dens z c R _
  L := fun ρ c R f => h.L ρ c R _
  N := fun ρ c R f => h.N ρ c R _
  ALeaf := fun b a => iff_false_intro (h.ALeaf b a)
  ABot := fun _ _ k => k.elim }
theorem wideT_hyp {M : QuantumRewinding.Data} {t : QuantumRewinding.Tree M} (h : t.Hyp) : (wideT t).Hyp := by
  have z : ∀ {ρ β i p}, p ∈ (wide M).pos ρ β i → i = 0 := fun {ρ β i p} k => by
    by_contra c; simp [c] at k
  refine ⟨fun z p k => ?_, h.lk0, h.dg, fun ρ β k i _ p a => ?_, fun ρ β k i _ p a => ?_, h.inj_msg,
    fun ρ β ρ' β' k k' i _ e p a a' => ?_⟩
  · simp only [wideT] at k ⊢
    split_ifs at k ⊢
    exacts [h.len_le z p, by simp at k]
  · obtain rfl := z a; exact h.head ρ β k p a
  · obtain rfl := z a; exact h.tr ρ β k p a
  · obtain rfl := z a; exact h.inj_col ρ β ρ' β' k k' e p a a'
theorem wide_lb {M : QuantumRewinding.Data} (t : QuantumRewinding.Tree M) : ∑ i ∈ range M.r, (wideT t).lb i ≤ t.lb := by
  simp only [wideT, Finset.sum_ite_eq']; split_ifs <;> simp

namespace Par
open Classical
variable {M : Data} [Fintype M.Msg] {P : Par M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M)
/-- The run without the own read, and its extractor. -/
def md0 (M : Data) : Mode M := ⟨False, fun _ => 0⟩
def flat : Prog M.Hs M.Hs (M.Item × Tabs M) :=
  (pickL M 0).bind fun u => (whole hP h Φ (md0 M) u).bind fun s => Prog.one (u, s) 1
theorem pick0 : Prior (pickL M 0) :=
  ⟨fun x => (atL_orth 0).sum_le univ x, fun u x => LinearMap.congr_fun (pj_mul_of' (p := atL 0 u) fun _ => atL_has) x⟩
include hP h in
theorem md0_ok {ν : ℝ} (hν : 1 + M.r * P.α ≤ ν) : (md0 M).Ok P ν :=
  ⟨fun u i tb => ((hP.run_ok h False u).H_pos i tb).add Pos.zero, fun u i tb x => by
    have a := (Pos.sum ((P.run False u).cov i tb) fun ω _ => (hP.run_ok h False u).Vpos ω).nonneg x
    have e := mul_le_mul_of_nonneg_left (hP.Fu_sum_le (u := u) h i x) hP.α_pos
    have g : ev (∑ j ∈ Ico i (P.run False u).r, (P.run False u).G j) x = P.α * ∑ j ∈ Ico i (M.rd u.1), ev (P.Fu u j) x := by
      simp only [run, false_and, if_false, add_zero, ev_sum, ev_smul, Finset.mul_sum]
    simp only [md0, add_zero, Run.H, ev_add, ev_sub, ev_one, g]
    linarith [mul_le_mul_of_nonneg_right hν (sq_nonneg ‖x‖)], fun _ => by simp [md0], fun _ _ _ _ => by simp [md0]⟩
variable {Φ}
theorem depth_zero_bound (d : M.d = 0) (lf : ¬ M.bot) (hΦ : Φ.Hyp) (hν : 1 + M.r * P.α ≤ Φ.ν) {t : Tree M} (ht : t.Hyp) {φ : M.Hs}
    (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B) {Cdg Ctr Cnm Xdg Xtr : ℝ}
    (a : AdvF hP h Φ t (md0 M) (pickL M 0) φ Cdg Ctr Xdg Xtr) (n0 : P.nameG.adv φ ≤ Cnm) :
    ‖pj M.acc φ‖ ^ 2 - (flat hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ
      ≤ 1.03 * B * (P.εh + P.τ0) + Φ.ζ + (HF Φ t Cdg Ctr Xdg Xtr + (1 + M.r * P.α) * Cnm) := by
  have e : ∀ u : M.Item, pj (atL 0 u) = pj (M.hasI u) := fun u => pj_congr fun b => ⟨atL_has, fun ⟨ac, j, hj, e⟩ => by
    obtain rfl : j = 0 := by have := h.dep_le b.1; omega
    exact ⟨ac, hj, e⟩⟩
  have s := level hP h hΦ (md0_ok hP h hν) pick0 ht a (fun u s y => if wit u s.1 s.2 then ‖y‖ ^ 2 else 0)
    fun u tb ms x hx => by
      have o := hP.run_ok h False u
      have h1 := (o.H_pos (M.rd u.1) tb).nonneg x
      have h2 : 0 ≤ ev ((P.run False u).Vne tb) x := (Pos.sum _ fun ω _ => o.Vpos ω).nonneg x
      have h3 := sq_nonneg ‖x‖
      split_ifs with c w <;> simp only [md0, add_zero] <;> try linarith
      by_cases x0 : x = 0
      · simp [x0]
      obtain ⟨b, -, ac, -, rfl⟩ := pj_support (p := atL 0 u) (x := x) (by rw [e, show pj (M.hasI u) x = x from hx.1]; exact x0)
      have : ev ((P.run False _).H (M.rd _) tb) x + _ = _ :=
        Run.end_eq o c hx fun k => w (k.2.wit h fun n => lf ((h.ALeaf b ac).1 n))
      linarith
  have g : ∀ u j x, ev ((P.run False u).G j) x = P.α * ev (P.Fu u j) x := fun u j x => by
    simp only [run, false_and, if_false, add_zero, ev_smul]
  simp only [pickL, Prog.ex_meas, e, md0, add_zero, ev_H0, g, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at s
  have c1 := hP.cancel_up h (fun _ => True) φ
  simp only [if_true, true_and, and_true] at c1
  have c2 : 0 ≤ ∑ l, if M.kid l then ev (P.El l) φ else 0 :=
    Finset.sum_nonneg fun l _ => by split_ifs; exacts [(hP.El_pos l).nonneg φ, le_rfl]
  have w := weight h (add_nonneg (eta_nonneg h P.C) hΦ.ζ0') hΦ.ζ0 φ
  rw [Data.dn, if_neg lf, if_neg lf, d, hφ] at w
  have a1 := mul_le_mul_of_nonneg_left ((Fu_sum φ).trans (show P.nameT1 φ ≤ 1.03 * (P.τ0 * B) + M.rb * Cnm by
    linarith [k.nameT2 hP h, nameG_le h n0])) hP.α_pos
  have e1 : P.α * P.τ0 = P.τ0 + P.εh := by have := hP.τ0.ne'; rw [α]; field_simp
  have e2 : P.α * (1.03 * (P.τ0 * B)) = 1.03 * B * (P.τ0 + P.εh) := by rw [← e1]; ring
  rw [Data.rb, d] at a1
  push_cast at w a1
  simp only [flat, pickL, Prog.pr, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply, e, md0]
  linarith [(abs_nonneg _).trans n0]
end Par

end QuantumRewinding.WideBottomModel
