import Ml87.Glaze.Moulin.Proof.Engine.BaseLaw
import Ml87.Glaze.Moulin.Proof.Engine.FactsStrandRing
-- A copy of `Moulin.Proof.Engine.BaseEachLaw`, cut to what is used here, with no constant changed.
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine.Base
open Classical Finset Function
open scoped ENNReal
variable {Q' ι β γ : Type} {R : Q' → Type} (a : (x : Q') → PMF (R x))

theorem map_apply_inj {f : β → γ} (hf : Injective f) (p : PMF β) (b : β) : (p.map f) (f b) = p b := by
  rw [PMF.map_apply, tsum_eq_single b fun b' hb' => by rw [if_neg fun h => hb' (hf h).symm]]
  simp
theorem map_apply_out {f : β → γ} {c : γ} (hc : ∀ b, f b ≠ c) (p : PMF β) : (p.map f) c = 0 := by
  rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun b => by rw [if_neg fun h => hc b h.symm]
theorem map_apply_equiv (e : β ≃ γ) (p : PMF β) (c : γ) : (p.map e) c = p (e.symm c) := by
  conv_lhs => rw [← e.apply_symm_apply c]
  exact map_apply_inj e.injective p _

theorem map_apply_inj' {f : β → γ} (hf : Injective f) (p : PMF β) {b : β} {c : γ} (hc : f b = c) : (p.map f) c = p b :=
  hc ▸ map_apply_inj hf p b

theorem each_apply {n : ℕ} (P : Fin n → PMF β) (v : Fin n → β) : each n P v = ∏ i, P i (v i) := by
  induction n with
  | zero => show PMF.pure Fin.elim0 v = _; simp [PMF.pure_apply, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    show ((P 0).bind fun b => (each n fun i => P i.succ).bind fun w => PMF.pure (Fin.cons b w)) v = _
    rw [PMF.bind_apply, tsum_eq_single (v 0) (fun b hb => by
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 (fun w => by
        rw [PMF.pure_apply, if_neg (fun h => hb (by rw [h]; simp))]; simp), mul_zero])]
    rw [PMF.bind_apply, tsum_eq_single (Fin.tail v) (fun w hw => by
      rw [PMF.pure_apply, if_neg (fun h => hw (by rw [h]; rfl)), mul_zero])]
    rw [PMF.pure_apply, if_pos (Fin.cons_self_tail v).symm, mul_one, ih, Fin.prod_univ_succ]
    rfl
theorem lawOf_each_eq {n : ℕ} (f : Fin n → Coin.Prog Q' R β) : lawOf a (each n f) = each n fun i => lawOf a (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show lawOf a (f 0 >>= fun b => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons b w : Fin (n + 1) → β)) = _
    rw [lawOf_bind]
    show _ = (lawOf a (f 0)).bind fun b =>
      (each n fun i => lawOf a (f i.succ)).bind fun w => PMF.pure (Fin.cons b w : Fin (n + 1) → β)
    congr 1; funext b
    rw [lawOf_bind, ih]; rfl

theorem mean_each_succ {n : ℕ} (P : Fin (n + 1) → PMF β) (g : (Fin (n + 1) → β) → ℝ≥0∞) :
    mean (each (n + 1) P) g = mean (P 0) fun b => mean (each n fun i => P i.succ) fun w => g (Fin.cons b w) := by
  show mean ((P 0).bind fun b => (each n fun i => P i.succ).bind fun w => PMF.pure (Fin.cons b w : Fin (n + 1) → β)) g = _
  simp only [mean_bind, mean_pure]
theorem each_map {m : Type → Type} [Monad m] [LawfulMonad m] {n : ℕ} (f : Fin n → β → γ) (p : Fin n → m β) :
    each n (fun i => f i <$> p i) = (fun v i => f i (v i)) <$> each n p := by
  induction n with
  | zero => show (pure Fin.elim0 : m (Fin 0 → γ)) = _ <$> pure Fin.elim0; rw [map_pure]; congr 1; funext i; exact i.elim0
  | succ n ih =>
    show (do let a ← f 0 <$> p 0; let v ← each n (fun i => f i.succ <$> p i.succ); pure (Fin.cons a v : Fin (n + 1) → γ)) =
      _ <$> (do let a ← p 0; let v ← each n (fun i => p i.succ); pure (Fin.cons a v : Fin (n + 1) → β))
    rw [ih]
    simp only [bind_map_left, map_bind, bind_pure_comp, Functor.map_map]
    congr 1; funext b; congr 1; funext w; funext i
    exact Fin.cases rfl (fun i => rfl) i
theorem each_bind {n : ℕ} (P : Fin n → PMF β) (F : Fin n → β → PMF γ) :
    each n (fun i => (P i).bind (F i)) = (each n P).bind fun v => each n fun i => F i (v i) := by
  induction n with
  | zero => show PMF.pure Fin.elim0 = (PMF.pure Fin.elim0).bind fun _ => PMF.pure Fin.elim0; rw [PMF.pure_bind]
  | succ n ih =>
    refine ext_mean fun g => ?_
    rw [mean_each_succ, mean_bind]
    conv_rhs => rw [mean_bind, mean_each_succ]
    refine congrArg _ (funext fun b => ?_)
    rw [ih (fun i => P i.succ) (fun i => F i.succ)]
    simp only [mean_bind]
    rw [mean_comm (F 0 b)]
    refine congrArg _ (funext fun u => ?_)
    rw [mean_each_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
theorem mean_each_prod {n : ℕ} (P : Fin n → PMF β) (g : Fin n → β → ℝ≥0∞) :
    mean (each n P) (fun v => ∏ i, g i (v i)) = ∏ i, mean (P i) (g i) := by
  induction n with
  | zero => show mean (PMF.pure Fin.elim0) _ = _; simp
  | succ n ih =>
    rw [mean_each_succ, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, ih fun i => P i.succ]
    rw [show (fun b => g 0 b * ∏ i : Fin n, mean (P i.succ) (g i.succ)) =
      fun b => (∏ i : Fin n, mean (P i.succ) (g i.succ)) * g 0 b from funext fun b => mul_comm _ _, mean_mul, mul_comm]
theorem mean_each_update {n : ℕ} (P : Fin n → PMF β) (i : Fin n) (g : (Fin n → β) → ℝ≥0∞) :
    mean (each n P) g = mean (P i) fun b => mean (each n P) fun v => g (update v i b) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [mean_each_succ]
      simp only [mean_each_succ, Fin.update_cons_zero, mean_const]
    · rw [mean_each_succ]
      simp only [mean_each_succ]
      rw [mean_comm (P j.succ) (P 0)]
      refine congrArg _ (funext fun b => ?_)
      rw [ih (fun k => P k.succ) j]
      refine congrArg _ (funext fun c => ?_)
      refine congrArg _ (funext fun w => ?_)
      rw [← Fin.cons_update]

theorem lawOf_family_eq [Fintype ι] (p : ι → Coin.Prog Q' R β) : lawOf a (family p) =
    (each _ fun i => lawOf a (p ((Fintype.equivFin ι).symm i))).map (· ∘ Fintype.equivFin ι) := by
  rw [family, lawOf_map, lawOf_each_eq]
theorem lawOf_family_apply [Fintype ι] (p : ι → Coin.Prog Q' R β) (v : ι → β) : lawOf a (family p) v = ∏ i, lawOf a (p i) (v i) := by
  rw [lawOf_family_eq]
  let e := Fintype.equivFin ι
  have : (fun w : Fin (Fintype.card ι) → β => w ∘ e) = ⇑(Equiv.arrowCongr e.symm (Equiv.refl β)) := rfl
  rw [this, map_apply_equiv, each_apply]
  exact Fintype.prod_equiv e.symm _ _ fun i => rfl
theorem lawOf_bind_congr2 {Q₂ α : Type} {R₂ : Q₂ → Type} (a' : (x : Q₂) → PMF (R₂ x)) {p : Coin.Prog Q' R α}
    {p' : Coin.Prog Q₂ R₂ α} {f : α → Coin.Prog Q' R β} {f' : α → Coin.Prog Q₂ R₂ β} (hp : lawOf a p = lawOf a' p')
    (hf : ∀ v, lawOf a (f v) = lawOf a' (f' v)) : lawOf a (p >>= f) = lawOf a' (p' >>= f') := by
  rw [lawOf_bind, lawOf_bind, hp]; simp only [hf]

variable {d : ℕ}
theorem co_poly_nth (v : Fin (16384 / d) → ℤ) (i : Fin (16384 / d)) : co (poly d (nth v)) (d * i) = v i := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by have := i.isLt; simp [h] at this
  rw [co_poly, if_pos ⟨dvd_mul_right d i, by rw [Nat.mul_div_cancel_left _ hd]; exact i.isLt⟩,
    Nat.mul_div_cancel_left _ hd, nth, dif_pos i.isLt]
theorem poly_congr {w w' : ℕ → ℤ} (h : ∀ i < 16384 / d, w i = w' i) : poly d w = poly d w' :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
theorem In_poly_nth (v : Fin (16384 / d) → ℤ) : In d (poly d (nth v)) := by
  unfold In strand
  exact poly_congr fun i hi => by simp only [add_zero]; rw [show nth v i = v ⟨i, hi⟩ from dif_pos hi]; exact co_poly_nth v ⟨i, hi⟩
theorem poly_nth_co {x : O} (hx : In d x) : poly d (nth fun i : Fin (16384 / d) => co x (d * i)) = x := by
  unfold In strand at hx
  conv_rhs => rw [← hx]
  exact poly_congr fun i hi => by simp [nth, hi]
theorem poly_nth_inj : Injective fun v : Fin (16384 / d) → ℤ => poly d (nth v) := fun v w h => funext fun i => by
  rw [← co_poly_nth v i, ← co_poly_nth w i]; exact congrArg (co · _) h
theorem pos_poly_add (hd : d ∣ 16384) (N : ℕ) {x : O} (hx : In d x) (v : Fin (16384 / d) → ℤ) :
    pos N (poly d (nth v) + x) = poly d (nth fun i : Fin (16384 / d) => (v i + co x (d * i)) % N) := by
  refine ext_co fun j hj => ?_
  rw [pos, co_onCo, if_pos hj, co_add]
  by_cases hj' : d ∣ j
  · obtain ⟨i, rfl⟩ := hj'
    have hi : i < 16384 / d := by
      obtain ⟨m, hm⟩ := hd
      have h0 : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hm
      rw [hm, Nat.mul_div_cancel_left _ h0]; exact Nat.lt_of_mul_lt_mul_left (hm ▸ hj)
    rw [co_poly_nth v ⟨i, hi⟩, co_poly_nth _ ⟨i, hi⟩]
  · rw [co_poly, co_poly, if_neg fun h => hj' h.1, if_neg fun h => hj' h.1, (In_iff hd).1 hx j hj', add_zero, Int.zero_emod]
end Moulin.Engine.Base
