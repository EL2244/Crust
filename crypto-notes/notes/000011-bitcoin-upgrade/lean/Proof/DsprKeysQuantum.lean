import Spec.DsprForms
import Proof.DsprQuantum
/-! The quantum bound for DM-DSPR: Step 2 alone. -/
open ENNReal Sylvanite Sylvanite.Quantum Sylvanite.Hidden Classical Upgrade.Run Upgrade.Plant
namespace Upgrade.Dspr.Keys.Q
variable {K M Y : Type} {G : Reg (K × M)} {A : QAttacker K M Y G} {q : ℕ}

def world (H : K × M → Y) (msg : K → M) : World (fun _ : K × M => Y) (Answer (K := K) M Y) Unit where
  O _ := H
  g c s := (answer H msg c, s)

def cq (h : K × M → ℝ≥0∞) (_ : Unit) : Call K M → ℝ≥0∞ := Sum.elim h 0

variable [Fintype K] [Fintype M] [Fintype Y] [Nonempty M] [Nonempty Y]

omit [Fintype K] [Fintype Y] [Nonempty M] [Nonempty Y] in
theorem planted (hA : A.Cost (weight 1 cost) q) (msg : K → M) (k : K) (H H' : K × M → Y)
    (l : Miss Finset.univ (k, msg k) (H (k, msg k)) H) (ψ) :
    let h := fun x : K × M => ind (x.1 = k) * ind (H (k, msg k) = H' x)
    6 * fin (world H msg) (fun a _ => ind (a = some k)) A () ψ ≤
      10 * fin (world (plant Finset.univ (k, msg k) H H') msg) (fun a _ => ind (a = some k)) A () ψ
        + 15 * (4 * q * hits (world H msg) (fun _ => h) (cq h) A () ψ) := by
  intro h
  have hh : ∀ x, plant Finset.univ (k, msg k) H H' x ≠ H x → 1 ≤ h x := fun x e => by
    have := plant_ne _ _ e
    simp [h, ind, this.1, this.2.2 l]
  have := hybrid (X := world (plant Finset.univ (k, msg k) H H') msg) (X' := world H msg) (fq := fun _ => h) (fc := cq h)
    (fun _ => hh) (fun s y e => by
      cases y with
      | inl x => exact ⟨hh x fun k => e (by simp only [world, answer, k]), le_rfl⟩
      | inr _ => exact (e rfl).elim)
    (u := 0) (v' := 0) (u' := fun a _ => 6 * ind (a = some k)) (v := fun a _ => 10 * ind (a = some k)) (C := 15)
    (fun a s x y => by
      have := weighted 6 10 15 (by norm_num) (by norm_num) y x
      rw [enorm_sub_rev] at this
      by_cases c : a = some k
      · simpa [ind_pos c] using this
      · simp [ind_neg c]) hA () ψ
  rwa [fin_zero, fin_zero, zero_add, add_zero, fin_mul, fin_mul] at this

theorem game_eq (b : Bool) : game A.den (some b) = avg fun msg : K → M => ∑ k, avg fun H : K × M → Y =>
    ind (Miss Finset.univ (k, msg k) (H (k, msg k)) H ↔ b) * fin (world H msg) (fun a _ => ind (a = some k)) A () G.init.1 := by
  rw [apply_eq]
  simp only [game, bind, pure, ex_bind, ex_pure]
  rw [ex_comm]
  refine ex_congr _ fun msg _ => ?_
  simp only [avg_eq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun H _ => ?_)
  simp only [← fin_mul, ← fin_sum]
  rw [← ex_den_eq (fun x => Comp.ask (R := Answer M Y) (.inl x)) (fun _ _ => by simp [world, answer])]
  refine Eq.trans ?_ (congrArg (Ex · _) (Comp.eval_eq_run ..).symm)
  rw [ex_map]
  refine ex_congr _ fun a _ => ?_
  cases a with
  | none => simp [ind]
  | some k =>
    have : (∀ m, H (k, m) = H (k, msg k) → m = msg k) ↔ Miss Finset.univ (k, msg k) (H (k, msg k)) H :=
      forall_congr' fun _ => by simpa using not_imp_not.symm
    rw [Finset.sum_eq_single k (fun j _ e => by simp [ind, e.symm]) (by simp)]
    cases b <;> simp [ind, this]

theorem quantum (hA : A.Cost (weight 1 cost) q) (hN : 32 ≤ Fintype.card Y) (hM : Fintype.card Y ≤ Fintype.card M) :
    right A.den - wrong A.den ≤ 16 * q ^ 2 / Fintype.card Y := by
  refine Dspr.Q.real_le (c := 16) (PMF.apply_ne_top _ _) Fintype.card_pos ?_
  rw [game_eq, game_eq, ← ex_const (PMF.uniformOfFintype (K → M)) (_ * _ * _), ← ex_add]
  refine ex_mono _ fun msg _ => (ENNReal.mul_le_mul_iff_right (a := 30) (by simp) (by simp)).1 ?_
  simp only [Bool.false_eq_true, iff_true, iff_false, mul_add, Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => le_of_eq_of_le (by norm_num)
    (odds Finset.univ (k, msg k) hN hM _ _ fun H H' l => planted hA msg k H H' l G.init.1)).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (by norm_num) ?_
  simp only [ex_const_mul, ← Finset.mul_sum]
  have : (∑ k, avg fun H : K × M → Y => avg fun H' : K × M → Y => hits (world H msg)
      (fun _ x => ind (x.1 = k) * ind (H (k, msg k) = H' x)) (cq fun x => ind (x.1 = k) * ind (H (k, msg k) = H' x)) A ()
        G.init.1) ≤ q * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    simp only [avg_eq (α := K × M → Y) fun H => avg _, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← avg_eq]
    refine ex_le_of_le _ fun H _ => ?_
    have one : ∀ x : K × M, (∑ k, avg fun H' : K × M → Y => ind (x.1 = k) * ind (H (k, msg k) = H' x))
        ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ := fun x => by
      rw [Finset.sum_eq_single x.1 (fun k _ e => by simp [ind_neg e.symm, ex_const]) (by simp)]
      simp only [ind_pos, one_mul]
      rw [avg_apply x fun y => ind (H (x.1, msg x.1) = y), avg_eq_le]
    simp only [← tot_ex, ← tot_sum]
    refine (tot_le (a := 0) (by simp [ex_const]) (fun _ => one) (fun s y => ?_) hA ..).trans (by simp [Ket.nsq_eq])
    cases y with
    | inl x => simpa [cq, cost] using one x
    | inr k => simp [cq, ex_const]
  refine (mul_le_mul_right (mul_le_mul_right this _) _).trans_eq ?_
  push_cast; ring

end Upgrade.Dspr.Keys.Q
