import MoulinUnaided.Proof.Whole.Channels.DrawTop
import MoulinUnaided.Whole.Coins.FromG
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws.Hash
open Classical Function Common Shared.Gauss
open scoped ENNReal
open Shared.Gauss.Tool.Hyb (both tab nil avg_map avg_bind' avg_comm avg_const avg_add avg_mono avg_update val_ret val_draw val_ask)
variable {ι L Z β B : Type} {V : Z → Type} {K : ℕ} (read : L → PMF ℕ → Option (B → ℕ))

def cell (f : ι → Fin K → B) (y : ι × ℕ × L × PMF ℕ) : PMF ℕ :=
  if h : y.2.1 < K then (read y.2.2.1 y.2.2.2).elim y.2.2.2 fun r => .pure (r (f y.1 ⟨y.2.1, h⟩)) else y.2.2.2
def counted (f : ι → Fin K → B) (y : Draw ι L) (n : ι → ℕ) : PMF (ℕ × (ι → ℕ)) :=
  (cell read f (y.1, n y.1, y.2)).map (·, update n y.1 (n y.1 + 1))
variable [Fintype ι] [Fintype B] [Nonempty B]
theorem avg_cell (c : ι) (i : Fin K) (φ : (ι → Fin K → B) → ℝ≥0∞) :
    avg (unif B) (fun b => avg (unif (ι → Fin K → B)) fun f => φ (update f c (update (f c) i b))) = avg (unif _) φ := by
  have e (b : B) : avg (unif (Fin K → B)) (fun w => avg (unif (ι → Fin K → B)) fun f => φ (update f c (update w i b))) =
      avg (unif (ι → Fin K → B)) fun f => φ (update f c (update (f c) i b)) := by
    simpa only [update_self, update_idem] using
      avg_update (β := Fin K → B) (d := inferInstance) c fun f => φ (update f c (update (f c) i b))
  have one (ψ : (Fin K → B) → ℝ≥0∞) : avg (unif B) (fun b => avg (unif (Fin K → B)) fun w => ψ (update w i b)) =
      avg (unif (Fin K → B)) ψ := by convert avg_update (d := inferInstance) i ψ
  simp only [← e]
  rw [one fun w => avg (unif (ι → Fin K → B)) fun f => φ (update f c w), avg_update c φ]
variable (K) in
def unread (δ : ℝ) (n : ι → ℕ) : ℝ≥0∞ := ∑ c, (K - n c : ℕ) * ENNReal.ofReal δ
theorem unread_step (δ : ℝ) (n : ι → ℕ) (c : ι) :
    unread K δ (update n c (n c + 1)) + (if n c < K then .ofReal δ else 0) ≤ unread K δ n := by
  unfold unread
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ (fun c => _ * _) (Finset.mem_univ c),
    add_right_comm, update_self]
  refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun c' h => by rw [update_of_ne (Finset.ne_of_mem_erase h)]))
  split_ifs with h
  · rw [show K - n c = K - (n c + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul]
  · rw [add_zero]; exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
variable {read}
theorem read_le {δ : ℝ} (hr : Reads read δ) {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {p' : Keyed ι L V β} (h : Marks p p')
    (ν : (z : Z) → PMF (V z)) {fin : β → ℝ≥0∞} (one : ∀ b, fin b ≤ 1) (n : ι → ℕ) (g : (ι → Fin K → B) → ι → Fin K → B)
    (hg : ∀ f c (i : Fin K), n c ≤ i → g f c i = f c i) (S : Tab V) :
    avg (unif _) (fun f => val (both (counted read (g f)) ν) (fun b _ => fin b) p' (n, S)) ≤
      val (both nil ν) (fun b _ => fin b) p ((), S) + unread K δ n := by
  have plus {γ : Type} (q : PMF γ) (φ : γ → ℝ≥0∞) (c : ℝ≥0∞) : avg q (fun a => φ a + c) = avg q φ + c := by
    rw [avg_add, Tool.Hyb.avg_const]
  induction h generalizing n g S with
  | ret b => simp [Tool.Hyb.avg_const]
  | ask z _ ih =>
    simp only [Tool.Hyb.val_ask, both, Tool.Hyb.avg_map]
    rw [avg_comm, ← plus]
    exact avg_mono _ fun r => ih _ _ _ hg _
  | fresh p _ ih =>
    simp only [Tool.Hyb.val_draw]
    rw [avg_comm, ← plus]
    exact avg_mono _ fun r => ih _ _ _ hg _
  | @keyed γ p c l k k' _ ih =>
    have up (c' : ι) : n c' ≤ update n c (n c + 1) c' := by
      by_cases e : c' = c
      · subst e; rw [update_self]; omega
      · rw [update_of_ne e]
    have back (φ : γ → ℝ≥0∞) : avg (p.map (code p)) (fun j => φ (value p j)) = avg p φ := by
      rw [Tool.Hyb.avg_map]
      exact le_antisymm (avg_le_avg fun b hb => by rw [value_code p hb])
        (avg_le_avg fun b hb => by rw [value_code p hb])
    have fresh : avg (unif _) (fun f => avg (p.map (code p)) fun j =>
        val (both (counted read (g f)) ν) (fun b _ => fin b) (k' (value p j)) (update n c (n c + 1), S)) ≤
        avg p (fun a => val (both nil ν) (fun b _ => fin b) (k a) ((), S)) + unread K δ n := by
      rw [avg_comm, ← back, ← plus]
      exact avg_mono _ fun j => (ih _ _ _ (fun f c' i l => hg f c' i ((up c').trans l)) _).trans
        (add_le_add le_rfl (le_self_add.trans (unread_step δ n c)))
    simp only [Tool.Hyb.val_ask, Tool.Hyb.val_draw, both, counted, cell]
    by_cases lt : n c < K
    · cases e : read l (p.map (code p)) with
      | none => simpa only [dif_pos lt, Option.elim_none, Tool.Hyb.avg_map _ (·, _), Tool.Hyb.avg_map _ fun r : ℕ × _ => (r.1, r.2, S)] using fresh
      | some r =>
        simp only [dif_pos lt, Option.elim_some, Tool.Hyb.avg_map, avg_pure, hg _ c ⟨n c, lt⟩ le_rfl]
        rw [← avg_cell c ⟨n c, lt⟩]
        simp only [update_self]
        refine (avg_mono _ fun b => ih _ _ (fun f => g (update f c (update (f c) ⟨n c, lt⟩ b))) (fun f c' i l => ?_) S).trans ?_
        · rw [hg _ c' i ((up c').trans l)]
          by_cases e : c' = c
          · subst e
            rw [update_self] at l
            rw [update_self, update_of_ne fun e => by subst e; simp at l]
          · rw [update_of_ne e]
        · have s := unread_step (K := K) δ n c
          rw [if_pos lt, add_comm] at s
          rw [plus, ← back]
          refine le_trans (add_le_add ?_ le_rfl) ((add_assoc ..).trans_le (add_le_add le_rfl s))
          exact (Tool.Hyb.avg_map _ r fun j => val (both nil ν) (fun b _ => fin b) (k (value p j)) ((), S)).ge.trans
            (Quantum.Nearby.mean_le (hr l _ r e) _ fun _ => Tool.Hyb.val_le_one _ _ (fun b _ => one b) _ _)
    · simpa only [dif_neg lt, Tool.Hyb.avg_map _ (·, _), Tool.Hyb.avg_map _ fun r : ℕ × _ => (r.1, r.2, S)] using fresh
  | cut p q f _ ih => refine (ih _ _ hg _).trans_eq ?_; simp only [Tool.Hyb.val_draw, avg_bind', Tool.Hyb.avg_map]
end MoulinUnaided.Whole.Draws.Hash
