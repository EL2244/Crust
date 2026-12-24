import Ml87.Glaze.Moulin.Proof.Engine.SoundLaneSum
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumAns
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumB3
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumLane
-- A copy of `MoulinUnaided.Proof.EngineWitness.Sum`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
namespace Sum
variable {G : Setup} (D : Scene G) (m : Party G → Moulin.Engine.Field G → O) (k : Party G → Keys)

def phs (i : Fin 176) : O := ∑ j ∈ D.t.old, read D j (m j) (k j) (.ph i)
theorem phs_cong {i : Fin 176} (hV : D.V (.ct i) = ∑ j ∈ D.t.old, m j (.ct i)) :
    Cong Q (D.ct i - D.s.a i * ∑ j ∈ D.t.old, (k j).sk) (phs D m k i) := by
  rw [Scene.ct, hV, smul_sum, mul_sum, ← sum_sub_distrib]
  exact Cong.sum _ fun j _ => by rw [sub_eq_add_neg]; exact (cong_cen Q _).symm
theorem size_phs (h : ∀ j ∈ D.t.old, Item1 D j (m j) (k j)) {i : Fin 176} (hi : i ∈ D.cts) :
    size (phs D m k i) ≤ 9 * 2 ^ 48 * D.T := by
  rw [mul_comm]; exact size_sum_le_card _ fun j hj => (h j hj).2 0 (.ph i) ⟨rfl, hi⟩
theorem exact_inl (L : Layout G) (z : Spot → Fq) (x : Spot) : L.exact z (.inl x) = z x := rfl
theorem exact_inr (z : Spot → Fq) (p : Fin 192) (c : Cell) :
    D.L.exact z (.inr (p, c)) = z ((D.pair p).1, c) * z ((D.pair p).2, c) := rfl
def vals : Var → Fq := D.L.exact fun x => ∑ j ∈ D.t.old, cell (read D j (m j) (k j) (.ph x.1)) x.2
theorem vals_inl (i : Fin 176) (c : Cell) : vals D m k (.inl (i, c)) = cell (phs D m k i) c := by
  rw [vals, exact_inl, phs, cell_sum]
theorem vals_inr (p : Fin 192) (c : Cell) : vals D m k (.inr (p, c)) = cell (D.dot p (phs D m k) (phs D m k)) c := by
  rw [vals, exact_inr, Scene.dot, cell_mul, phs, phs, cell_sum, cell_sum]
theorem sum_least {S : Finset (Party G)} (hS : S.Nonempty) (x : O) : ∑ j ∈ S, (if ∀ i ∈ S, j ≤ i then x else 0) = x := by
  rw [sum_eq_single_of_mem (S.min' hS) (S.min'_mem hS) fun j hj hne => if_neg fun h =>
    hne (le_antisymm (h _ (S.min'_mem hS)) (S.min'_le j hj)), if_pos fun i hi => S.min'_le i hi]
theorem J_sum {ι : Type} (S : Finset ι) (sk : ι → O) (lk : ι → Fin 1 → O) (p : Fin 192) :
    ∑ j ∈ S, D.J (sk j) (lk j) p = D.J (∑ j ∈ S, sk j) (∑ j ∈ S, lk j) p := by
  have := map_sum' (fun x : O × (Fin 1 → O) => D.J x.1 x.2 p) (fun x y => J_add D p _ _ _ _) S fun j => (sk j, lk j)
  rw [← this, Prod.fst_sum, Prod.snd_sum]
theorem Ξ_sum {ι : Type} (S : Finset ι) (sk : ι → O) (lk : ι → Fin 1 → O) (c : Fin 36) :
    ∑ j ∈ S, D.Ξ c 0 0 (sk j) (lk j) = D.Ξ c 0 0 (∑ j ∈ S, sk j) (∑ j ∈ S, lk j) := by
  have := map_sum' (fun x : O × (Fin 1 → O) => D.Ξ c 0 0 x.1 x.2)
    (fun x y => by simpa only [add_zero, Prod.fst_add, Prod.snd_add] using Ξ_add D c 0 0 0 0 x.1 y.1 x.2 y.2) S fun j => (sk j, lk j)
  rw [← this, Prod.fst_sum, Prod.snd_sum]
theorem Ξ_lane (l : Fin 3) {d : ℕ} (hd : d < 8) (h : 12 + 8 * l.val + d < 36) (sk : O) (lk : Fin 1 → O) :
    D.Ξ ⟨12 + 8 * l + d, h⟩ 0 0 sk lk = D.weigh l d (D.J sk lk) fun i => -(D.s.a i * sk) := by
  rw [Scene.Ξ, if_neg (by simp only; omega)]
  show D.weigh ((12 + 8 * l.val + d - 12) / 8) ((12 + 8 * l.val + d - 12) % 8) _ _ = _
  rw [show (12 + 8 * l.val + d - 12) / 8 = l by omega, show (12 + 8 * l.val + d - 12) % 8 = d by omega]
theorem on_run (f : Form) (hf : ∀ v, f.1 v ≠ 0 → InRun D.L v) (σ : Var → Fq) : f.on σ =
    ∑ p ∈ D.pairs, ∑ c, f.1 (.inr (p, c)) * σ (.inr (p, c)) + ∑ i ∈ D.cts, ∑ c, f.1 (.inl (i, c)) * σ (.inl (i, c)) := by
  refine (Sound.on_split f σ).trans ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · refine (sum_subset (subset_univ _) fun p _ hp => sum_eq_zero fun c _ => ?_).symm
    rw [not_not.1 fun h => hp (mem_filter.2 ⟨mem_univ _, hf (.inr (p, c)) h⟩), zero_mul]
  · refine (sum_subset (subset_univ _) fun i _ hi => sum_eq_zero fun c _ => ?_).symm
    rw [not_not.1 fun h => hi (mem_filter.2 ⟨mem_univ _, hf (.inl (i, c)) h⟩), zero_mul]

variable {D m k} (hG : G.Ok) (ht : D.t.Ok) (hL : D.L.Fits D.t)
  (hV : ∀ f : Moulin.Engine.Field G, f.step ≤ 2 → D.V f = ∑ j ∈ D.t.old, m j f)
  (h : ∀ j ∈ D.t.old, Item1 D j (m j) (k j) ∧ Item2 D (m j) (k j))
include hG ht hV h
theorem joined {p : Fin 192} : Cong Q (D.J0 p + D.J (∑ j ∈ D.t.old, (k j).sk) (∑ j ∈ D.t.old, lk D (m j) (k j)) p)
    (D.dot p (phs D m k) (phs D m k)) := by
  have e : ∑ j ∈ D.t.old, lk D (m j) (k j) =
      fun r => D.Ω r - (∑ j ∈ D.t.old, (k j).sk) * (∑ j ∈ D.t.old, (k j).sk) := funext fun r => by
    rw [(omega_sum D m k hG ht hV h).2 r, add_sub_cancel_left, Finset.sum_apply]
  rw [e]
  exact J0_add_J D p _ fun i _ => (phs_cong D m k (hV _ one_le_two)).symm
include hL
theorem cells_sum (h3 : ∀ j ∈ D.t.old, Item3 D j (m j) (k j)) {p : Fin 192} (hp : p ∈ D.pairs) (c : Cell) :
    cell (products D.T (∑ j ∈ D.t.old, m j (.x p))) c =
      vals D m k (.inr (p, c)) + ∑ j ∈ D.t.old, cell (hm D j (m j) (k j) p) c := by
  have hT := card_old hG ht
  have hs := fun i hi => (size_phs D m k (fun j hj => (h j hj).1) (i := i) hi).trans (Nat.mul_le_mul_left _ hT.2)
  have hw : size (D.dot p (phs D m k) (phs D m k)) ≤ 2 ^ 131 := (size_mul_le _ _).trans ((Nat.mul_le_mul
    ((len1_le _).trans (Nat.mul_le_mul_left _ (hs _ (Sound.pair_cts hL hp).1))) (hs _ (Sound.pair_cts hL hp).2)).trans
    (by norm_num))
  have hJ : Cong Q (∑ j ∈ D.t.old, Jof D j (m j) (k j) p) (D.dot p (phs D m k) (phs D m k)) := by
    simp only [Jof]
    rw [sum_add_distrib, J_sum, sum_least (card_pos.1 (lt_of_lt_of_le two_pos hT.1)), add_comm]
    exact joined hG ht hV h
  have := products_cong D.T le_rfl hT.2 (fun j => m j (.x p)) _ _ hJ hw fun j hj n hn => (h3 j hj p hp).2 n hn
  rw [cell_congr this, cell_add, cell_sum, vals_inr]; rfl
theorem t20_sum (h6 : ∀ c, D.V (.line (.cl c)) = ∑ j ∈ D.t.old, m j (.line (.cl c))) (h5 : ∀ j ∈ D.t.old, Item4 D (m j) (k j))
    (hl : ∀ l, (D.lane l).2 = (D.lane l).1.on (vals D m k) + (D.lane l).1.2 ∧ ∀ v, (D.lane l).1.1 v ≠ 0 → InRun D.L v) :
    D.E7 := by
  have hT := (card_old hG ht).2
  refine t20_of D (S := D.t.old) _ _ (phs D m k) (fun p => D.dot p (phs D m k) (phs D m k)) (fun j l d =>
    co (cen Q (nth (fun c => m j (.line (.cl c)) - D.Ξ c 0 0 (k j).sk (lk D (m j) (k j))) (12 + 8 * l + d))) 0)
    (fun i _ => phs_cong D m k (hV _ one_le_two)) (fun p _ => joined hG ht hV h) (fun l d hd => ?_) (fun l d hd => ?_) hT
    fun l => ?_
  · have hc : 12 + 8 * l.val + d < 36 := by omega
    simp only [Sound.nth_of_lt _ hc]
    rw [h6, ← Ξ_lane D l hd hc, ← Ξ_sum, ← co_sum, ← co_add, ← sum_add_distrib]
    exact (cong_iff _ _ _).1 (Cong.sum _ fun j _ => by rw [sub_eq_add_neg]; exact cong_add_cen Q _ _) 0
  · have h1 := lane_small D hL hT (fun i hi => size_phs D m k (fun j hj => (h j hj).1) hi) l d
    have h2 := sum_le_card_nsmul D.t.old _ _ fun j hj => (h5 j hj l).1 d hd
    have hT' : (D.T : ℤ) ≤ 128 := by exact_mod_cast hT
    have h0 : (0 : ℤ) ≤ D.T := Int.natCast_nonneg _
    have h3 : (D.T : ℤ) ^ 2 ≤ 128 * D.T := by rw [sq]; exact mul_le_mul_of_nonneg_right hT' h0
    rw [nsmul_eq_mul, show ((#D.t.old : ℕ) : ℤ) = D.T from rfl] at h2
    linarith
  · simp only [mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm, Int.cast_add, Int.cast_sum D.t.old, sum_eq_zero fun j hj => (h5 j hj l).2, add_zero, const_weigh,
      (hl l).1, add_sub_cancel_right, on_run D _ (hl l).2, Sound.nth_fin]
    simp only [vals_inl, vals_inr]
end Sum
open MoulinUnaided.Engine.Witness.Sum in
theorem sums_hold : Sums := by
  intro G D m k hG ht hL S Summed val
  have hT := (card_old hG ht).2
  refine ⟨fun hs f => ⟨In_sum ?_ _ _ fun j hj => (hs j hj f).1, fun i hi hf => sum_of hs hi hf⟩, fun hV h =>
    ⟨(omega_sum D m k hG ht hV h).1, fun h3 p hp c => ?_, fun h6 h5 hl => ?_⟩, fun pr => ⟨t16_sum pr, fun γ h8 h => ?_⟩⟩
  · rcases f with l | _ | _ | _ | _ | _ | l | l <;> (try cases l) <;> simp only [Field.stride, Relation.stride, Part.stride] <;>
      norm_num
  · exact cells_sum hG ht hL hV h h3 hp c
  · exact t20_sum hG ht hL hV h (fun c => h6 _ le_rfl) h5 hl
  · have hV (f : Moulin.Engine.Field G) : D.V f = ∑ j ∈ D.t.old, m j f := h8 f (by
      rcases f with l | _ | _ | _ | _ | _ | _ | _ <;> (try cases l) <;> simp only [Field.step] <;> norm_num)
    exact ⟨t18_sum D γ m _ hT hV (fun j _ => ⟨fun _ _ => rfl, rfl⟩) (fun j hj => (h j hj).1) (fun j hj => (h j hj).2.1)
      (fun j hj => (h j hj).2.2.1) fun j hj => (h j hj).2.2.2.1, t19_sum D m pr (fun c => hV _) fun j hj => (h j hj).2.2.2.2⟩
end MoulinUnaided.Engine.Witness
