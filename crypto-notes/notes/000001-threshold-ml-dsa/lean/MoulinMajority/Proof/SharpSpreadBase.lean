import MoulinMajority.Proof.KemApart
import MoulinMajority.Proof.KemFailTop
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Spread
open Classical Finset Function Shared.Games Common MoulinMajority.KemHyb Shared.Gauss.Tool.Hyb
open scoped ENNReal
variable {G : Setup} (k : Kit G)

abbrev made (d : Dig) (c : Coins) : Bytes := (k.K.enc (k.K.gen d).1 c).1
theorem hit_eq (d : Dig) (ct : Bytes) : hit k d ct = (unif Coins).map (made k d) ct := by
  rw [PMF.map_apply]; unfold hit avg
  refine tsum_congr fun c => ?_
  by_cases h : ct = made k d c <;> simp [h, indB]
theorem mean_hit (d d' : Dig) : avg (unif Coins) (fun c => hit k d' (made k d c)) = ∑' ct, hit k d ct * hit k d' ct := by
  rw [← Shared.Gauss.Tool.Hyb.avg_map (unif Coins) (made k d) (hit k d')]; simp only [hit_eq k d]; rfl
theorem cross_le (d d' : Dig) : avg (unif Coins) (fun c => hit k d' (made k d c)) ≤ col k d + col k d' := by
  rw [mean_hit, col, col, mean_hit, mean_hit, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ct => ?_
  rcases le_total (hit k d ct) (hit k d' ct) with h | h
  exacts [(mul_le_mul' h le_rfl).trans le_add_self, (mul_le_mul' le_rfl h).trans le_self_add]
def hosts : Finset (Party G) := univ.filter fun h => k.host h = h
def mass (x : Party G → Dig) (ct : Bytes) : ℝ≥0∞ := ∑ h ∈ hosts k, hit k (x h) ct
def phi (x : Party G → Dig) (l : List Bytes) : ℝ≥0∞ := (l.map (mass k x)).sum
def cap (x : Party G → Dig) : ℝ≥0∞ := #(hosts k) * ∑ h ∈ hosts k, col k (x h)
def pot (x : Party G → Dig) (l : List Bytes) : ℝ≥0∞ := indB (decide ¬ l.Nodup) +
  (((k.m - l.length : ℕ) : ℝ≥0∞) * phi k x l + ((k.m - l.length : ℕ) : ℝ≥0∞) ^ 2 * cap k x)
variable {k} {x : Party G → Dig} {h : Party G}
theorem mass_mean (hh : k.host h = h) : avg (unif Coins) (fun c => mass k x (made k (x h) c)) ≤ 2 * cap k x := by
  have one (j) (m : j ∈ hosts k) : col k (x j) ≤ ∑ h ∈ hosts k, col k (x h) :=
    Finset.single_le_sum (f := fun h => col k (x h)) (fun _ _ => zero_le) m
  unfold mass cap
  rw [avg_fsum, mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j m => (cross_le k _ _).trans ?_
  rw [two_mul]; exact add_le_add (one h (by simp [hosts, hh])) (one j m)
theorem meet (hh : k.host h = h) (l : List Bytes) :
    avg (unif Coins) (fun c => indB (decide ¬ (l ++ [made k (x h) c]).Nodup)) ≤ indB (decide ¬ l.Nodup) + phi k x l := by
  calc _ ≤ avg (unif Coins) (fun c => indB (decide ¬ l.Nodup) + (l.map fun e => indB (decide (e = made k (x h) c))).sum) :=
        avg_mono _ fun c => by
          by_cases n : l.Nodup
          · by_cases m : made k (x h) c ∈ l
            · refine (ind_le _).trans (le_add_left (le_of_eq_of_le ?_ (List.le_sum_of_mem (List.mem_map.2 ⟨_, m, rfl⟩))))
              simp [indB]
            · have : (l ++ [made k (x h) c]).Nodup := List.nodup_append.2 ⟨n, List.nodup_singleton _, fun a u b v e => m (by
                rw [List.mem_singleton.1 v] at e; exact e ▸ u)⟩
              simp [this, indB]
          · exact (ind_le _).trans (le_add_right (by simp [n, indB]))
    _ ≤ _ := by
      rw [avg_add, Shared.Gauss.Tool.Hyb.avg_const, avg_list_sum]
      refine add_le_add le_rfl (List.sum_le_sum fun e _ => ?_)
      exact Finset.single_le_sum (f := fun j => hit k (x j) e) (fun _ _ => zero_le) (by simp [hosts, hh])
theorem falls (hh : k.host h = h) {l : List Bytes} (c : l.length < k.m) :
    avg (unif Coins) (fun m => pot k x (l ++ [made k (x h) m])) ≤ pot k x l := by
  obtain ⟨a, e⟩ : ∃ a, k.m - l.length = a + 1 := ⟨k.m - (l.length + 1), by omega⟩
  have e' : k.m - (l.length + 1) = a := by omega
  simp only [pot, phi, e, e', List.length_append, List.length_singleton, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]
  rw [avg_add, avg_add, Shared.Gauss.Tool.Hyb.avg_const, avg_mul_left', avg_add, Shared.Gauss.Tool.Hyb.avg_const]
  refine (add_le_add (meet hh l) (add_le_add (mul_le_mul' le_rfl (add_le_add le_rfl (mass_mean hh))) le_rfl)).trans ?_
  unfold phi; push_cast
  generalize (l.map (mass k x)).sum = p; generalize cap k x = C; generalize indB _ = i; generalize (a : ℝ≥0∞) = b
  exact le_of_le_of_eq (le_self_add (b := C)) (by ring)
theorem start : avg (unif (Party G → Dig)) (fun x => pot k x []) =
    ((k.m : ℝ≥0∞) * (#(hosts k) : ℕ)) ^ 2 * avg (unif Dig) (col k) := by
  simp only [pot, phi, cap, List.map_nil, List.sum_nil, mul_zero, zero_add, List.length_nil, Nat.sub_zero, List.nodup_nil,
    not_true, decide_false, indB, Bool.false_eq_true, if_false]
  rw [avg_mul_left', avg_mul_left', avg_fsum]
  simp only [avg_at', Finset.sum_const, nsmul_eq_mul]
  ring
end MoulinMajority.Linking.Spread
