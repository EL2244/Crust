import MoulinMajority.Proof.Combined.WatchShort
import MoulinMajority.Witness.Bytes.Spec
open Common Moulin.Engine
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinMajority.OnBytes

def sign (o : Out) (i : ℕ) : ℤ := if (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1
theorem sample_fold (o : Out) (k : Fin 256) :
    sampleInBall o k = ((List.ofFn (tailOf o)).foldl (place (sign o)) (fun _ => 0, 207)).1 k := by
  have d : (List.ofFn o).drop 8 = List.ofFn (tailOf o) := drop_ofFn (by norm_num) o
  unfold sampleInBall; rw [d]; generalize List.ofFn (tailOf o) = l; rfl
theorem fold_high (f : ℕ → ℤ) (l : List (Fin 256)) (hl : ∀ j ∈ l, j.val = 255) :
    l.foldl (place f) (fun _ => 0, 207) = (fun _ => 0, 207) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons]
    have hj : j.val = 255 := hl j (by simp)
    have : place f (fun _ => 0, 207) j = (fun _ => 0, 207) := by
      unfold place; dsimp only; rw [if_neg (by omega)]
    rw [this]; exact ih fun j h => hl j (List.mem_cons_of_mem _ h)
theorem short_high : Short (fun _ => 255) := by
  have z := fold_high (sign fun _ => 255) (List.ofFn (tailOf fun _ => 255)) fun j h => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h; rfl
  unfold Short
  simp only [sample_fold, z]
  simp
theorem short_zero : ¬ Short (fun _ => 0) := fun h => by
  have := short_many h
  simp [tailOf] at this
theorem short_both : ShortBoth := ⟨⟨_, short_high⟩, ⟨_, short_zero⟩⟩

theorem log2_one : (1 : ℕ).log2 = 0 := by rw [Nat.log2_eq_iff (by norm_num)]; norm_num
theorem read_high (i : ℕ) (hi : i < 2 ^ 25) : Stream.read (fun _ => 255) i 1 = [255] := by
  unfold Stream.read
  simp only [List.range_one, List.map_cons, List.map_nil, nth, Nat.add_zero]
  rw [dif_pos hi]
theorem kept_high : Stream.kept (fun _ => 255) 1 0 = [] := by
  unfold Stream.kept
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [log2_one]
  simp only [show (0 + 1 + 7) / 8 = 1 from rfl, Nat.zero_add, one_mul]
  rw [read_high i (by omega)]
  simp [integer]
theorem spent_high : Spent (fun _ => 255) := by
  refine Or.inr ⟨1, by simp, 0, by norm_num, ?_⟩
  dsimp only
  rw [kept_high]
  simp
theorem range_lt (K : ℕ) : ∀ n, ((List.range n).filter fun i => decide (i < K)).length = min n K
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, range_lt K n]
    by_cases h : n < K <;> simp [h] <;> omega
theorem read_zero (a n : ℕ) : Stream.read (fun _ => 0) a n = List.replicate n 0 := by
  unfold Stream.read; apply List.ext_getElem (by simp); intro j _ _
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, nth]
  split <;> rfl
theorem integer_zero (n : ℕ) : integer (List.replicate n (0 : Fin 256)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [integer, List.replicate_succ, List.foldr_cons] at ih ⊢
    rw [ih]; rfl
theorem kept_zero (m start : ℕ) (hm : 0 < m) :
    Stream.kept (fun _ => 0) m start = (List.range (2 ^ 22 + 1024)).map fun i => (0, i) := by
  unfold Stream.kept
  simp only [read_zero, integer_zero, Nat.zero_mod]
  rw [List.filter_eq_self]
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  simpa using hm
theorem count_zero (m start K : ℕ) (hm : 0 < m) :
    ((Stream.kept (fun _ => 0) m start).filter fun x => decide (x.2 < K)).length = min (2 ^ 22 + 1024) K := by
  rw [kept_zero m start hm, List.filter_map, List.length_map, ← range_lt K]
  rfl
theorem modulus_pos (h : Bool) : 0 < modulus h := by
  unfold modulus; split <;> norm_num [q, Moulin.P]
theorem spent_zero : ¬ Spent (fun _ => 0) := by
  intro h
  simp only [Spent] at h
  rcases h with ⟨c, hc, b, hlt⟩ | ⟨m, hm, start, -, hlt⟩
  · rw [count_zero _ _ _ (modulus_pos b)] at hlt; omega
  · rw [count_zero _ _ _ (by simp at hm; omega)] at hlt; omega
theorem spent_both : SpentBoth := ⟨⟨_, spent_high⟩, ⟨_, spent_zero⟩⟩

theorem reads : Reads := fun _ _ _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
end MoulinMajority.OnBytes.Witness
