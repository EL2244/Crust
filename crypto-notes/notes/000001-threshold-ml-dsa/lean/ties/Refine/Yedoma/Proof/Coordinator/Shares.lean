import Refine.Yedoma.Proof.Coordinator.Needs
/-! # Bounds on the shares of the classes -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Rust yedoma Classical Planning

theorem least_lt {load : List ℕ} (h : 0 < load.length) (turn : ℕ) : least load turn < load.length := by
  unfold least
  generalize List.range load.length = l
  have : turn % load.length < load.length := Nat.mod_lt _ h
  generalize turn % load.length = a at this
  induction l generalizing a with
  | nil => exact this
  | cons i l ih => simp only [List.foldl_cons]; apply ih; split; exacts [Nat.mod_lt _ h, this]
theorem sum_modify (l : List ℕ) (c : ℕ) (h : c < l.length) : (l.modify c (· + 1)).sum = l.sum + 1 := by
  induction l generalizing c with
  | nil => simp at h
  | cons a l ih =>
    cases c with
    | zero => simp; omega
    | succ c => simp only [List.modify_succ_cons, List.sum_cons]; rw [ih c (by simpa using h)]; omega
theorem le_modify (l : List ℕ) (c i : ℕ) : l[i]! ≤ (l.modify c (· + 1))[i]! ∧ (l.modify c (· + 1))[i]! ≤ l[i]! + 1 := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_modify]
  cases l[i]? <;> simp
  split <;> omega
theorem get_le_sum (l : List ℕ) (i : ℕ) : l[i]! ≤ l.sum := by
  by_cases h : i < l.length
  · rw [getElem!_pos l i h]; exact List.single_le_sum (by simp) _ (List.getElem_mem h)
  · rw [getElem!_neg l i h]; exact Nat.zero_le _
theorem fill_facts_code (k : ℕ) {left new : List ℕ} (turn : ℕ) (h : 0 < left.length) (e : new.length = left.length) :
    (fill k left new turn).1.length = new.length ∧ (fill k left new turn).1.sum = new.sum + k ∧
    (fill k left new turn).2 ≤ max turn left.length ∧ ∀ i : ℕ, new[i]! ≤ (fill k left new turn).1[i]! := by
  induction k generalizing left new turn with
  | zero => simp [fill]
  | succ k ih =>
    have hc := least_lt h turn
    obtain ⟨a, b, c, d⟩ := ih (left := left.modify (least left turn) (· + 1)) (new := new.modify (least left turn) (· + 1))
      (least left turn + 1) (by simpa using h) (by simpa using e)
    simp only [fill]
    refine ⟨by simpa using a, by rw [b, sum_modify _ _ (by omega)]; omega, ?_, fun i => (le_modify ..).1.trans (d i)⟩
    simp only [List.length_modify] at c; omega
/-- The first n turns of served. -/
def servedTo (size : ℕ) (kept fresh : List (List ℕ)) (ahead : Bool) (most n : ℕ) : List ℕ := (List.range n).foldl (init := []) fun load c =>
  load ++ [min (min (if ahead then min kept[c]!.length fresh[c]!.length else kept[c]!.length) most) (size - load.sum)]
theorem servedTo_succ (size kept fresh ahead most n) : servedTo size kept fresh ahead most (n + 1) = servedTo size kept fresh ahead most n ++
    [min (min (if ahead then min kept[n]!.length fresh[n]!.length else kept[n]!.length) most)
      (size - (servedTo size kept fresh ahead most n).sum)] := by
  simp only [servedTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem servedTo_facts (size kept fresh ahead most n) : (servedTo size kept fresh ahead most n).length = n ∧
    (servedTo size kept fresh ahead most n).sum ≤ size ∧ ∀ i : ℕ, (servedTo size kept fresh ahead most n)[i]! ≤ most ∧
      (servedTo size kept fresh ahead most n)[i]! ≤ kept[i]!.length ∧
      (ahead → (servedTo size kept fresh ahead most n)[i]! ≤ fresh[i]!.length) := by
  induction n with
  | zero => simp [servedTo]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    rw [servedTo_succ]
    refine ⟨by simp [a], by simp; omega, fun i => ?_⟩
    rcases lt_trichotomy i n with h | rfl | h
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact c i
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), a]
      cases ahead <;> simp
    · rw [getElem!_neg _ i (by simp; omega)]; simp
theorem served_eq (size kept fresh ahead most) : served size kept fresh ahead most = servedTo size kept fresh ahead most kept.length := rfl

variable {p : Profile} {size : ℕ} {kept fresh : List (List ℕ)} {ahead : Bool} {turn : ℕ}
theorem valid_slots (hp : p.Valid) : 1 ≤ p.slots ∧ p.slots ≤ 13 := by
  have := hp.sizes; have := hp.packs; omega
theorem classes_facts (hp : p.Valid) : 0 < classes p ∧ classes p ≤ 31 := by
  have := hp.sizes; have := valid_slots hp; unfold classes; split <;> omega
theorem loads_facts_code (hp : p.Valid) (hk : kept.length = classes p) :
    (loads p size kept fresh ahead turn).1.length = classes p ∧ (loads p size kept fresh ahead turn).1.sum ≤ size ∧
    (loads p size kept fresh ahead turn).2 ≤ max turn (classes p) ∧ (ahead = false → (loads p size kept fresh ahead turn).1.sum = size) := by
  have hc := classes_facts hp
  obtain ⟨a, b, c⟩ := servedTo_facts size kept fresh ahead (if 0 < p.leaders then size else size / p.slots) kept.length
  rw [← served_eq] at a b c
  unfold loads
  cases ahead
  · obtain ⟨d, e, f, -⟩ := fill_facts_code (size - (served size kept fresh false (if 0 < p.leaders then size else size / p.slots)).sum)
      (left := served size kept fresh false (if 0 < p.leaders then size else size / p.slots)) turn (by omega) rfl
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by omega, by omega, by rw [a, hk] at f; exact f, fun _ => by omega⟩
  · simp only [if_true]
    split
    · next h => simp only [h, if_true] at a b; exact ⟨by omega, b, by omega, nofun⟩
    · next h =>
      refine ⟨by simp, ?_, by omega, nofun⟩
      have := (c (least (served size kept fresh true (if 0 < p.leaders then size else size / p.slots)) 0)).1
      simp only [List.sum_replicate, smul_eq_mul, classes, h, if_false] at this ⊢
      exact (Nat.mul_le_mul_left _ this).trans (Nat.mul_div_le _ _)
theorem lack_le (load : List ℕ) (free : List (List ℕ)) : (List.zipWith (· - ·.length) load free).sum ≤ load.sum := by
  induction load generalizing free with
  | nil => simp
  | cons a l ih => cases free with
    | nil => simp
    | cons f r => have := ih r; simp only [List.zipWith_cons_cons, List.sum_cons]; omega
theorem partsFor_facts_code {load : List ℕ} {free : List (List ℕ)} {k : ℕ} (h0 : 0 < load.length) (hf : free.length = load.length)
    (hs : load.sum ≤ 64) : (partsFor p size ahead load free k turn).1.length = load.length ∧ (partsFor p size ahead load free k turn).1.sum ≤ 64 ∧
    (partsFor p size ahead load free k turn).2 ≤ max turn load.length ∧
    ∀ c < load.length, load[c]! - free[c]!.length ≤ (partsFor p size ahead load free k turn).1[c]! := by
  have hl := lack_le load free
  unfold partsFor
  dsimp only
  generalize hg : (if ahead = true then _ else _ : ℕ) = goal
  obtain ⟨a, b, c, d⟩ := fill_facts_code (min (whole goal p.slots) (64 / p.slots * p.slots) - (List.zipWith (· - ·.length) load free).sum)
    (left := List.zipWith (fun l f => f.length - l) load free) (new := List.zipWith (· - ·.length) load free) turn
    (by simp; omega) (by simp)
  have := Nat.div_mul_le_self 64 p.slots
  refine ⟨by simpa [hf] using a, by omega, by simpa [hf] using c, fun i hi => le_trans (le_of_eq ?_) (d i)⟩
  rw [getElem!_pos _ i hi, getElem!_pos _ i (by omega), getElem!_pos _ i (by simp; omega), List.getElem_zipWith]
/-- What the shares of a batch of up to 64 attempts keep. -/
structure Bounds (p : Profile) (kept fresh : List (List ℕ)) (s : Shares) : Prop where
  lengths : s.load.length = classes p ∧ s.kept.length = classes p ∧ s.fresh.length = classes p
  sums : s.load.sum ≤ 64 ∧ s.kept.sum ≤ 64 ∧ s.fresh.sum ≤ 64
  turn : s.turn ≤ 32
  covers : ∀ c < classes p, s.load[c]! - kept[c]!.length ≤ s.kept[c]! ∧ s.load[c]! - fresh[c]!.length ≤ s.fresh[c]!
theorem shares_fair_code (hp : p.Valid) (hk : kept.length = classes p) (hf : fresh.length = classes p) (hs : size ≤ 64) (ht : turn ≤ 32) :
    Bounds p kept fresh (shares p size kept fresh ahead turn) := by
  have hc := classes_facts hp
  obtain ⟨a, b, c, -⟩ := loads_facts_code (size := size) (fresh := fresh) (ahead := ahead) (turn := turn) hp hk
  obtain ⟨d, e, f, g⟩ := partsFor_facts_code (p := p) (size := size) (ahead := ahead) (free := kept) (k := 1)
    (turn := (loads p size kept fresh ahead turn).2) (load := (loads p size kept fresh ahead turn).1) (by omega) (by omega) (by omega)
  obtain ⟨d', e', f', g'⟩ := partsFor_facts_code (p := p) (size := size) (ahead := ahead) (free := fresh) (k := 0)
    (turn := (partsFor p size ahead (loads p size kept fresh ahead turn).1 kept 1 (loads p size kept fresh ahead turn).2).2)
    (load := (loads p size kept fresh ahead turn).1) (by omega) (by omega) (by omega)
  exact ⟨⟨a, by simp only [shares]; omega, by simp only [shares]; omega⟩, ⟨by simp only [shares]; omega, e, e'⟩,
    by simp only [shares]; omega, fun i hi => ⟨g i (by omega), g' i (by omega)⟩⟩
theorem free_length_code (B : Books) (k) : (B.free p k).length = classes p := by simp [Books.free]
theorem free_mem (B : Books) (k) (c : ℕ) : (B.free p k)[c]!.length ≤ B.parts.length ∧ ∀ j ∈ (B.free p k)[c]!, j < B.parts.length := by
  by_cases h : c < classes p
  · rw [getElem!_pos _ c (by simpa [Books.free])]
    simp only [Books.free, List.getElem_map]
    exact ⟨(List.length_filter_le ..).trans (by simp), fun j hj => by simpa using (List.mem_filter.1 hj).1⟩
  · rw [getElem!_neg _ c (by simpa [Books.free] using h)]; exact ⟨Nat.zero_le _, nofun⟩

end Refine.Yedoma.Proof.Coordinator
