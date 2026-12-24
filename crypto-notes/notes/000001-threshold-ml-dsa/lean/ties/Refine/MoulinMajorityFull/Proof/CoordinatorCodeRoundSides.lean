import Refine.MoulinMajorityFull.Proof.PackedGivenGaveDefs
open Refine.MoulinMajorityFull.Packed Moulin MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Shared.Games Moulin.Proof moulin_majority_full
open moulin_majority_full.packed.reveal (Kind)
open Refine.MoulinMajorityFull.Packed (contrib sidesL mixUnitsL unitPlace)

def chunks (k : ℕ) (val : ℕ → Fp) : ℕ → List Reveal → List (List Fp)
  | _, [] => []
  | a, s :: l => (List.range' (k * a) (k * s.covers.val.length)).map val :: chunks k val (a + s.covers.val.length) l
def kinds (l : List Reveal) : List Kind := l.flatMap fun s => List.replicate s.covers.val.length s.kind
variable {k : ℕ} {val : ℕ → Fp}
theorem chunks_flat : ∀ (l : List Reveal) a, (chunks k val a l).flatten = (List.range' (k * a) (k * (lensOf l).sum)).map val
  | [], a => by simp [chunks, lensOf]
  | s :: l, a => by
    rw [chunks, List.flatten_cons, chunks_flat l, ← List.map_append, Nat.mul_add, List.range'_append_1, lensOf, lensOf, List.map_cons, List.sum_cons, Nat.mul_add]
theorem chunks_length : ∀ (l : List Reveal) a, (chunks k val a l).length = l.length
  | [], _ => rfl
  | _ :: l, _ => by rw [chunks, List.length_cons, chunks_length l]; rfl
theorem chunks_get : ∀ (l : List Reveal) a i (h : i < l.length), (chunks k val a l)[i]? =
    some ((List.range' (k * (a + startOf l i)) (k * l[i].covers.val.length)).map val)
  | s :: l, a, 0, _ => by simp [chunks, startOf]
  | s :: l, a, i + 1, h => by
    rw [chunks, List.getElem?_cons_succ, chunks_get l _ i (by simpa using h)]
    simp [startOf, lensOf, Nat.add_assoc]
theorem range_mul (f : ℕ → ℕ → Fp) (hk : 0 < k) (a n : ℕ) : ((List.range n).flatMap fun v => (List.range k).map (f (a + v))) =
    (List.range' (k * a) (k * n)).map fun y => f (y / k) (y % k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, ← List.range'_append_1, List.map_append, List.flatMap_singleton]
    congr 1
    rw [List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun s m => ?_
    have := List.mem_range.1 m
    rw [Function.comp, ← Nat.mul_add, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.add_zero]
theorem heldAll_chunks (hk : 0 < k) (l : List Reveal) (R T : List Fp) : heldAll k l R T = chunks k (fun y => R.getD y 0 +
    T.getD (k * (l.flatMap fun s => s.covers.val.map (·.val)).getD (y / k) 0 + y % k) 0) 0 l := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < l.length
  swap; · rw [List.getElem?_eq_none (by simpa [heldAll] using h), List.getElem?_eq_none (by simpa [chunks_length] using h)]
  rw [chunks_get l 0 i h, heldAll, List.getElem?_map, List.getElem?_range h, Option.map_some, List.getElem?_eq_getElem h, Option.elim_some, Nat.zero_add,
    ← (range_mul (fun j s => R.getD (k * j + s) 0 + T.getD (k * (l.flatMap fun s => s.covers.val.map (·.val)).getD j 0 + s) 0) hk _ _).trans
      (List.map_congr_left fun y _ => by rw [Nat.div_add_mod])]
  refine congrArg some (List.flatMap_congr fun v m => List.map_congr_left fun s _ => ?_)
  have hv := List.mem_range.1 m
  have e : (l.flatMap fun s => s.covers.val.map (·.val)) = ((l.take i).flatMap fun s => s.covers.val.map (·.val)) ++
      (l[i].covers.val.map (·.val) ++ (l.drop (i + 1)).flatMap fun s => s.covers.val.map (·.val)) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons h]
    rw [List.flatMap_append, List.flatMap_cons]
  have n : ((l.take i).flatMap fun s => s.covers.val.map (·.val)).length = startOf l i := by
    simp [List.length_flatMap, startOf, lensOf, List.map_take]
  rw [e, List.getD_append_right _ _ _ _ (by omega), n, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by simpa using hv)]
theorem sidesL_cons (s : Reveal) (l) (x xs) : sidesL k (s :: l) (x :: xs) = ((contrib k s.kind x).1 ++ (sidesL k l xs).1,
    (contrib k s.kind x).2.1 ++ (sidesL k l xs).2.1, (contrib k s.kind x).2.2 ++ (sidesL k l xs).2.2) := by
  have (L : List (List Fp × List Fp × List Fp)) : ∀ a : List Fp × List Fp × List Fp, L.foldl (fun a b => (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)) a =
      let z := L.foldl (fun a b => (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)) ([], [], []); (a.1 ++ z.1, a.2.1 ++ z.2.1, a.2.2 ++ z.2.2) := by
    induction L with
    | nil => simp
    | cons b L ih => intro a; rw [List.foldl_cons, List.foldl_cons, ih, ih ([] ++ _, _)]; simp
  rw [sidesL, List.zip_cons_cons, List.map_cons, List.foldl_cons, this]; rfl
def mixAt (k : ℕ) (val : ℕ → Fp) (y : ℕ) : Fp := let c := ceilDiv 256 k; let p := c * (y % k) + y / k % c
  if p < 256 then mix (fun v => val (k * (c * (y / k / c) + v % c) + v / c)) p else val y
theorem mix_congr {x z : ℕ → Fp} (h : ∀ v < 256, x v = z v) {p} (hp : p < 256) : mix x p = mix z p := by
  rw [mix, mix, if_pos hp, if_pos hp]
  refine Finset.sum_congr rfl fun v m => ?_
  rw [h v (Finset.mem_range.1 m)]
theorem mix_chunk (hk : 0 < k) (ck : 256 ≤ ceilDiv 256 k * k) {a n : ℕ} (ha : ceilDiv 256 k ∣ a) (hn : ceilDiv 256 k ∣ n) :
    mixUnitsL k ((List.range' (k * a) (k * n)).map val) = (List.range' (k * a) (k * n)).map (mixAt k val) := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hn
  generalize hc : ceilDiv 256 k = c at *
  have c0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at ck)
  rw [mixUnitsL, hc, List.length_map, List.length_range', List.range'_eq_map_range, List.map_map, List.map_map]
  refine List.map_congr_left fun y m => ?_
  have hy := List.mem_range.1 m
  have d1 : (k * (c * a) + y) / k = c * a + y / k := Nat.mul_add_div hk _ _
  have d2 : y % (c * k) % k = y % k := Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)
  have d3 : y % (c * k) / k = y / k % c := by rw [Nat.mul_comm c, Nat.mod_mul_right_div_self]
  have get (x) (h : x < k * (c * n)) : ((List.range (k * (c * n))).map (val ∘ (k * (c * a) + ·))).getD x 0 = val (k * (c * a) + x) := by
    rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  simp only [Function.comp, mixAt, hc, d1, d2, d3, Nat.mul_add_mod, Nat.mul_add_div c0]
  split_ifs
  · refine mix_congr (fun v hv => ?_) ‹_›
    have u := unitPlace_eq hk (u := y / (c * k)) (s := v / c) (i := v % c) ((Nat.div_lt_iff_lt_mul c0).2 (by rw [Nat.mul_comm]; omega)) (by rw [hc]; exact Nat.mod_lt _ c0)
    rw [hc, Nat.div_add_mod] at u
    have l1 : y / (c * k) < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
    have l2 : v / c < k := (Nat.div_lt_iff_lt_mul c0).2 (by rw [Nat.mul_comm]; omega)
    have l3 := Nat.mod_lt v c0
    rw [u]
    refine (get _ ?_).trans (congrArg val ?_)
    · have : c * (y / (c * k)) + v % c + 1 ≤ c * n := by nlinarith
      nlinarith
    · rw [Nat.div_div_eq_div_mul, Nat.mul_comm k c]; ring
  · exact get y hy
theorem sides_chunks (hk : 0 < k) (ck : 256 ≤ ceilDiv 256 k * k) {κ : ℕ → Kind} (no : ∀ j, κ j ≠ .Square) (down : ∀ i j, i ≤ j → κ j = .Mixed → κ i = .Mixed) :
    ∀ (l : List Reveal) a, kinds l = (List.range' a (lensOf l).sum).map κ → (∀ s ∈ l, 0 < s.covers.val.length ∧ (s.kind = .Mixed → ceilDiv 256 k ∣ s.covers.val.length)) →
    (κ a = .Mixed → ceilDiv 256 k ∣ a) → let R := List.range' (k * a) (k * (lensOf l).sum)
    sidesL k l (chunks k val a l) = ((R.filter fun y => κ (y / k) = .Mixed ∨ κ (y / k) = .Masked).map fun y => if κ (y / k) = .Mixed then mixAt k val y else val y,
      (R.filter fun y => κ (y / k) = .Nx).map val, (R.filter fun y => κ (y / k) = .Tie ∨ κ (y / k) = .Good).map val)
  | [], a, _, _, _ => by simp [sidesL, chunks, lensOf]
  | s :: l, a, e, each, al => by
    obtain ⟨pos, dv⟩ := each s (by simp)
    generalize hn : s.covers.val.length = n at pos dv
    have sp : (lensOf (s :: l)).sum = n + (lensOf l).sum := by simp [lensOf, hn]
    rw [sp, ← List.range'_append_1, List.map_append, kinds, List.flatMap_cons, hn] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    have ks (j) (h1 : a ≤ j) (h2 : j < a + n) : κ j = s.kind :=
      List.eq_of_mem_replicate (e1 ▸ List.mem_map_of_mem (List.mem_range'_1.2 ⟨h1, h2⟩))
    have ky (y) (m : y ∈ List.range' (k * a) (k * n)) : κ (y / k) = s.kind := by
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 m
      exact ks _ ((Nat.le_div_iff_mul_le hk).2 (by rwa [Nat.mul_comm])) ((Nat.div_lt_iff_lt_mul hk).2 (by nlinarith))
    have ih := sides_chunks hk ck no down l (a + n) e2 (fun x m => each x (by simp [m])) fun u => by
      have := down a _ (by omega) u
      exact Dvd.dvd.add (al this) (dv ((ks a le_rfl (by omega)).symm.trans this))
    dsimp only at ih ⊢
    rw [chunks, sidesL_cons, hn, ih, sp, Nat.mul_add k n, ← List.range'_append_1, Nat.mul_add]
    simp only [List.filter_append, List.map_append]
    have all {P : ℕ → Prop} [DecidablePred P] (h : ∀ y ∈ List.range' (k * a) (k * n), P y) :
      (List.range' (k * a) (k * n)).filter (fun y => decide (P y)) = List.range' (k * a) (k * n) := List.filter_eq_self.2 fun y m => decide_eq_true (h y m)
    have none' {P : ℕ → Prop} [DecidablePred P] (h : ∀ y ∈ List.range' (k * a) (k * n), ¬ P y) :
      (List.range' (k * a) (k * n)).filter (fun y => decide (P y)) = [] := List.filter_eq_nil_iff.2 fun y m => by simpa using h y m
    have ka := ks a le_rfl (by omega)
    cases hs : s.kind <;> rw [hs] at ky ka dv
    case Square => exact (no a ka).elim
    case Mixed =>
      rw [all fun y m => .inl (ky y m), none' fun y m => by simp [ky y m], none' fun y m => by simp [ky y m], contrib, mix_chunk hk ck (al ka) (dv rfl),
        List.map_congr_left (l := List.range' (k * a) (k * n)) (f := fun y => if κ (y / k) = .Mixed then mixAt k val y else val y) (g := mixAt k val) fun y m => if_pos (ky y m)]; rfl
    case Masked =>
      rw [all fun y m => .inr (ky y m), none' fun y m => by simp [ky y m], none' fun y m => by simp [ky y m], contrib,
        List.map_congr_left (l := List.range' (k * a) (k * n)) (f := fun y => if κ (y / k) = .Mixed then mixAt k val y else val y) (g := val) fun y m => if_neg (by simp [ky y m])]; rfl
    case Nx => rw [none' fun y m => by simp [ky y m], all ky, none' fun y m => by simp [ky y m]]; rfl
    all_goals rw [none' fun y m => by simp [ky y m], none' fun y m => by simp [ky y m], all fun y m => by simp [ky y m]]; rfl
end Refine.MoulinMajorityFull.Coordinator.Cf
