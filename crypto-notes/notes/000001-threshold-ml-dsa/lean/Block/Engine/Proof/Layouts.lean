import Block.Engine.Statement.Layouts
import MoulinUnaided.Proof.Placing.A5
/-! # Vectors that bound the norms of the three lists of pairs -/
noncomputable section
namespace MoulinBlock.Engine
open Finset MoulinUnaided.Proof.Placing
variable {G : Setup}

theorem mat_nonneg (L : Layout G) (i j) : 0 ≤ L.mat i j := by unfold Layout.mat; positivity
theorem normFromVector : NormFromVector := fun _ L v hv h =>
  schur L.mat (mat_nonneg L) (fun _ _ => add_comm _ _) v hv (by norm_num) h

def blockWeight (k : ℕ) : ℕ :=
  if k < 108 then (if k % 6 < 3 then 25 else 31) else if k < 120 then (if k % 6 < 3 then 30 else if k % 6 = 3 then 35 else 42)
  else if k < 123 then 130 else if k = 123 then 106 else if k < 126 then 216 else if k < 150 then 10
  else if k < 159 then 47 else if k = 159 then 44 else if k < 162 then 74 else 10
def keyWeight (k : ℕ) : ℕ := if k < 2 then 1 else 2
def fresh : List ℕ → ℕ → Bool | [], _ => true | c :: l, m => !m.testBit c && fresh l (m ||| 2 ^ c)
theorem nodup_of_fresh : ∀ {l m}, fresh l m = true → l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => by simp
  | c :: l, m, h => by
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := nodup_of_fresh h.2
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h2
    exact ⟨List.nodup_cons.2 ⟨fun hc => by simpa using (h2 c hc).2, h1⟩,
      List.forall_mem_cons.2 ⟨h.1, fun b hb => (h2 b hb).1⟩⟩
def Row (l : List (ℕ × ℕ)) (w : ℕ → ℕ) (i : ℕ) : Prop := 0 < w i ∧
  5 * (l.map fun p => (if p.1 = i then w p.2 else 0) + if p.2 = i then w p.1 else 0).sum ≤ 21 * w i
instance {l w i} : Decidable (Row l w i) := by unfold Row; infer_instance
abbrev RowsAt (c : ℕ) : Prop := ∀ j < 82, Row blockPairs blockWeight (82 * c + j)
theorem rows0 : RowsAt 0 := by decide +kernel
theorem rows1 : RowsAt 1 := by decide +kernel
theorem rows2 : RowsAt 2 := by decide +kernel
theorem rows3 : RowsAt 3 := by decide +kernel
theorem rows4 : RowsAt 4 := by decide +kernel
theorem rows5 : RowsAt 5 := by decide +kernel
theorem rows6 : RowsAt 6 := by decide +kernel
theorem rows7 : RowsAt 7 := by decide +kernel
theorem block_rows (i : ℕ) (hi : i < 656) : Row blockPairs blockWeight i := by
  have h (c : ℕ) (hc : c < 8) : RowsAt c := by
    interval_cases c
    exacts [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7]
  simpa only [Nat.div_add_mod] using h (i / 82) (by omega) _ (Nat.mod_lt i (by norm_num))
def Certified (x : ℕ × List (ℕ × ℕ)) (w : ℕ → ℕ) : Prop := x.1 ≤ 656 ∧ x.2.length ≤ 728 ∧ x.2.Nodup ∧
  (∀ p ∈ x.2, p.1 ≤ p.2 ∧ p.2 < x.1) ∧ ∀ i < 656, Row x.2 w i
instance {x w} : Decidable (Certified x w) := by unfold Certified; infer_instance
theorem certified (t : Task G) : ∃ w, Certified t.listed w := by
  obtain ⟨_ | _ | _⟩ := t
  · exact ⟨keyWeight, (by decide +kernel : Certified (6, MoulinUnaided.Layout.Kind.keygen.pairs) keyWeight)⟩
  · refine ⟨blockWeight, (⟨by norm_num, by decide +kernel, ?_, by decide +kernel, block_rows⟩ : Certified (652, blockPairs) _)⟩
    exact (nodup_of_fresh (by decide +kernel : fresh (blockPairs.map fun p => 656 * p.1 + p.2) 0 = true)).1.of_map _
  · exact ⟨keyWeight, (by decide +kernel : Certified (5, MoulinUnaided.Layout.Kind.reshare.pairs) keyWeight)⟩
theorem lists_fit {t : Task G} {L : Layout G} (h : L.Lists t) :
    (L.pairs.length ≤ 728 ∧ L.pairs.Nodup ∧ ∀ p ∈ L.pairs, p.1 ≤ p.2 ∧ p.2.val < L.cts) ∧ L.Narrow := by
  obtain ⟨w, -, h1, h2, h3, h4⟩ := certified t
  rw [← h] at h1 h2 h3 h4
  refine ⟨⟨by simpa using h1, h2.of_map _, fun p hp => h3 _ (List.mem_map_of_mem hp)⟩,
    normFromVector G L (fun k => w k) (fun k => by exact_mod_cast (h4 k k.2).1) fun i => ?_⟩
  have := (h4 i i.2).2
  have e : ((((L.pairs.map fun p => (p.1.val, p.2.val)).map fun p : ℕ × ℕ => (if p.1 = i.val then w p.2 else 0) +
      if p.2 = i.val then w p.1 else 0).sum : ℕ) : ℝ) = ∑ j, L.mat i j * w j := by
    unfold Layout.mat
    rw [sum_count L.pairs (fun k => (w k : ℝ)) i, Nat.cast_list_sum, List.map_map, List.map_map]
    congr 2; funext p; simp [Fin.ext_iff]
  have : (5 * ∑ j, L.mat i j * w j : ℝ) ≤ 21 * w i := by rw [← e]; exact_mod_cast this
  linarith
def idle (t : Task G) : Layout G where
  block := t.isBlock
  cts := t.listed.1
  pairs := t.listed.2.map fun p => (.ofNat 656 p.1, .ofNat 656 p.2)
  base p := (0, (finSumFinEquiv p).castLE (by norm_num))
  shown _ _ := False
  run _ _ _ := .done none
theorem idle_lists (t : Task G) : (idle t).Lists t := by
  obtain ⟨w, h0, -, -, h3, -⟩ := certified t
  refine Prod.ext rfl ?_
  show (List.map _ (List.map _ _)) = _
  rw [List.map_map]
  refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
  have := h3 p hp
  exact Prod.ext (Nat.mod_eq_of_lt (by omega)) (Nat.mod_eq_of_lt (by omega))
theorem idle_fits (t : Task G) : (idle t).Fits t := by
  refine ⟨(lists_fit (idle_lists t)).1, fun a => ((lists_fit (idle_lists t)).2 a).trans ?_, fun h => ?_, ⟨fun p q h => ?_, fun p => ?_⟩, fun _ _ h => h.elim,
    fun _ _ _ => trivial, fun _ _ _ h => nomatch h⟩
  · refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    cases (idle t).block <;> norm_num [normCap]
  · obtain ⟨_ | _ | _⟩ := t
    exacts [(by norm_num : 6 ≤ 176), absurd h (by simp [idle, Task.isBlock]), (by norm_num : 5 ≤ 176)]
  · exact finSumFinEquiv.injective (Fin.castLE_injective (by norm_num) (congrArg Prod.snd h))
  · obtain ⟨_ | _ | _⟩ := t <;> exact Nat.succ_pos _
theorem listsFit : ListsFit := ⟨by decide +kernel, fun _ _ _ h => lists_fit h,
  fun _ nb => ⟨⟨nb, idle⟩, rfl, fun t _ => idle_fits t, fun t => ⟨idle_lists t, rfl⟩⟩⟩

theorem oneTripleFails : OneTripleFails := fun G L h hn => by
  let c : Fin 656 := 150
  let e (s : Fin 21) : Fin 656 := ⟨6 * s + 3, by omega⟩
  have he : Function.Injective e := fun a b x => Fin.ext (by have := congrArg Fin.val x; simp only [e] at this; omega)
  have h1 (s : Fin 21) : 1 ≤ L.mat (e s) c := by
    have m := (h s s.2 0 (by norm_num)).2
    have a : Fin.ofNat 656 (6 * s + 3 + 0) = e s := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have b : 0 < L.pairs.countP fun p => p = (e s, c) := List.countP_pos_iff.2 ⟨_, m, by rw [a]; exact decide_eq_true rfl⟩
    have b' : (1 : ℝ) ≤ (L.pairs.countP fun p => p = (e s, c) : ℕ) := by exact_mod_cast b
    unfold Layout.mat
    exact le_add_of_le_of_nonneg b' (Nat.cast_nonneg _)
  have h2 := hn (Pi.single c 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, ite_pow, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  have h3 : ∑ s : Fin 21, L.mat (e s) c ^ 2 ≤ ∑ k, L.mat k c ^ 2 := by
    rw [← sum_image (f := fun k => L.mat k c ^ 2) he.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h4 : (21 : ℝ) ≤ ∑ s : Fin 21, L.mat (e s) c ^ 2 := by
    simpa using card_nsmul_le_sum univ (fun s => L.mat (e s) c ^ 2) 1 fun s _ => one_le_pow₀ (h1 s)
  linarith
end MoulinBlock.Engine
