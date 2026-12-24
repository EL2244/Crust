import Refine.Serac.Statement.Tables
import Refine.Serac.Proof.Cells
import Refine.NunatakCores.Proof.Layout.Runs.Index
import Refine.NunatakCores.Proof.Layout.Runs.Dealer
import Refine.NunatakCores.Proof.Circuit.Runs
/-! # Columns of a table, and sums of products -/
noncomputable section
namespace Refine.Serac.Proof.Scripts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
variable {C B P : Type} {c c' : C}

theorem pair_eq {α β : Type} {x : Result (α × β)} {a b} (h : x ⦃ r d => r = a ∧ d = b ⦄) : x = ok (a, b) := by
  obtain ⟨⟨_, _⟩, e, rfl, rfl⟩ := spec_imp_exists h
  exact e
theorem zeros_spec (W : Words64) (x : Usize) : core.num.Usize.trailing_zeros x ⦃ r => r.val = (List.range 64).findIdx x.val.testBit ⦄ := by
  have h : (List.range 64).findIdx x.val.testBit ≤ 64 := List.findIdx_le_length.trans (by simp)
  have b : System.Platform.numBits = 64 := W
  simp only [core.num.Usize.trailing_zeros, spec_ok, b]
  exact u32_mk_val _ (by omega)
theorem log_cells {n : ℕ} (h : n ∈ [1, 16, 32]) : (List.range 64).findIdx n.testBit = Nat.log 2 n ∧ Nat.log 2 n ≤ 5 ∧ n ≤ 32 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide +kernel
theorem low_bit (x : U64) (k : Usize) (hk : k.val < 64) :
    (do let i ← x >>> k; lift (i &&& 1#u64) : Result U64) ⦃ r => r.val = x.val / 2 ^ k.val % 2 ⦄ := by
  step as ⟨a, ha⟩
  simp only [lift, spec_ok, UScalar.val_and, ha, Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _
theorem digits_lt {l : List ℕ} (h : ∀ x ∈ l, x < 2) : Nat.ofDigits 2 l < 2 ^ l.length := Nat.ofDigits_lt_base_pow_length (by norm_num) h

/-- The values of a side. -/
def sideOf (cells : List (U64 × U8)) (side : ℕ) : List ℕ := (cellsOf cells).map fun x => if side = 0 then x.1 else x.2
theorem column_spec (W : Words64) (cells : Slice (U64 × U8)) (side k : Usize) (hc : cells.val.length ∈ [1, 16, 32]) (hk : k.val < 64) :
    tables.column cells side k ⦃ r => r.val = column (sideOf cells.val side.val) k.val ⦄ := by
  obtain ⟨l1, l2, l3⟩ := log_cells hc
  have len : (sideOf cells.val side.val).length = cells.val.length := by simp [sideOf, cellsOf]
  unfold tables.column
  have : tables.column_loop ⟨0#usize, cells.len⟩ cells side k 0#u64 ⦃ r =>
      r.val = Nat.ofDigits 2 ((sideOf cells.val side.val).map fun x => x / 2 ^ k.val % 2) ⦄ := by
    unfold tables.column_loop
    refine index_loop _ (fun j (t : U64) => t.val = Nat.ofDigits 2 (((sideOf cells.val side.val).map fun x => x / 2 ^ k.val % 2).take j))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' t hj n h
      have hj : j.val < cells.val.length := by simpa using hj
      simp only [tables.column_loop.body, n, bind_tc_ok]
      refine spec_bind (show _ ⦃ (v : U64) => v.val = (sideOf cells.val side.val)[j.val] ⦄ by
        obtain ⟨⟨a, b⟩, e⟩ : ∃ y, cells.val[j.val] = y := ⟨_, rfl⟩
        have := slice_at (v := cells) (i := j) (x := (a, b)) (by simp [hj, e])
        split
        · have : side.val = 0 := by scalar_tac
          simp [*, sideOf, cellsOf]
        · have : side.val ≠ 0 := by scalar_tac
          simp [*, sideOf, cellsOf]) fun v hv => ?_
      rw [← bind_assoc]
      refine spec_bind (low_bit v k hk) fun b hb => ?_
      step as ⟨s, hs⟩
      simp only [lift, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, ?_⟩
      have lt := digits_lt (l := ((sideOf cells.val side.val).map fun x => x / 2 ^ k.val % 2).take j.val) fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hx); omega
      rw [List.length_take, List.length_map, len, min_eq_left hj.le] at lt
      have p : 2 ^ j.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have b2 : b.val < 2 := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [len] using hj), Option.toList_some, Nat.ofDigits_append,
        List.length_take_of_le (by simpa [len] using hj.le), ← h, List.getElem_map, ← hv, ← hb, UScalar.val_or, hs, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; nlinarith), Nat.or_comm, mul_comm,
        ← Nat.two_pow_add_eq_or_of_lt (h ▸ lt)]
      simp [add_comm]
    · intro it it' t n h
      simp only [tables.column_loop.body, n, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [h, List.take_of_length_le (by simp [len])]⟩
  step with this as ⟨t, ht⟩
  step with zeros_spec W as ⟨z, hz⟩
  step as ⟨n, hn⟩
  have hn : n.val = Nat.log 2 cells.val.length := by rw [hn]; simp [hz, l1]
  step with normal_spec W t n (by omega) as ⟨r, hr⟩
  rw [hr, hn, ht, column, len]

variable (S : tables.Sums C B P) (cp : ∀ x, (Draw.gates S).coremarkerCopyInst.cloneInst.clone x = .ok x)
include cp in
theorem terms_runs (all further : Slice B) (form : U64) (ha : all.val.length ≤ 64) (hf : further.val.length ≤ 64) {o}
    (e : Draw.terms S all.val form.val further.val c = ok (o, c')) : tables.terms S c all form further ⦃ r d => r = o ∧ d = c' ⦄ := by
  unfold tables.terms
  step with alloc.slice.Slice.to_vec_spec _ further (fun x _ => cp x) as ⟨v, hv⟩
  let pick (l : List (B × ℕ)) := (l.filter fun x => 0 < x.2 ∧ form.val.testBit x.2).map (·.1)
  have : tables.terms_loop ⟨1#usize, all.len⟩ all form v ⦃ r => r.val = further.val ++ pick all.val.zipIdx ⦄ := by
    unfold tables.terms_loop
    refine span_loop stepsSize _ (fun k (s : alloc.vec.Vec B) => s.val = further.val ++ pick (all.val.zipIdx.take k)) _ _ _ _ ?_ ?_ ?_
    · have : v.val = further.val := by rw [hv]; rfl
      rw [this]
      cases all.val <;> simp [pick]
    · intro i it it' s h1 h2 n h
      have h2 : i.val < all.val.length := by simpa using h2
      have h1 : 0 < i.val := h1
      simp only [tables.terms_loop.body, n, bind_tc_ok, unc]
      rw [← bind_assoc]
      refine spec_bind (low_bit form i (by omega)) fun b hb => ?_
      have e : all.val.zipIdx.take (i.val + 1) = all.val.zipIdx.take i.val ++ [(all.val[i.val], i.val)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h2)]; simp
      have l : s.val.length ≤ 128 := by
        have := List.length_filter_le (fun x : B × ℕ => decide (0 < x.2 ∧ form.val.testBit x.2)) (all.val.zipIdx.take i.val)
        simp only [h, pick, List.length_append, List.length_map, List.length_take, List.length_zipIdx] at this ⊢
        omega
      split
      · have t : form.val.testBit i.val := by rw [Nat.testBit_eq_decide_div_mod_eq, ← hb]; scalar_tac
        step as ⟨x, hx⟩
        step as ⟨s', hs'⟩
        exact .inl ⟨_, rfl, by rw [hs', h, e, hx]; simp [pick, t, h1]⟩
      · have t : ¬ form.val.testBit i.val := by rw [Nat.testBit_eq_decide_div_mod_eq, ← hb]; scalar_tac
        exact .ret (.inl ⟨_, rfl, by rw [h, e]; simp [pick, t]⟩)
    · intro it it' s n h
      simp only [tables.terms_loop.body, n, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [h, List.take_of_length_le (by simp)]⟩
  step with this as ⟨parts, hp⟩
  step as ⟨b, hb⟩
  simp only [Draw.terms] at e
  rw [← hp] at e
  split
  · rw [if_pos (hb ▸ ‹b = true›)] at e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    simp
  · rw [if_neg (hb ▸ ‹¬ b = true›), slice_eq' rfl] at e
    obtain ⟨a, g, rfl⟩ := map_ok e
    have : decide (form &&& 1#u64 = 1#u64) = form.val.testBit 0 := by
      rw [Nat.testBit_zero, ← Nat.and_one_is_mod]
      congr 1
      rw [UScalar.eq_equiv, UScalar.val_and]; rfl
    rw [← this] at g
    simp only [lift, bind_tc_ok]
    rw [g]
    simp

end Refine.Serac.Proof.Scripts
