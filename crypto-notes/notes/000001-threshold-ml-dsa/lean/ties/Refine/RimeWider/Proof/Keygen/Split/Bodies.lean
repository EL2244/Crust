import Refine.RimeWider.Proof.Keygen.Split.Entry
/-! # The bodies of a reply and their signatures -/
noncomputable section
namespace Refine.RimeWider.Lengths
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (slice_index vec_index slice_range)

theorem bytes_part (l : List U8) (a n : ℕ) : bytes ((l.drop a).take n) = part (bytes l) a n := by
  rw [bytes_take, bytes_drop]; rfl
theorem part_length {b : Bytes} {a n : ℕ} (h : a + n ≤ b.length) : (part b a n).length = n := by
  simp only [part, List.length_take, List.length_drop]; omega
/-- The body of party j in a reply b of round r. -/
def cutAt (φ : Fns) (ρ : Row) (r : ℕ) (b : Bytes) (j : ℕ) : Bytes := part b (ρ.entryAt φ r j) (ρ.bodyLen φ r j)
theorem body_last (φ : Fns) (u : Run) (b : Bytes) :
    Run.body φ { u with replies := u.replies ++ [b] } u.round = cutAt φ u.d.ρ u.round b := by
  funext j; simp [Run.body, Run.round, cutAt]

variable {φ : Fns} {x : keygen.KeyGen} {d : Description} (h : IsSetup φ x.s d)
include h
theorem bodies_spec (b : Slice U8) (r : U8) : keygen.KeyGen.bodies x b r ⦃ o =>
    if b.val.length = d.ρ.entryAt φ r.val (d.ρ.N + 1) then
      ∃ v, o = some v ∧ owned v.val = d.ρ.parties.map (cutAt φ d.ρ r.val (bytes b.val)) else o = none ⦄ := by
  have big := usize_big
  have hN := (tame h.row.listed).sizes.2.2.1
  have hn : x.s.row.n.val = d.ρ.N := h.row.sizes.2.2.1
  have top := entryAt_lt (φ := φ) h.row.listed r.val
  unfold keygen.KeyGen.bodies
  step as ⟨stop, hs⟩
  rw [hn] at hs
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec (alloc.vec.Vec U8) × Usize × Bool => if y.2.2 = true then
    y.2.1.val = d.ρ.entryAt φ r.val (d.ρ.N + 1) ∧ owned y.1.val = d.ρ.parties.map (cutAt φ d.ρ r.val (bytes b.val))
    else b.val.length < d.ρ.entryAt φ r.val (d.ρ.N + 1)) ?_ ?_
  · unfold keygen.KeyGen.bodies_loop
    refine span_loop steps16 _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8) × Usize × Bool) => if y.2.2 = true then
      y.2.1.val = d.ρ.entryAt φ r.val k ∧ owned y.1.val = (List.range' 1 (k - 1)).map (cutAt φ d.ρ r.val (bytes b.val))
      else b.val.length < d.ρ.entryAt φ r.val k) _ _ _ _ (by simp [Row.entryAt, owned]) ?_ ?_
    · rintro j it it' ⟨out, a, fits⟩ j1 j2 e hy
      have j1 : 1 ≤ j.val := j1
      have k1 := entryAt_succ (φ := φ) (ρ := d.ρ) r.val j1
      have k2 := entryAt_mono (φ := φ) (ρ := d.ρ) r.val (show j.val + 1 ≤ d.ρ.N + 1 by omega)
      simp only [keygen.KeyGen.bodies_loop.body, e, bind_tc_ok]
      cases fits
      · simp only [Bool.false_eq_true, if_false] at hy ⊢
        exact (spec_ok _).2 (.inl ⟨_, rfl, by simp only [Bool.false_eq_true, if_false]; omega⟩)
      simp only [if_true] at hy ⊢
      obtain ⟨ha, ho⟩ := hy
      refine spec_bind (body_len_spec h r j (mem_parties.2 ⟨j1, by omega⟩)) fun len hl => ?_
      rw [SIGNATURE_val]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      split_ifs with c
      · have c : i2.val ≤ b.val.length := by scalar_tac
        step as ⟨i3, e3⟩
        refine spec_bind (slice_range b a i3 (by omega) (by omega)) fun s es => ?_
        step as ⟨w, ew⟩
        have lo : out.val.length = j.val - 1 := by simpa [owned] using congrArg List.length ho
        step as ⟨out', eo⟩
        step as ⟨i4, e4⟩
        step as ⟨a', ea⟩
        refine .inl ⟨_, rfl, ?_⟩
        simp only [if_true]
        refine ⟨by omega, ?_⟩
        obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel] at ho
        rw [hk, Nat.add_sub_cancel, List.range'_concat, List.map_append, ← ho, eo]
        simp only [owned, List.map_append, List.map_singleton, one_mul]
        rw [ew, es, bytes_part, ha, show i3.val - d.ρ.entryAt φ r.val j.val = len.val by omega, hl, hk, Nat.add_comm 1 k]
        rfl
      · have c : b.val.length < i2.val := by scalar_tac
        exact (spec_ok _).2 (.inl ⟨_, rfl, by simp only [Bool.false_eq_true, if_false]; omega⟩)
    · rintro it it' ⟨out, a, fits⟩ e hy
      simp only [keygen.KeyGen.bodies_loop.body, e, bind_tc_ok]
      rw [max_eq_right (show (1#u16).val ≤ stop.val by rw [hs]; simp), hs] at hy
      exact (spec_ok _).2 ⟨_, rfl, hy⟩
  · rintro ⟨out, a, fits⟩ hy
    show (if fits = true then (if a = b.len then ok (some out) else ok none) else ok none) ⦃ _ ⦄
    cases fits
    · simp only [Bool.false_eq_true, if_false] at hy ⊢
      exact (spec_ok _).2 (by rw [if_neg (by omega)])
    simp only [if_true] at hy ⊢
    by_cases c : a = b.len
    · rw [if_pos c]; exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; exact ⟨_, rfl, hy.2⟩)
    · rw [if_neg c]; exact (spec_ok _).2 (by rw [if_neg fun e => c (by scalar_tac)])
theorem unsigned_spec [rime_wider.Ext] (hX : Computes φ) (b : Slice U8) (r : U8) (v : Values) {under : Bytes}
    (hu : keygen.KeyGen.over x r ⦃ a => bytes a.val = under ⦄) (hb : b.val.length = d.ρ.entryAt φ r.val (d.ρ.N + 1))
    (hv : owned v.val = d.ρ.parties.map (cutAt φ d.ρ r.val (bytes b.val))) : keygen.KeyGen.unsigned x b r v ⦃ j =>
      j.val = (d.ρ.parties.find? fun j => ¬ d.Verifies φ under r.val j (cutAt φ d.ρ r.val (bytes b.val) j)
        (part (bytes b.val) (d.ρ.entryAt φ r.val j + d.ρ.bodyLen φ r.val j) 4627)).getD 0 ⦄ := by
  have big := usize_big
  have hN := (tame h.row.listed).sizes.2.2.1
  have hn : x.s.row.n.val = d.ρ.N := h.row.sizes.2.2.1
  have top := entryAt_lt (φ := φ) h.row.listed r.val
  have lv : v.val.length = d.ρ.N := by simpa [owned, Row.parties] using congrArg List.length hv
  set P := fun j => d.Verifies φ under r.val j (cutAt φ d.ρ r.val (bytes b.val) j)
    (part (bytes b.val) (d.ρ.entryAt φ r.val j + d.ρ.bodyLen φ r.val j) 4627) with hP
  unfold keygen.KeyGen.unsigned
  refine spec_bind hu fun a ea => ?_
  step as ⟨stop, hs⟩
  rw [hn] at hs
  unfold keygen.KeyGen.unsigned_loop
  refine span_loop steps16 _ (fun k (y : U16 × Usize) => y.1.val = ((List.range' 1 (k - 1)).find? (¬ P ·)).getD 0 ∧
    (y.1.val = 0 → y.2.val = d.ρ.entryAt φ r.val k)) _ _ _ _ (by simp [Row.entryAt]) ?_ ?_
  · rintro j it it' ⟨f, at'⟩ j1 j2 e ⟨hf, ha⟩
    have j1 : 1 ≤ j.val := j1
    dsimp only at hf ha
    have hj : j.val ∈ d.ρ.parties := mem_parties.2 ⟨j1, by omega⟩
    have k1 := entryAt_succ (φ := φ) (ρ := d.ρ) r.val j1
    have k2 := entryAt_mono (φ := φ) (ρ := d.ρ) r.val (show j.val + 1 ≤ d.ρ.N + 1 by omega)
    have next := first_succ P (j.val - 1)
    rw [← hf, show j.val - 1 + 1 = j.val by omega] at next
    dsimp only at next
    simp only [keygen.KeyGen.unsigned_loop.body, e, bind_tc_ok, lift]
    split_ifs with c
    · have f0 : f.val = 0 := by rw [c]; rfl
      have ha := ha f0
      step as ⟨i1, e1⟩
      have e1 : i1.val = j.val - 1 := by simpa using e1
      refine spec_bind (slice_index v i1 (by omega)) fun body eb => ?_
      have eb' : bytes body.val = cutAt φ d.ρ r.val (bytes b.val) j.val := by
        have k := congrArg (·[j.val - 1]?) hv
        simp only [owned, Row.parties, List.getElem?_map, List.getElem?_eq_getElem (show j.val - 1 < v.val.length by omega),
          List.getElem?_range' (show j.val - 1 < d.ρ.N by omega), Option.map_some, Option.some.injEq] at k
        rw [eb, e1, getElem!_pos v.val _ (by omega), k]; congr 1; omega
      have lb : body.val.length = d.ρ.bodyLen φ r.val j.val := by
        rw [← bytes_length, eb', cutAt, part_length (by rw [bytes_length]; omega)]
      step as ⟨a1, e2⟩
      rw [vec_len_val, lb] at e2
      refine spec_bind (hX.entry _ _ _ _ _) fun msg em => ?_
      refine spec_bind (identity_spec h.toIsKeys j hj) fun vk ek => ?_
      rw [SIGNATURE_val]
      step as ⟨i2, e3⟩
      refine spec_bind (slice_range b a1 i2 (by omega) (by omega)) fun sig es => ?_
      refine spec_bind (hX.verify _ _ _ _) fun good eg => ?_
      have eg : good = true ↔ P j.val := by
        rw [eg, ek, to_slice_val, to_slice_val, CONTEXT_val, em, h.did, ea, deref_val, eb', es, bytes_part, e2, ha,
          show i2.val - (d.ρ.entryAt φ r.val j.val + d.ρ.bodyLen φ r.val j.val) = 4627 by omega]
        rfl
      cases good
      · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
        step as ⟨a2, e4⟩
        refine .inl ⟨_, rfl, ?_, fun k => ?_⟩
        · show j.val = _
          rw [Nat.add_sub_cancel, next, if_pos ⟨f0, fun p => by simpa using eg.2 p⟩]
        · exact absurd (show j.val = 0 from k) (by omega)
      · simp only [if_true, bind_tc_ok]
        step as ⟨a2, e4⟩
        refine .inl ⟨_, rfl, ?_, fun _ => by show a2.val = _; omega⟩
        show f.val = _
        rw [Nat.add_sub_cancel, next, if_neg fun p => p.2 (eg.1 rfl)]
    · have f0 : f.val ≠ 0 := fun k => c (UScalar.eq_of_val_eq k)
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_, fun k => absurd k f0⟩)
      show f.val = _
      rw [Nat.add_sub_cancel, next, if_neg fun p => f0 p.1]
  · rintro it it' ⟨f, at'⟩ e ⟨hf, -⟩
    simp only [keygen.KeyGen.unsigned_loop.body, e, bind_tc_ok]
    rw [max_eq_right (show (1#u16).val ≤ stop.val by rw [hs]; simp), hs] at hf
    exact (spec_ok _).2 ⟨_, rfl, hf⟩
end Refine.RimeWider.Lengths
