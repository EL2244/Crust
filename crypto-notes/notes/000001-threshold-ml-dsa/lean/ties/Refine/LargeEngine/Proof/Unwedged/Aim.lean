import Refine.LargeEngine.Proof.Trios.Small
import Refine.LargeEngine.Proof.Framed.Echelon
import Refine.LargeEngine.Proof.Points.Expand
/-! The unknowns on the coordinates of the slots, and the rows that fix them. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
open Frames (Row Spans turnOf unc)
open Points (Partly)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring}

theorem basis_length (ρ : Ring) (κ : Kind) : (basis ρ κ).length ≤ 8 := by
  have := coords_le ρ
  have : lanes ρ ≤ 8 := by cases ρ <;> simp [lanes]
  unfold basis
  split <;> simp <;> first | omega | (split <;> simp) | exact (List.length_filter_le ..).trans (by simpa)
/-- An unknown enters each slot at most once. -/
theorem unknowns_ok {t : Terms} {κ : Kind} (v : Valid t) (h : InUse t ρ κ) (y : List (Pt ρ)) : (unknowns t ρ κ y).length ≤ slotsOf t κ * 8 ∧
    ∀ u ∈ unknowns t ρ κ y, (u.map (·.1)).Nodup ∧ ∀ x ∈ u, x.1 < slotsOf t κ := by
  have := coords_le ρ
  have := slotsOf_pos v κ
  unfold unknowns
  dsimp only
  split
  case h_4 k =>
    have : k.val ≤ t.slots.val := by
      simp only [InUse, CodeOk, Admits] at h
      split at h <;> simp at h
      exact h.2.2
    refine ⟨by simp [slotsOf, Single]; omega, fun u hu => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
    simp [slotsOf, Single] at hs ⊢
    omega
  case h_6 =>
    refine ⟨?_, by simp; rintro _ x hx y - rfl; simp; omega⟩
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (basis_length ρ κ)
  all_goals simp [slotsOf, Single, Function.comp_def, List.nodup_range] at *
  all_goals omega
theorem sum_single {α : Type} {l : List (ℕ × α)} (h : (l.map (·.1)).Nodup) (f : α → ℤ) {x : ℕ × α} (hx : x ∈ l) :
    (l.map fun y => if y.1 = x.1 then f y.2 else 0).sum = f x.2 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [if_pos rfl, List.sum_eq_zero, add_zero]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact if_neg fun e => h.1 (List.mem_map.2 ⟨y, hy, e⟩)
    · rw [if_neg fun e => h.1 (List.mem_map.2 ⟨x, hx, e.symm⟩), zero_add, ih h.2 hx]
/-- The matrix of a list of unknowns. -/
def mapOf (ρ : Ring) (slots : ℕ) (l : List (Unknown ρ)) : Mat :=
  ⟨slots * coords ρ, l.length, fun r u => ((l.getD u []).map fun x => if x.1 = r / coords ρ then coord ρ x.2 (r % coords ρ) else 0).sum⟩

section
variable {slots : ℕ} {l : List (Unknown ρ)} {a : alloc.vec.Vec (alloc.vec.Vec (Usize × Element))} (ha : AreUnknowns ρ a.val l)
  (hs : slots ≤ 256) (hl : l.length ≤ slots * 8) (ok : ∀ u ∈ l, (u.map (·.1)).Nodup ∧ ∀ x ∈ u, x.1 < slots) {w : Usize} (hw : w.val = coords ρ)
  {m : base.Matrix}
include ha hs hl ok hw
theorem column_spec (u e : Usize) (hu : u.val < l.length) (he : e.val = l[u.val].length * coords ρ) {done : ℕ → ℕ → Prop} (v)
    (h : Partly ρ (mapOf ρ slots l) done { m with «at» := v }) : wedge.aim_loop0_loop0 ⟨0#usize, e⟩ w a m.cols v u ⦃ r =>
      Partly ρ (mapOf ρ slots l) (fun r c => done r c ∨ c = u.val ∧ ∃ x ∈ l[u.val], x.1 = r / coords ρ) { m with «at» := r } ⦄ := by
  have le := coords_le ρ
  have pos := coords_pos ρ
  have big := @usize_big
  have la := ha.length_eq
  have hr := List.forall₂_iff_get.1 ha |>.2 u.val (by omega) hu
  have mc : m.cols.val = l.length := h.cols
  simp only [List.get_eq_getElem] at hr
  unfold wedge.aim_loop0_loop0
  refine index_loop _ (fun k s => Partly ρ (mapOf ρ slots l) (fun r c => done r c ∨ c = u.val ∧ ∃ j, ∃ h : j < l[u.val].length,
    l[u.val][j].1 = r / coords ρ ∧ j * coords ρ + r % coords ρ < k) { m with «at» := s }) _ _ _ _ (by simp)
    (h.mono fun _ _ _ _ d => d.resolve_right (by simp)) ?_ ?_
  · rintro k it it' s hk nx p
    have hj : k.val / coords ρ < l[u.val].length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hd : k.val % coords ρ < coords ρ := Nat.mod_lt _ pos
    obtain ⟨x1, x2⟩ := List.forall₂_iff_get.1 hr |>.2 _ (hr.length_eq ▸ hj) hj
    obtain ⟨o1, o2⟩ := ok _ (List.getElem_mem hu)
    have o3 := o2 _ (List.getElem_mem hj)
    simp only [List.get_eq_getElem] at x1 x2
    have row : l[u.val][k.val / coords ρ].1 * coords ρ + k.val % coords ρ < slots * coords ρ := index_lt o3 hd
    have b1 : slots * coords ρ ≤ 256 * 8 := Nat.mul_le_mul hs le
    have cell := index_lt row hu
    have b2 : slots * coords ρ * l.length ≤ 256 * 8 * (256 * 8) := Nat.mul_le_mul b1 (by omega)
    simp only [wedge.aim_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget a u (by omega), bang (show u.val < a.val.length by omega)]
    step as ⟨i1, e1⟩
    rw [hw] at e1
    simp only [vget' _ i1 (show i1.val < a.val[u.val].val.length by rw [hr.length_eq]; omega), bind_tc_ok, unc]
    step as ⟨i2, e2⟩
    rw [hw] at e2
    simp only [aget (n := 8#usize) _ i2 (show _ < 8 by omega), bind_tc_ok, e1, e2,
      bang (show k.val / coords ρ < a.val[u.val].val.length by rw [hr.length_eq]; omega)]
    refine spec_bind (Usize.mul_spec (by rw [x1, hw]; omega)) fun i4 e4 => ?_
    step as ⟨i5, e5⟩
    rw [x1, hw] at e4
    rw [hw] at e5
    refine spec_bind (Usize.add_spec (by omega)) fun i6 e6 => spec_bind (Usize.mul_spec (by rw [e6, e4, e5, mc]; omega)) fun i7 e7 => ?_
    rw [e6, e4, e5, mc] at e7
    refine spec_bind (Usize.add_spec (by omega)) fun i8 e8 => ?_
    rw [e7] at e8
    simp only [vmut' s i8 (by rw [e8, show s.val.length = _ from p.length]; exact cell), bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, (p.put row hu e8 (scalar_congr (elem_at x2 (by omega)) ?_)).mono ?_⟩
    · simp only [mapOf, block_div _ hd, block_mod _ hd, List.getD_eq_getElem _ _ hu]
      rw [sum_single o1 (fun y => coord ρ y (k.val % coords ρ)) (List.getElem_mem hj)]
    · rintro r - c - (d | ⟨rfl, j, h1, h2, h3⟩)
      · exact .inl (.inl d)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with d | d
      · exact .inl (.inr ⟨rfl, j, h1, h2, d⟩)
      have hd' := Nat.mod_lt r pos
      have e1 : k.val / coords ρ = j := by rw [← d, block_div _ hd']
      have e2 : k.val % coords ρ = r % coords ρ := by rw [← d, block_mod _ hd']
      simp only [e1, e2, h2, Nat.div_add_mod']
      simp
  · rintro it it' s nx p
    simp only [wedge.aim_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, p.mono fun r _ c _ d => d.imp_right fun ⟨d, x, hx, e⟩ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨d, j, hj, e, he ▸ index_lt hj (Nat.mod_lt _ pos)⟩
theorem map_spec (hm : IsMat ρ m (.zero (slots * coords ρ) l.length)) (high : m.high.val = []) :
    wedge.aim_loop0 ⟨0#usize, m.cols⟩ w a m.cols m.at ⦃ r => IsMat ρ { m with «at» := r } (mapOf ρ slots l) ⦄ := by
  have le := coords_le ρ
  have big := @usize_big
  have la := ha.length_eq
  have mc : m.cols.val = l.length := hm.cols
  unfold wedge.aim_loop0
  refine index_loop _ (fun k s => Partly ρ (mapOf ρ slots l) (fun r c => c < k ∨ ∀ x ∈ l.getD c [], x.1 ≠ r / coords ρ) { m with «at» := s })
    _ _ _ _ (by simp) ⟨hm.rows, hm.cols, hm.length, high, hm.good, fun r hr c hc d => ?_⟩ ?_ ?_
  · refine scalar_congr (hm.entry (fun _ => high) hr hc) (congrArg _ (List.sum_eq_zero fun z hz => ?_).symm)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact if_neg (d.resolve_left (by simp) x hx)
  · rintro u it it' s hu nx p
    have hu : u.val < l.length := by omega
    have hr := (List.forall₂_iff_get.1 ha |>.2 u.val (by omega) hu).length_eq
    obtain ⟨o1, o2⟩ := ok _ (List.getElem_mem hu)
    have : l[u.val].length ≤ slots := by
      simpa using (List.subperm_of_subset o1 (l₂ := List.range slots) fun a h => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h; simpa using o2 x hx).length_le
    have : l[u.val].length * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) le
    simp only [List.get_eq_getElem] at hr
    simp only [wedge.aim_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget a u (by omega), bang (show u.val < a.val.length by omega)]
    refine spec_bind (Usize.mul_spec (by rw [vec_len_val, hr, hw]; omega)) fun e he => ?_
    rw [vec_len_val, hr, hw] at he
    refine spec_bind (column_spec ha hs hl ok hw u e hu he s p) fun s' p' => (spec_ok _).2 ⟨_, rfl, p'.mono fun r _ c _ d => ?_⟩
    by_cases z : c = u.val
    · subst z
      by_cases y : ∃ x ∈ l[u.val], x.1 = r / coords ρ
      · exact .inr ⟨rfl, y⟩
      · exact .inl (.inr fun x hx e => y ⟨x, by rwa [List.getD_eq_getElem _ _ hu] at hx, e⟩)
    · exact .inl (d.imp_left fun d => by omega)
  · rintro it it' s nx p
    simp only [wedge.aim_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, Partly.whole (p.mono fun r _ c hc _ => .inl (mc ▸ hc)) hm.caps⟩
end

theorem odd_entry (ne : ρ ≠ .Huge) (nq : ρ ≠ .Q) {a : U64} {x : ℤ} (h : IsScalar ρ a x) : OnBit.val (a.val.testBit 0) = x := by
  have e := h.2
  rw [scalar_of_ne ne] at e
  have d : 2 ∣ pub ρ := by cases ρ <;> first | exact absurd rfl nq | norm_num [pub]
  rw [OnBit.val_low, ← Int.cast_natCast]
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).2 (((ZMod.intCast_eq_intCast_iff ..).1 e).of_dvd (Int.natCast_dvd_natCast.2 d))
theorem row_spec {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M) (ne : ρ ≠ .Huge) (r : Usize) (row : alloc.vec.Vec U64) {W : ℕ}
    (h : row.val = List.replicate W 0#u64) (hW : M.cols ≤ 64 * W) : wedge.aim_loop1_loop0 ⟨0#usize, m.cols⟩ m.rows m.cols m.at m.high r row ⦃ x =>
      Row M.cols W x.val ∧ (ρ ≠ .Q → ∀ u < M.cols, see .Bit x.val u =
        ((if r.val < M.rows then M.val r.val u else if r.val - M.rows = u then 1 else 0 : ℤ) : ZMod (size .Bit))) ⦄ := by
  have mr := hm.rows
  have mc := hm.cols
  unfold wedge.aim_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => x.val.length = W ∧ ∀ u, x.val[u / 64]!.val.testBit (u % 64) = (decide (u < k) &&
    if r.val < M.rows then m.at.val[r.val * M.cols + u]!.val.testBit 0 else decide (r.val - M.rows = u))) _ _ _ _ (by simp)
    ⟨by simp [h], fun u => by by_cases c : u / 64 < W <;> simp [h, c]⟩ ?_ ?_
  · rintro k it it' x hk nx ⟨p1, p2⟩
    simp only [wedge.aim_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun (b : U64) => b.val = (if r.val < M.rows then m.at.val[r.val * M.cols + k.val]!.val.testBit 0
      else decide (r.val - M.rows = k.val)).toNat) ?_ fun b hb => ?_
    · split
      · rename_i c
        have c : r.val < M.rows := by scalar_tac
        refine spec_bind (Calls.Matrix.row_spec m M hm r c) fun s hs => ?_
        have l := hm.row_length c
        have lt : r.val * M.cols + k.val < m.at.val.length := hm.length ▸ index_lt c (by omega)
        simp only [sget s k (by rw [hs, l]; omega), bind_tc_ok, spec_ok, OnBit.low, if_pos c, Nat.toNat_testBit, hs]
        rw [bang (by rw [l]; omega), bang lt]
        simp
      · rename_i c
        have c : ¬ r.val < M.rows := by scalar_tac
        step as ⟨i, hi⟩
        simp only [if_neg c, eq_val, hi, mr, UScalar.cast_fromBool_val_eq]
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    step as ⟨i, hi⟩
    simp only [vmut' x i (by omega), bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using p1, fun u => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, hi]
    by_cases c : k.val / 64 = u / 64
    · rw [← c, set_same (by omega), UScalar.val_or, Nat.testBit_or, c, p2, hy, hj, hb]
      simp only [U64.size, U64.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
      by_cases z : u = k.val
      · subst z; simp; omega
      · have : u % 64 ≠ k.val % 64 := by omega
        have : u < k.val + 1 ↔ u < k.val := by omega
        simp [this]; omega
    · have : u < k.val + 1 ↔ u < k.val := by omega
      rw [set_other _ c, p2]; simp only [this]
  · rintro it it' x nx ⟨p1, p2⟩
    simp only [wedge.aim_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ⟨p1, fun u hu => ?_⟩, fun nq u hu => ?_⟩
    · rw [Frames.see_bit, p2, decide_eq_false (by omega)]; rfl
    · rw [Frames.see_bit, p2, decide_eq_true (by omega), Bool.true_and]
      split
      · exact odd_entry ne nq (hm.entry (fun e => absurd e ne) ‹_› hu)
      · split <;> simp [*] <;> rfl

variable [L : Laws B ρ]
include L
theorem taken_spec {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M) (ne : ρ ≠ .Huge) (e : Usize) (he : e.val = M.rows + M.cols) :
    wedge.aim_loop1 B ⟨0#usize, e⟩ m.rows m.cols m.at m.high (.new _) (.new _) ⦃ r => nats r.val = if ρ = .Q then List.range M.cols else
      independentOf 2 M.cols (fun r u => if r < M.rows then M.val r u else if r - M.rows = u then 1 else 0) (List.range (M.rows + M.cols)) ⦄ := by
  have mc := hm.cols
  have caps := hm.caps
  have big := @usize_big
  set row : ℕ → ℕ → ℤ := fun r u => if r < M.rows then M.val r u else if r - M.rows = u then 1 else 0
  unfold wedge.aim_loop1
  refine index_loop _ (fun k (s : _ × alloc.vec.Vec Usize) => if ρ = .Q then nats s.2.val = List.range (min k M.cols) else
    nats s.2.val = (List.range k).foldl (turnOf 2 M.cols row) [] ∧ Spans M.cols ((M.cols + 63) / 64) row s.1.val (nats s.2.val))
    _ _ _ _ (by simp) (by split <;> simp [nats, Frames.spans_nil]) ?_ ?_
  · rintro r it it' ⟨basis, taken⟩ hr nx p
    simp only [wedge.aim_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring, Ring.eq_eq]
    step as ⟨W, hW⟩
    step as ⟨z, hz⟩
    refine spec_bind (row_spec hm ne r z hz (by omega)) fun x ⟨x1, x2⟩ => ?_
    have nl := nats_length taken.val
    have lt : taken.len < m.cols ↔ (nats taken.val).length < M.cols := by rw [nats_length]; scalar_tac
    simp only [lt, decide_eq_true_eq, List.range_succ, List.foldl_concat]
    by_cases q : ρ = .Q
    · simp only [if_pos q] at p ⊢
      have l := congrArg List.length p
      rw [List.length_range] at l
      split
      · refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun u hu => (spec_ok _).2 ?_
        exact ⟨_, rfl, by rw [hu, nats_push, p, show min r.val M.cols = r.val by omega, min_eq_left (by omega), List.range_succ]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [p]; congr 1; omega⟩
    · simp only [if_neg q] at p ⊢
      rw [← p.1]
      split
      · rename_i c
        refine spec_bind (Frames.independent_turn basis x r.val p.2 (by convert x1 using 1; omega) (x2 q) c (by omega) (by omega))
          fun ⟨b, basis'⟩ ⟨h1, h2⟩ => ?_
        simp only [Std.uncurry_apply_pair]
        cases b
        · exact (spec_ok _).2 ⟨_, rfl, h1.symm, by rw [h1] at h2; exact h2⟩
        · simp only [if_true] at h1 ⊢
          refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun u hu => (spec_ok _).2 ?_
          exact ⟨_, rfl, by rw [hu, nats_push, h1], by rw [hu, nats_push, ← h1]; exact h2⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, (Frames.turnOf_full c _).symm, p.2⟩
  · rintro it it' ⟨basis, taken⟩ nx p
    simp only [wedge.aim_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    split <;> rename_i q
    · rwa [if_pos q, min_eq_right (by omega)] at p
    · rw [if_neg q, he] at p; exact p.1
theorem aim_spec (ne : ρ ≠ .Huge) (t : Terms) (κ : Kind) (j : Usize) (v : Valid t) (h : InUse t ρ κ) (hj : j.val < t.n.val) :
    wedge.aim B t κ j ⦃ m taken => IsMat ρ m (aimMap t ρ κ j.val) ∧ nats taken.val = aimedAt t ρ κ j.val ⦄ := by
  have le := coords_le ρ
  have sz := sizes_facts v κ
  have big := @usize_big
  unfold wedge.aim
  simp only [Frames.kind_eq, bind_tc_ok, L.ring, decide_eq_true_eq]
  refine spec_bind (Pₘ := fun (a : alloc.vec.Vec Element) => κ = .Gate → AreElems ρ a.val (weightsOf t ρ j.val)) ?_ fun last hl => ?_
  · split
    · exact spec_mono (Frames.weights_spec v ne j hj) fun _ h _ => h
    · exact (spec_ok _).2 fun e => absurd e ‹_›
  step as ⟨w, hw⟩
  obtain ⟨o1, o2⟩ := unknowns_ok v h (if κ = .Gate then weightsOf t ρ j.val else [])
  refine spec_bind (Frames.unknowns_spec v (Frames.tame_of h) last.deref (if κ = .Gate then weightsOf t ρ j.val else []) fun e => ?_) fun a ha => ?_
  · rw [if_pos e]; exact ⟨by simpa using hl e, by simp [weightsOf, slotsAt]⟩
  have la := ha.length_eq
  have : slotsOf t κ * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) le
  step as ⟨s, hs⟩
  refine spec_bind (Usize.mul_spec (by rw [hs, hw]; omega)) fun i hi => ?_
  rw [hs, hw] at hi
  refine spec_bind (Calls.Matrix.new_spec i a.len (by omega) (by rw [vec_len_val]; omega)) fun m ⟨hm, high⟩ => ?_
  have hm := hm ρ
  rw [hi, vec_len_val, la] at hm
  refine spec_bind (map_spec ha (by omega) o1 o2 hw hm high) fun x hx => ?_
  have := hm.rows
  have := hm.cols
  have := hm.caps
  step as ⟨e, he⟩
  exact spec_bind (taken_spec B hx ne e (by rw [he, ← hx.rows, ← hx.cols])) fun r hr => (spec_ok _).2 ⟨hx, hr⟩

end Refine.LargeEngine.Proof.Wedge
