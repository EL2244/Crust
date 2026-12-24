import Refine.GlazeLasting.Proof.Coin.Shares
/-! # Program::start -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open _root_.Glaze.Lasting (root)

theorem root_ne (x : F) : (root x)⁻¹ ≠ 0 ↔ x ≠ 0 ∧ IsSquare x := by
  rw [← inv_root]
  unfold Refine.Moulin.invRootOf
  split
  · rename_i h
    refine ⟨fun _ => h, fun _ => ?_⟩
    have := inv_root x
    rw [Refine.Moulin.invRootOf, if_pos h] at this
    rw [this]
    refine inv_ne_zero fun z => h.1 ?_
    rw [← Glaze.Lasting.root_sq Glaze.Lasting.seven_no_square h.2, z]; simp
  · rename_i h; simpa using fun a b => h ⟨a, b⟩

theorem atoms_eq (s : Program) (k j : ℕ) : (if s.L.one + 1 ≤ j ∧ j < s.L.one + 1 + s.L.masks then s.squares[s.L.mask k 0 + (j - (s.L.one + 1))]! else
    Function.update (fun i => if 0 ≤ i ∧ i < 0 + s.L.one then s.slots[s.L.source k 0 + (i - 0)]! else (0 : ℕ → F) i) s.L.one (if s.least then 1 else 0) j) =
    join s.L.atoms (s.atom k) 0 j := by
  have := atom_lt s.L
  unfold join Program.atom
  split
  · rw [if_pos (show j < s.L.atoms by omega), if_neg (show ¬ j < s.L.one by omega), if_neg (show ¬ j = s.L.one by omega)]
    exact congrArg (s.squares[·]!) (by unfold Layout.mask Layout.source at *; omega)
  by_cases c : j = s.L.one
  · rw [c, Function.update_self, if_pos (show s.L.one < s.L.atoms by omega), if_neg (lt_irrefl _), if_pos rfl]
  rw [Function.update_of_ne c]
  split
  · rw [if_pos (show j < s.L.atoms by omega), if_pos (show j < s.L.one by omega), Layout.source_add, Nat.sub_zero]
  · rw [if_neg (show ¬ j < s.L.atoms by omega)]; rfl
theorem refused {α : Type} (e) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame error.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
set_option maxHeartbeats 1000000 in
theorem fill_spec {l t} {s : Program} (h : LayoutIs l s.L) (ht : TapeIs t s.L s.far) {slots squares : Slice U64} (ha : Holding slots.val s.slots)
    (hb : Holding squares.val s.squares) (ha' : s.L.used ≤ s.slots.length) (hb' : s.L.used ≤ s.squares.length) {n width size : Usize} (hn : n.val = s.L.coins)
    (hw : width.val = 1) (hs : size.val = s.L.atoms + 55) {inv cells : alloc.vec.Vec U64}
    (hi : Has inv.val (s.L.coins * s.L.sources) fun i => (root s.record.squares[i]!)⁻¹) (hc : Has cells.val (s.L.coins * (s.L.atoms + 55)) fun _ => 0) :
    program.Program.start_loop1 ⟨0#usize, n⟩ l slots squares s.least t.chain t.sources t.masks t.rounds t.end width inv size cells ⦃ r =>
      Grid r.val (s.L.atoms + 55) s.L.coins fun k => join s.L.atoms (s.atom k) (s.L.start (s.atom k) (s.record.q s.L k)) ⦄ := by
  unfold program.Program.start_loop1
  have hL := h.fits
  have := hL.atoms_le; have := hL.coins_le'; have := hL.used_le; have := atom_lt s.L; have e2 := ht.2.1; have := hL.sources_le
  have e3 : s.L.one = s.L.sources + s.L.masks + 1 := rfl
  have e4 : s.L.squares = s.L.sources + s.L.masks := rfl
  have A := Has.of ha; have B := Has.of hb; have := A.1; have := B.1; have := hi.1
  generalize hG : (fun k => join s.L.atoms (s.atom k) (s.L.start (s.atom k) (s.record.q s.L k))) = G
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Grid y.val (s.L.atoms + 55) s.L.coins fun j => if j < k then G j else 0) _ _ _ _ (by simp)
    ((Grid.of hc).congr (by simp)) ?_ ?_
  · intro k it it' y hk e hy
    have hk : k.val < s.L.coins := by omega
    have := hy.1; have := cell_le (s.L.atoms + 55) hk; have := Nat.mul_le_mul hL.coins_le' (show s.L.atoms + 55 ≤ 209 by omega)
    have := Layout.plain_lt hk; have := cell_le s.L.sources hk; have := Nat.mul_le_mul hL.coins_le' hL.sources_le.2
    have p1 : s.L.plain k.val = s.L.source k.val 0 + s.L.squares := (Layout.source_add ..).symm
    have p2 : s.L.mask k.val 0 = s.L.source k.val 0 + s.L.sources := (Layout.source_add ..).symm
    simp only [program.Program.start_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref_mut]
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; rw [hs] at h3
    have : i4.val * size.val = k.val * (s.L.atoms + 55) + (s.L.atoms + 55) := by rw [h4, hs, Nat.succ_mul]
    step as ⟨i5, h5⟩
    step as ⟨own, back, ho, ho', hback⟩
    have row := hy.row hk
    rw [if_neg (by omega), ← h3, show i3.val + (s.L.atoms + 55) = i5.val by omega, ← ho] at row
    have := row.1
    step with one_spec hL ht as ⟨o, h6⟩
    have : o.val ≤ own.length := by simp only [Slice.length]; omega
    step as ⟨u, back1, hu, hu', hback1⟩
    step with source_spec h k 0#usize (by simp; omega) as ⟨i7, h7⟩; step with plain_spec h k hk as ⟨i8, h8⟩; step as ⟨i9, h9⟩
    step as ⟨s1, hs1, hs1'⟩
    have : u.length = s1.length := by omega
    step as ⟨s2, hs2⟩
    have A1 : Has s1.val s.L.one fun i => s.slots[s.L.source k.val 0 + i]! := by
      have := A.slice (a := i7.val) (show i9.val ≤ _ by omega)
      rwa [show i9.val - i7.val = s.L.one by omega, ← hs1, h7] at this
    have r1 := row.setSlice A1 (a := 0) (by omega)
    refine spec_bind (Pₘ := fun x => x.1.val = own.val.setSlice! 0 s1.val ∧ Word x.2 (if s.least then 1 else 0 : F)) ?_ ?_
    · split <;> simp [*, word_one, word_zero]
    rintro ⟨own1, f⟩ ⟨h1, hf⟩
    dsimp only at h1 hf
    rw [← h1] at r1
    have := r1.1
    simp only [Std.uncurry_apply_pair]
    step with one_spec hL ht as ⟨o1, h10⟩; step as ⟨own2, h2⟩
    have r2 := r1.set o1.val hf
    rw [← Slice.set_val_eq, ← h2, h10] at r2
    have := r2.1
    step with one_spec hL ht as ⟨o2, h11⟩; step as ⟨i12, h12⟩; step with atoms_spec hL ht as ⟨i13, h13⟩
    step as ⟨s3, back2, hs3, hs3', hback2⟩
    step with mask_spec h k 0#usize (by simp; omega) as ⟨i14, h14⟩; step with plain_spec h k hk as ⟨i15, h15⟩
    step as ⟨s4, hs4, hs4'⟩
    have : s3.length = s4.length := by omega
    step as ⟨s5, hs5⟩
    have B1 : Has s4.val s.L.masks fun i => s.squares[s.L.mask k.val 0 + i]! := by
      have := B.slice (a := i14.val) (show i15.val ≤ _ by omega)
      rwa [show i15.val - i14.val = s.L.masks by omega, ← hs4, h14] at this
    have r3 := r2.setSlice B1 (a := s.L.one + 1) (by omega)
    step as ⟨i16, h16⟩; rw [e2] at h16
    step as ⟨s6, hs6, _⟩
    have i1 := hi.drop i16.val
    rw [← hs6] at i1
    have g : Grid (back2 s5).val 1 (s.L.atoms + 55) (join s.L.atoms (flat ∘ s.atom k.val) 0) := by
      rw [show (0 : ℕ → ℕ → F) = flat ∘ (0 : ℕ → F) from rfl, join_flat, hback2, hs5, Slice.setSlice!_val, h12, h11]
      exact Has.one (r3.congr fun j _ => atoms_eq s k.val j)
    step with start_spec (q := s.record.q s.L k.val) hL ht hw (by have := i1.1; simp only [Slice.length]; omega)
      (fun j hj => Word.congr (i1.2 j (by omega)) (by rw [h16]; rfl)) g as ⟨own4, h4'⟩
    rw [Layout.start_map, join_flat] at h4'
    refine ⟨_, rfl, ?_⟩
    rw [hback, h3, vec_setSlice]
    refine (hy.put h4'.one hk).congr fun j _ x _ => ?_
    by_cases c : j = k.val
    · rw [c, Function.update_self, if_pos (by omega), ← hG]
    · rw [Function.update_of_ne c]; split <;> split <;> first | rfl | omega
  · intro it it' y e hy
    simp only [program.Program.start_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hy.congr fun j hj x _ => by rw [if_pos (by omega)]⟩

set_option maxHeartbeats 1000000 in
theorem program_start {l L} (far : U64) {slots squares : Slice U64} {a b} (least) {opened : alloc.vec.Vec U64} {x} (h : LayoutIs l L) (hf : far.val < 2 ^ 63)
    (ha : Holding slots.val a) (hb : Holding squares.val b) (ha' : L.used ≤ a.length) (hb' : L.used ≤ b.length) (hx : Holding opened.val x) :
    program.Program.start l far slots squares least opened ⦃ r => Alike ProgramIs r (Program.start L far.val a b least x) ⦄ := by
  unfold program.Program.start Program.start
  have hL := h.fits
  have := hL.atoms_le; have := hL.coins_le'; have := hL.masks_le; have := hL.opened_length; have := holding_length ha; have X := Has.of hx; have := X.1
  have : 0 < L.used := by have := hL.2.1; rw [Layout.used_eq]; omega
  have := Nat.mul_le_mul hL.coins_le' hL.sources_le.2; have := Nat.mul_le_mul hL.coins_le' (show L.atoms + 55 ≤ 209 by omega)
  have := Nat.mul_le_mul hL.coins_le' (show L.masks + 1 ≤ 62 by omega); have := h.groups; have := hL.2.2.2.1; have := lanes_val
  step with tape_new h far hf as ⟨t, ht⟩; step with coins_spec h as ⟨n, hn⟩
  have e2 := ht.2.1; have e3 := ht.2.2.1
  have emp : core.slice.Slice.is_empty slots = ok false := by
    have : slots.val ≠ [] := List.ne_nil_of_length_pos (by omega)
    simp [core.slice.Slice.is_empty, this]
  simp only [emp, bind_tc_ok, Std.lift]
  generalize hw : UScalar.cast_fromBool .Usize (¬ false) = width
  have hw : width.val = 1 := by rw [← hw]; simp
  step as ⟨i1, h1⟩; rw [hn, e2] at h1
  rw [check_eq]
  by_cases c : x.length = L.coins * L.sources
  swap
  · rw [decide_eq_false (by scalar_tac)]
    simp only [need, if_neg c, Bool.false_eq_true, if_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [refused]; exact (spec_ok _).2 rfl
  rw [decide_eq_true (by scalar_tac)]
  simp only [if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step with inverses_spec (s := opened.deref) (by rwa [deref_val]) as ⟨inv, hinv⟩
  refine spec_bind (Pₘ := fun r => (r = true ↔ ∀ y ∈ x, y ≠ 0 ∧ IsSquare y)) ?_ fun sound hs => ?_
  · unfold program.Program.start_loop0
    refine spec_mono (all_loop _ (fun i => (root x[i]!)⁻¹ ≠ 0) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
    · intro i it it' y _ hi e
      have hi : i.val < inv.val.length := by simpa using hi
      simp only [program.Program.start_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨u, hu⟩; step with fp_ne (hu ▸ hinv.get hi) word_zero as ⟨b, hb⟩
      exact ⟨_, rfl, by rw [Bool.and_eq_true, hb]⟩
    · intro it it' y e
      simp only [program.Program.start_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · rw [hr]
      simp only [root_ne, true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length, hinv.1]
      refine ⟨fun q y hy => ?_, fun q j _ hj => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have := q i (by simp) hi; rwa [getElem!_pos x i hi] at this
      · rw [getElem!_pos x j hj]; exact q _ (List.getElem_mem _)
  rw [check_eq]
  cases sound
  · have : ¬ ∀ y ∈ x, y ≠ 0 ∧ IsSquare y := fun q => by simpa using hs.2 q
    simp only [need, if_pos c, if_neg this, Bool.false_eq_true, if_false, bind_tc_ok]
    rw [refused]; exact (spec_ok _).2 rfl
  simp only [if_true, bind_tc_ok, need, if_pos c, if_pos (hs.1 rfl), secret_new]
  step with atoms_spec hL ht as ⟨A, hA⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨size, hsize⟩
  have hsize : size.val = L.atoms + 55 := by rw [hsize, hw, h5, hA, h4, Nat.mul_one]
  step as ⟨i6, h6⟩; rw [hn, hsize] at h6
  step with zeros_spec as ⟨z, hz⟩; step as ⟨i7, h7⟩; rw [hw, hn, Nat.mul_one] at h7
  generalize hS : (⟨L, far.val, a, b, least, 0, x, .replicate (L.coins * (L.masks + 1)) 0, .replicate (5 * L.groups) 0⟩ : Program) = S
  have F := fill_spec (s := ⟨L, far.val, a, b, least, 0, x, .replicate (L.coins * (L.masks + 1)) 0, .replicate (5 * L.groups) 0⟩) h ht ha hb ha' hb' h7 hw hsize
    (c ▸ hinv) (h6 ▸ hz)
  step with F as ⟨cells, hcells⟩
  rw [if_pos (UScalar.eq_of_val_eq hw)]
  step with spare_sums_spec h ha hb ha' hb' as ⟨sp, hsp⟩
  step as ⟨i8, h8⟩; step as ⟨i9, h9⟩; rw [h8, hn, e3] at h9
  step with zeros_spec as ⟨z1, hz1⟩; step as ⟨i10, h10⟩; step with zeros_spec as ⟨z2, hz2⟩
  have h10 : i10.val = 5 * L.groups := by simp_all
  subst hS
  refine ⟨⟨hL, by simp⟩, ht, ⟨hn, hw, rfl, by simp [Layout.served_zero]⟩, ?_, hsp.holding_map, hx, ?_, ?_, c, by simp, by simp⟩
  · simp only [join_rows]; exact hcells.holding
  · exact hz1.holding (by simp [h9]) fun i hi => by simp [← h9, hi]
  · exact hz2.holding (by simp [h10]) fun i hi => by simp [← h10, hi]

end Refine.GlazeLasting.Coin
