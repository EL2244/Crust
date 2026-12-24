import Refine.SeedEngineFirm.Proof.Sheet.Shelf
import Refine.SeedEngineFirm.Proof.Account.Forms
import Refine.SeedEngine.Proof.Relay.Base
/-! # Rows with no place -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Book IsRows IsBook overTwo)
open seed_engine.firm.account.sheet (Sheet)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
variable {R T : Type} [CommRing R] {C : Field R T}

theorem wipesK : Prove.Wipes k.K.Insts.ZeroizeDefaultIsZeroes := ⟨fun _ => rfl, (Polys.wipes_blanket ((spec_imp_exists defaultK_spec).imp fun _ h => h.1)).vec⟩
theorem wipesF : Prove.Wipes fq.F.Insts.ZeroizeDefaultIsZeroes := ⟨fun _ => rfl, (Polys.wipes_blanket ⟨fq.F.ZERO, by
  simp [fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, fq.F.ZERO]; rfl⟩).vec⟩
theorem wipesP : Prove.Wipes fp.P.Insts.ZeroizeDefaultIsZeroes :=
  ⟨fun _ => rfl, (Polys.wipes_blanket ((spec_imp_exists fp.P.default_spec).imp fun _ h => h.1)).vec⟩
theorem wipesL : Prove.Wipes lam.Lam.Insts.ZeroizeDefaultIsZeroes := ⟨fun _ => rfl, (Polys.wipes_blanket ⟨_, rfl⟩).vec⟩
theorem wipesG : Prove.Wipes large.Six.Insts.ZeroizeDefaultIsZeroes := ⟨fun _ => rfl, (Polys.wipes_blanket ⟨_, Large.defaultSix_eq⟩).vec⟩

theorem add_bytes (W : Words64) (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length < 2 ^ 63) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => bytes r.val = bytes v.val ++ bytes s.val ∧
      r.val.length = v.val.length + s.val.length ⦄ :=
  spec_mono (extend_spec v s (by have := umax W; omega)) fun r h => by simp [h]
theorem byte_cast (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq]
  simp [le, Fin.ofNat]
theorem four_bytes (x : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).to_slice.val = le 4 x.val := by
  rw [to_slice_val, u32_to_le, Naming.le_four_cast]
theorem class_eq (r : Ring) : program.firm.class r = ok (classAt r) := by cases r <;> rfl
theorem mark_spec (ring : Ring) : firm.account.forms.mark ring ⦃ r => [byte r] = le 1 (ringByte ring) ⦄ := by
  unfold firm.account.forms.mark
  rw [class_eq, bind_tc_ok]
  have c : (IScalar.hcast .U8 (read_discriminant (classAt ring) : Isize)).val = classOf ring ∧ classOf ring ≤ 4 := by
    cases ring <;> simp [classAt, classOf, IScalar.hcast_val_eq, read_discriminant, firm.pads.Class.read_discriminant]
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun n => ringByte ring = classOf ring + 8 * (n.val % 32)) (by cases ring <;> exact (spec_ok _).2 rfl) fun n hn => ?_
  step as ⟨i, hi⟩
  have e : (UScalar.cast .U8 i).val = n.val % 32 := by rw [UScalar.cast_val_eq, hi]; simp; omega
  refine spec_bind (U8.mul_spec (by scalar_tac)) fun a ha => spec_mono (U8.add_spec (by scalar_tac)) fun r hr => ?_
  rw [← le_one, hr, ha, e, c.1, hn]; rfl
theorem whole_eq (ring : Ring) : program.Ring.whole ring = ok (decide (IsWholeRing ring)) := by
  cases ring <;> simp [program.Ring.whole, IsWholeRing]
theorem sized_spec (W : Words64) (ring : Ring) (m count : Usize) (d) (hm : m.val ≤ 8) (hc : count.val < 2 ^ 50) :
    firm.account.rows.sized ring m count d ⦃ r => (r = true ↔ Sized m.val ring count.val d) ⦄ := by
  have := umax W
  unfold firm.account.rows.sized
  cases d <;> simp only [ringEq_eq, bind_tc_ok, Sized, decide_eq_true_eq]
  case Words x =>
    split
    · step as ⟨i, hi⟩
      have : m.val * i.val ≤ 8 * 2 ^ 50 := by gcongr; omega
      step as ⟨j, hj⟩
      simp [*, nums, upto]
    · simp [*]
  all_goals (try split_ifs) <;> simp [*, nums]

/-- A loop whose turns each add one row or product to the rows of one ring. -/
theorem rows_loop {get set see put} (S : Shelf C get set see put) {op : Sheet → Usize → Result (core.result.Result Usize Abort × Sheet)}
    {f : Rows R → ℕ → Rows R} (hf : ∀ r a, Longer r (f r a) ∧ size (f r a) = size r + 1) (n : Usize) (s : Sheet) {y}
    (h : IsRows C (get s.book) y) (hy : Fine y) (b : size y + n.val < 2 ^ 56)
    (one : ∀ (s : Sheet) (i : Usize) y, i.val < n.val → IsRows C (get s.book) y → Prove.Room y 1 →
      op s i ⦃ r s' => (∃ k, r = .Ok k) ∧ ∃ u, s' = { s with book := set s.book u } ∧ IsRows C u (f y i.val) ⦄) : loop (fun (it, s) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (done (core.result.Result.Ok (), s))
      | some i =>
        let (r, s1) ← op s i
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => ok (cont (it', s1))
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
          ok (done (r1, s1))) (⟨0#usize, n⟩, s) ⦃ r s' => r = .Ok () ∧
      ∃ u, s' = { s with book := set s.book u } ∧ IsRows C u ((List.range n.val).foldl f y) ⦄ := by
  refine index_loop _ (fun k x => ∃ u, x = { s with book := set s.book u } ∧ IsRows C u ((List.range k).foldl f y) ∧
    Fine ((List.range k).foldl f y) ∧ size ((List.range k).foldl f y) = size y + k) _ _ n s (by simp)
    ?_ ?_ ?_
  · exact ⟨get s.book, by rw [S.lens.2.2.1], h, hy, rfl⟩
  · rintro i it it' _ hi e ⟨u, rfl, h1, h2, h3⟩
    simp only [e, bind_tc_ok]
    refine spec_bind (one _ i _ hi (by rw [S.lens.1]; exact h1) (h2.room (by omega))) ?_
    rintro ⟨_, _⟩ ⟨⟨k, rfl⟩, v, rfl, hv⟩
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, v, by simp only [S.lens.2.1], ?_⟩
    rw [List.range_succ, List.foldl_concat]
    exact ⟨hv, (hf _ _).1.1 h2, by rw [(hf _ _).2, h3]; rfl⟩
  · rintro it it' _ e ⟨u, rfl, h1, -⟩
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, u, rfl, h1⟩
theorem fold_range {α β : Type} (f : β → α → β) (l : List α) (d : α) (y : β) :
    (List.range l.length).foldl (fun r i => f r (l.getD i d)) y = l.foldl f y := by
  rw [← List.foldl_map (f := fun i => l.getD i d)]
  congr 1
  exact List.ext_getElem (by simp) fun i _ h => by simp [List.getD_eq_getElem?_getD, h]
theorem ends_row (W : Words64) {I} (L : Prove.Wipes I) {r y a x} (h : IsRows C r y) (hr : Prove.Room y 1) (ha : C.Is a x)
    (k : check.prove.Rows T → Sheet) : (do
      let (i, r') ← check.prove.Rows.row I r a
      ok ((core.result.Result.Ok i : core.result.Result Usize Abort), k r')) ⦃ r s' => (∃ k, r = .Ok k) ∧ ∃ u, s' = k u ∧ IsRows C u (y.row x) ⦄ :=
  spec_bind (Prove.row_of W L h hr ha) fun ⟨n, u⟩ h => (spec_ok _).2 ⟨⟨n, rfl⟩, u, rfl, h.2⟩
theorem item {G : T → Prop} {φ : T → R} (v : alloc.vec.Vec T) (i : Usize) (hv : ∀ a ∈ v.val, G a) (hi : i.val < (v.val.map φ).length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ a => G a ∧ φ a = (v.val.map φ).getD i.val 0 ⦄ := by
  have hi : i.val < v.val.length := by simpa using hi
  exact spec_mono (Prove.item_at v i hi) fun a e => ⟨e ▸ hv _ (List.getElem_mem hi), by simp [e, List.getD_eq_getElem?_getD, hi]⟩
theorem getD_map {S : Type} [CommRing S] (f : R → S) (l : List R) {i : ℕ} (h : i < (l.map f).length) : (l.map f).getD i 0 = f (l.getD i 0) := by
  have : i < l.length := by simpa using h
  simp [List.getD_eq_getElem?_getD, this]

/-- add_one ends a row on item i of l. -/
def Adds (C : Field R T) (get : check.prove.Book → check.prove.Rows T) (set : check.prove.Book → check.prove.Rows T → check.prove.Book)
    (ring : Ring) (d : store.Data) (z : Array k.K 8#usize) (m : Usize) (l : List R) : Prop :=
  ∀ (s : Sheet) (i : Usize) y, i.val < l.length → IsRows C (get s.book) y → Prove.Room y 1 → firm.account.sheet.Sheet.add_one s ring d (z, m) i
    ⦃ r s' => (∃ k, r = .Ok k) ∧ ∃ u, s' = { s with book := set s.book u } ∧ IsRows C u (y.row (l.getD i.val 0)) ⦄
/-- The ring of accounts that takes the rows, if there is one. -/
theorem plain_cases (W : Words64) (H : Wholes) {m ring count d v} (hm : Degree m) (h : AreRows m ring count d v) :
    (¬ Sized m ring count d ∧ ∀ y, plainRows ring v y = none) ∨ Sized m ring count d ∧ ∃ (R T : Type) (_ : CommRing R) (C : Field R T),
      ∃ get set see put l, Shelf C get set see put ∧ l.length = count ∧ (∀ y, plainRows ring v y = some (put y (rowsOn (see y) l))) ∧
        ∀ z (n : Usize), ArePowers m z → n.val = m → Adds C get set ring d z n l := by
  cases ring
  case Bit =>
    obtain ⟨x, rfl, hx, rfl⟩ := h
    refine .inr ⟨⟨rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfK, by simp [Vec.ks], fun _ => rfl, fun z n hz hn s i y hi hr ro => ?_⟩
    have hi : i.val < count := by simpa [Vec.ks] using hi
    refine spec_bind ((H W).2.2.1 m z n x.deref _ i hm hz hn (by rw [deref_val]; exact hx) (by unfold upto; omega)) fun a ha => ?_
    exact ends_row W wipesK hr ro ⟨trivial, by simp [fieldK, ha, Vec.ks, List.getD_eq_getElem?_getD, hi]⟩ _
  case Residue =>
    obtain ⟨x, rfl, rfl, hx, g⟩ := IsVec.residue h.1 h.2
    refine .inr ⟨⟨.inl rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfF, by simp [Vec.qs, hx], fun _ => rfl, fun z n hz hn s i y hi hr ro => ?_⟩
    refine spec_bind (item (φ := res) x i g (by simpa [Vec.qs] using hi)) fun a ha => spec_bind (embedF_spec a ha.1) fun b hb => ?_
    exact ends_row W wipesF hr ro ⟨hb.1, by rw [getD_map _ _ hi]; exact hb.2.trans (congrArg _ ha.2)⟩ _
  case Short =>
    obtain ⟨x, rfl, rfl, hx, g⟩ := IsVec.ten h.1 h.2
    refine .inr ⟨⟨.inr rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfP, by simp [Vec.ss, hx], fun _ => rfl, fun z n hz hn s i y hi hr ro => ?_⟩
    refine spec_bind (item (φ := resS) x i g (by simpa [Vec.ss] using hi)) fun a ha => spec_bind (fp.P.embed_spec a ha.1) fun b hb => ?_
    exact ends_row W wipesP hr ro ⟨hb.1, by rw [getD_map _ _ hi]; exact hb.2.trans (congrArg _ ha.2)⟩ _
  case Large =>
    obtain ⟨x, rfl, rfl, hx, g⟩ := IsVec.large h.1 h.2
    refine .inr ⟨⟨rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfG, by simp [Vec.larges, hx], fun _ => rfl, fun z n hz hn s i y hi hr ro => ?_⟩
    refine spec_bind (item (φ := Large.resP) x i g (by simpa [Vec.larges] using hi)) fun a ha => spec_bind (Large.embedSix_spec a ha.1) fun b hb => ?_
    exact ends_row W wipesG hr ro ⟨hb.1, by rw [getD_map _ _ hi]; exact hb.2.trans (congrArg _ ha.2)⟩ _
  case K =>
    obtain ⟨x, rfl, rfl, hx⟩ := IsVec.k h.1 h.2
    refine .inr ⟨⟨rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfK, by simp [Vec.ks, elsK, hx], fun _ => rfl, fun z n hz hn s i y hi hr ro => ?_⟩
    exact spec_bind (item (G := fun _ => True) (φ := elK) x i (by simp) hi) fun a ha => ends_row W wipesK hr ro ha _
  case F =>
    obtain ⟨x, rfl, rfl, hx, g⟩ := IsVec.f h.1 h.2
    refine .inr ⟨⟨rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfF, by simp [Vec.fs, elsF, hx], fun _ => rfl, fun z n hz hn s i y hi hr ro => ?_⟩
    exact spec_bind (item (φ := elF) x i g hi) fun a ha => ends_row W wipesF hr ro ha _
  case P26 =>
    obtain ⟨x, rfl, rfl, hx, g⟩ := IsVec.p26 h.1 h.2
    refine .inr ⟨⟨rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfP, by simp [Vec.ts, elsP, hx], fun _ => rfl, fun z n hz hn s i y hi hr ro => ?_⟩
    exact spec_bind (item (φ := elP) x i g hi) fun a ha => ends_row W wipesP hr ro ha _
  case Large6 =>
    obtain ⟨x, rfl, rfl, hx, g⟩ := IsVec.large6 h.1 h.2
    refine .inr ⟨⟨rfl, hx⟩, _, _, _, _, _, _, _, _, _, shelfG, by simp [Vec.large6s, Large.elsSix, hx], fun _ => rfl,
      fun z n hz hn s i y hi hr ro => ?_⟩
    exact spec_bind (item (φ := Large.elSix) x i g hi) fun a ha => ends_row W wipesG hr ro ha _
  case L n =>
    obtain ⟨x, rfl, hx, rfl⟩ := h
    by_cases c : n = 22#usize
    · subst c
      refine .inr ⟨⟨rfl, hx⟩, _, _, _, _, _, _, _, _, x.val.map (elL 22), shelfB, by simp [hx], fun y => by
        rw [plainRows, if_pos (by simp), (Account.read_two (by simp) _).1],
        fun z n hz hn s i y hi hr ro => ?_⟩
      exact spec_bind (item (G := fun _ => True) (φ := elL 22) x i (by simp) hi) fun a ha => ends_row W wipesL hr ro ha _
    · exact .inl ⟨by simp [Sized, c], fun _ => if_neg fun e => c (UScalar.eq_of_val_eq e)⟩
  case Z n => obtain ⟨x, _, rfl, -⟩ := IsVec.z h.1 h.2; exact .inl ⟨by simp [Sized], fun _ => rfl⟩
  case P => obtain ⟨x, rfl, -⟩ := IsVec.p h.1 h.2; exact .inl ⟨by simp [Sized], fun _ => rfl⟩
  case Six => obtain ⟨x, rfl, -⟩ := IsVec.six h.1 h.2; exact .inl ⟨by simp [Sized], fun _ => rfl⟩

variable (W : Words64) {s : Sheet} {ring d} (count : Usize) (ht : Valid s.terms) (hc : count.val < 2 ^ 50)
include W ht hc
theorem add_unsized (h : ¬ Sized (degreeOf s.terms) ring count.val d) :
    firm.account.sheet.Sheet.add s ring count d ⦃ r s' => r = .Err .Order ∧ s' = s ⦄ := by
  unfold firm.account.sheet.Sheet.add
  refine spec_bind (small_spec _ ht) fun e he => spec_bind (small_spec _ ht) fun e' he' => spec_bind (powers_spec e' he') fun z hz => ?_
  refine spec_bind (sized_spec W ring e.m count d (he.2.1 ▸ he.1.bounds.2.1) hc) fun b hb => ?_
  rw [if_neg (by rwa [hb, he.2.1])]
  exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem add_sized {get set see put l y} (S : Shelf C get set see put) (h : Sized (degreeOf s.terms) ring count.val d) (hl : l.length = count.val)
    (A : ∀ z (n : Usize), ArePowers (degreeOf s.terms) z → n.val = degreeOf s.terms → Adds C get set ring d z n l)
    (hr : IsRows C (get s.book) y) (hy : Fine y) (b : size y < 2 ^ 50) : firm.account.sheet.Sheet.add s ring count d ⦃ r s' => r = .Ok () ∧
      ∃ u, s' = { s with book := set s.book u } ∧ IsRows C u (rowsOn y l) ⦄ := by
  unfold firm.account.sheet.Sheet.add
  refine spec_bind (small_spec _ ht) fun e he => spec_bind (small_spec _ ht) fun e' he' => spec_bind (powers_spec e' he') fun z hz => ?_
  refine spec_bind (sized_spec W ring e.m count d (he.2.1 ▸ he.1.bounds.2.1) hc) fun b hb => ?_
  rw [if_pos (by rwa [hb, he.2.1]), rowsOn, ← fold_range _ _ 0, hl]
  exact rows_loop S (op := (firm.account.sheet.Sheet.add_one · ring d (z, e.m) ·)) (f := fun r i => r.row (l.getD i 0)) (fun r a => ⟨longer_row .., by simp [size, Rows.row]; omega⟩) count s hr hy (by omega) fun s i y hi =>
    A z e.m hz he.2.1 s i y (hl ▸ hi)
omit ht hc in
theorem add_spec (H : Wholes) {p v} (h : IsSheet s p) (ht : Valid p.terms) (hv : AreRows (degreeOf p.terms) ring count.val d v)
    (b : entries p.book + count.val < 2 ^ 30) : firm.account.sheet.Sheet.add s ring count d ⦃ r s' =>
      r = (if (plainRows ring v p.book).isSome then .Ok () else .Err .Order) ∧ IsSheet s' { p with book := (plainRows ring v p.book).getD p.book } ⦄ := by
  rw [← h.fixed.1] at ht hv
  obtain ⟨c, e⟩ | ⟨c, R, T, _, C, get, set, see, put, l, S, hl, e, A⟩ := plain_cases W H (degree_of ht).1 hv <;> rw [e]
  · exact spec_mono (add_unsized W count ht (by omega) c) fun ⟨_, _⟩ ⟨e1, e2⟩ => ⟨e1, e2 ▸ h⟩
  · have k := S.count p.book (rowsOn (see p.book) l)
    have f := fine (S.ok h.book.2.1)
    refine spec_mono (add_sized W count ht (by omega) S c hl A (S.read h.book.1) f (by omega)) ?_
    rintro ⟨_, _⟩ ⟨rfl, u, rfl, hu⟩
    exact ⟨rfl, S.sheet h hu (longer_rows ..) (closed_rows f (S.closed h.book.2.2.1) l) (by rw [(size_rows ..).1] at k; omega)⟩

end Refine.SeedEngineFirm.Proof.Sheet
