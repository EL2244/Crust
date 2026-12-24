import Refine.MoulinCore.Proof.Field.WeighSpec
import Refine.MoulinMajority.Proof.Channel.Base
import Refine.MoulinMajority.Proof.Coordinator.Take
open Common Refine.Moulin.Plan MoulinMajority
/-! # The points in the first field, by rows and by columns -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G} {g : group.Group} {c : wire.Field} {f : MoulinMajority.Field G} {j : Party G}
  {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} {n : ℕ} {w : Party G → Vals}

theorem span_one (x : Bool × ℕ) : Form.span [x] = span x := by simp [Form.span]
theorem cut_unpack : ∀ (F : Form) (d : Bytes), F.length ≤ 1 → cut (Form.span F) (MoulinMajority.unpack F d) = MoulinMajority.unpack F d
  | [], _, _ => funext fun _ => by simp [cut, MoulinMajority.unpack]
  | [(b, n)], _, _ => funext fun k => by cases b <;> by_cases c : k < n <;> simp [cut, MoulinMajority.unpack, cat, Form.span, span, c]
/-- The cuts hold one row of values for each party. -/
def RowsIn (cuts : List wire.Cut) (ls : List (Party G)) (y : Party G → Bytes) : Prop :=
  List.Forall₂ (fun c j => wire.Cut.at c 0#usize ⦃ r => bytes r.val = y j ⦄) cuts ls
theorem rows_spec (S : Side L b) (hw : Usize.max = 2 ^ 64 - 1) {cuts : Slice wire.Cut} {ls : List (Party G)} {y : Party G → Bytes}
    (hc : RowsIn cuts.val ls y) (hl : ls.length ≤ 128) (hn : n < 2 ^ 24) (hy : ∀ j ∈ ls, (y j).length = Form.size [(b, n)]) :
    coordinator.rows I cuts ⦃ r => Goods L r.val ∧ r.val.map L.val = rowsL b ls n fun j => MoulinMajority.unpack [(b, n)] (y j) ⦄ := by
  unfold coordinator.rows coordinator.rows_loop
  have len := hc.length_eq
  refine index_loop _ (fun p (r : alloc.vec.Vec F) => Goods L r.val ∧ r.val.map L.val = rowsL b (ls.take p) n fun j => MoulinMajority.unpack [(b, n)] (y j))
    _ _ _ _ (by simp) ⟨by simp [Goods], rfl⟩ ?_ ?_
  · rintro p it it' r hp e ⟨J1, J2⟩
    have hp : p.val < ls.length := by simpa [len] using hp
    simp only [coordinator.rows_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    subst ex
    refine spec_bind ((List.forall₂_iff_get.1 hc).2 p.val (by omega) hp) fun s hs => ?_
    simp only [List.get_eq_getElem] at hs
    have ls' : s.val.length = Form.size [(b, n)] := by rw [← bytes_length, hs]; exact hy _ (List.getElem_mem _)
    have sz := size_le_six [(b, n)]
    have lr : r.val.length = n * p.val := by
      have := congrArg List.length J2; rwa [List.length_map, rowsL_length, List.length_take, Nat.min_eq_left hp.le] at this
    have : n * p.val ≤ 2 ^ 24 * 128 := Nat.mul_le_mul hn.le (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sz
    refine spec_bind (S.into_spec s ls' r (by omega) (by omega)) fun r' ⟨u, eu, hu⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [eu]; exact fun a ha => (List.mem_append.1 ha).elim (J1 a) ((holdsIn_iff.1 hu).1 a)
    · rw [eu, List.map_append, J2, (holdsIn_iff.1 hu).2, List.take_succ_eq_append_getElem hp, hs]
      simp only [rowsL, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' r e J
    simp only [coordinator.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [len])] at J⟩
theorem column_spec (hw : Usize.max = 2 ^ 64 - 1) {rows : Slice F} {ls : List (Party G)} (hg : Goods L rows.val)
    (hr : rows.val.map L.val = rowsL b ls n w) (hl : ls.length ≤ 128) (hn : n < 2 ^ 24) {parties k : Usize} (hp : parties.val = ls.length)
    (hk : k.val < n) : coordinator.column I rows parties k ⦃ v => Goods L v.val ∧ v.val.map L.val = ls.map fun j => half b (w j k.val) ⦄ := by
  unfold coordinator.column coordinator.column_loop
  have lr : rows.val.length = n * ls.length := by rw [← List.length_map L.val, hr, rowsL_length]
  refine index_loop _ (fun p (v : alloc.vec.Vec F) => Goods L v.val ∧ v.val.map L.val = (ls.take p).map fun j => half b (w j k.val))
    _ _ _ _ (by simp) ⟨by simp [Goods, alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro p it it' v hp' e ⟨J1, J2⟩
    rw [hp] at hp'
    have lv : v.val.length = p.val := by simpa [hp'.le] using congrArg List.length J2
    have b1 : n * (p.val + 1) ≤ n * ls.length := Nat.mul_le_mul_left _ hp'
    have b2 : n * ls.length ≤ 2 ^ 24 * 128 := Nat.mul_le_mul hn.le hl
    rw [Nat.mul_succ] at b1
    simp only [coordinator.column_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    have e1 : i1.val = n := by rw [e1, hp]; simp only [Slice.len_val, Slice.length, lr]; exact Nat.mul_div_cancel _ (by omega)
    refine spec_bind (Usize.mul_spec (x := i1) (y := p) (by rw [e1]; omega)) fun i2 e2 => ?_
    rw [e1] at e2
    step as ⟨i3, e3⟩
    step as ⟨x, ex⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [ev]; exact fun a ha => (List.mem_append.1 ha).elim (J1 a) fun h => by rw [List.mem_singleton.1 h, ex]; exact hg _ (List.getElem_mem _)
    · rw [ev, List.map_append, J2, List.take_succ_eq_append_getElem hp', List.map_append, List.map_singleton, List.map_singleton,
        ← rowsL_getD ls hp' hk, ← hr, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ex]
      simp [e3, e2]
  · rintro it it' v e J
    simp only [coordinator.column_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le hp.ge] at J⟩
/-- The column c lies in the half b and holds the numbers u. -/
def ColIs (b : Bool) (c : decode.Column) (u : List ℕ) : Prop := match c with
  | .P v => b = false ∧ nats v.val = u | .Q v => b = true ∧ nats v.val = u
/-- One turn of the loop that gathers the columns. -/
def columnsBody (I : field.Scalar F) (mk : alloc.vec.Vec F → decode.Column) (cuts : Slice wire.Cut) (rows : alloc.vec.Vec F)
    (it : core.ops.range.Range Usize) (out : alloc.vec.Vec decode.Column) :
    Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec decode.Column) (alloc.vec.Vec decode.Column)) := do
  let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
  match o with
  | none => ok (done out)
  | some k =>
    let v ← coordinator.column I rows.deref cuts.len k
    let out' ← out.push (mk v)
    ok (cont (it', out'))
theorem columns_spec (hw : Usize.max = 2 ^ 64 - 1) {mk : alloc.vec.Vec F → decode.Column}
    (hm : ∀ v, Goods L v.val → ColIs b (mk v) (v.val.map fun a => (L.val a).val)) {cuts : Slice wire.Cut} {rows : alloc.vec.Vec F}
    {ls : List (Party G)} (hg : Goods L rows.val) (hr : rows.val.map L.val = rowsL b ls n w) (hl : ls.length ≤ 128) (hn : n < 2 ^ 24)
    (hp : cuts.val.length = ls.length) {k : Usize} (hk : k.val = n) :
    loop (fun (it, out) => columnsBody I mk cuts rows it out) (⟨0#usize, k⟩, alloc.vec.Vec.new _) ⦃ r =>
      List.Forall₂ (fun c k => ColIs b c (ls.map fun j => (half b (w j k)).val)) r.val (List.range n) ⦄ := by
  refine index_loop _ (fun p (r : alloc.vec.Vec decode.Column) =>
    List.Forall₂ (fun c k => ColIs b c (ls.map fun j => (half b (w j k)).val)) r.val (List.range p)) _ _ _ _ (by simp) .nil ?_ ?_
  · intro p it it' r hp' e J
    have lr : r.val.length = p.val := by simpa using J.length_eq
    simp only [columnsBody, e, bind_tc_ok]
    refine spec_bind (column_spec (L := L) (w := w) hw (rows := rows.deref) (by rwa [deref_val]) (by rwa [deref_val]) hl hn (by simpa using hp) (hk ▸ hp'))
      fun v ⟨h1, h2⟩ => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er, List.range_succ]
    refine List.rel_append J (.cons ?_ .nil)
    have := hm v h1
    rwa [show (v.val.map fun a => (L.val a).val) = (v.val.map L.val).map ZMod.val by simp, h2, List.map_map] at this
  · intro it it' r e J
    simp only [columnsBody, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ J⟩
theorem col_p (v : alloc.vec.Vec field.Fp) (h : Goods fpLaws v.val) : ColIs false (.P v) (v.val.map fun a => (fpLaws.val a).val) :=
  ⟨rfl, List.map_congr_left fun a ha => (ZMod.val_natCast_of_lt (h a ha)).symm⟩
theorem col_q (v : alloc.vec.Vec field.Fq) (h : Goods fqLaws v.val) : ColIs true (.Q v) (v.val.map fun a => (fqLaws.val a).val) :=
  ⟨rfl, List.map_congr_left fun a ha => (ZMod.val_natCast_of_lt (h a ha)).symm⟩

/-- Findings that name parties alone. -/
theorem tells_names (hg : GroupIs g t) {y : select.Findings} {names : List (Party G)} (e : nats y.cheaters.val = names.map G.point)
    (h : names ⊆ t.partyList) (h1 : y.disputes.val = []) (h2 : y.silent.val = []) (h3 : y.misfit = none) : Tells t y { blamed := names } :=
  fun _ R => ⟨_, hg.old, parties_of R e fun _ a => hg.sound.task.1 (mem_olds.1 (h a)), by simp [h1, Plan.pairsOf],
    by simp [h2, Plan.partiesOf, Indexed], by rw [h3]; trivial⟩
/-- Findings that hold the columns of points that do not fit. -/
theorem tells_misfit (hg : GroupIs g t) {y : select.Findings} {cols : alloc.vec.Vec decode.Column} (h0 : y.cheaters.val = [])
    (h1 : y.disputes.val = []) (h2 : y.silent.val = []) (h3 : y.misfit = some ⟨g.old, g.f, cols⟩)
    (hc : List.Forall₂ (fun c k => ColIs b c (t.partyList.map fun j => (half b (w j k)).val)) cols.val (List.range n))
    (hw : ∀ j, cut (span (b, n)) (w j) = w j) : Tells t y { misfit := w } := by
  intro at' R
  have s := hg.sound
  have home : ∀ j ∈ t.partyList, j ∈ G.members t.committee := fun j a => s.task.1 (mem_olds.1 a)
  obtain ⟨e1, e2⟩ := parties_of R hg.old home
  have lc : cols.val.length = n := by simpa using hc.length_eq
  have lo := hg.old_length
  have col (k) (hk : k < cols.val.length) : ColIs b cols.val[k] (t.partyList.map fun j => (half b (w j k)).val) := by
    simpa using (List.forall₂_iff_get.1 hc).2 k hk (by simpa [lc] using hk)
  refine ⟨_, hg.old, by simp [h0, Plan.partiesOf, Indexed], by simp [h1, Plan.pairsOf], by simp [h2, Plan.partiesOf, Indexed], ?_⟩
  rw [h3]
  refine ⟨rfl, ⟨?_, e2, hg.f, fun c hc' => ?_⟩, id, strictMono_id, fun k hk => ⟨0, fun p hp => ?_⟩, fun k hk => ?_⟩
  · show (0 :: nats g.old.val).Pairwise (· < ·)
    rw [hg.old, List.pairwise_cons, List.pairwise_map]
    refine ⟨fun a ha => ?_, ((t.parties.sortedLT_sort).pairwise).imp_of_mem fun a b c => (s.setup.2 t.committee).1 (home _ a) (home _ b) c⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact (point_le s.setup j).1
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc'
    have := col k hk
    revert this
    cases cols.val[k] <;> rintro ⟨rfl, e⟩ <;> refine ⟨by simpa [nats, lo] using congrArg List.length e, fun a ha => ?_⟩ <;>
      obtain ⟨j, -, ej⟩ := List.mem_map.1 (e ▸ show a.val ∈ nats _ from List.mem_map_of_mem ha) <;> rw [← ej] <;> exact ZMod.val_lt _
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (hg.old ▸ hp : p ∈ t.partyList.map G.point)
    have ix : (Plan.nums g.old.val).idxOf (G.point j) = t.partyList.idxOf j := by
      rw [show Plan.nums g.old.val = t.partyList.map G.point from hg.old]
      have hi := List.idxOf_lt_length_of_mem hj
      conv_lhs => rw [← List.getElem_idxOf hi, ← List.getElem_map G.point (h := by simpa using hi)]
      exact List.Nodup.idxOf_getElem ((sort_nodup _ _).map_on fun a ha b hb => point_injOn s.setup _ (home a ha) (home b hb)) _ _
    have at'' (u : Party G → ℕ) : (t.partyList.map u).getD (t.partyList.idxOf j) 0 = u j := by
      rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hj), List.getElem_map, List.getElem_idxOf]
    have := col k hk
    have z := congrFun (hw j) k
    rw [(committee_at R (home j hj)).2, show curve (G.f t.committee) (0 : ℕ → Twin) (G.point j) = 0 by simp [curve], add_zero, id, ← z]
    revert this
    dsimp only
    cases cols.val[k] <;> rintro ⟨rfl, e⟩ <;> simp only [Plan.pointAt, ix] <;> unfold nats at e <;> erw [e, at''] <;>
      simp [cut, span, lc ▸ hk] <;> exact (ZMod.cast_id _ _).symm
  · have hk : n ≤ k := not_lt.1 fun c => hk k (lc ▸ c) rfl
    refine fit_isSome.2 ⟨0, fun j _ => ?_⟩
    rw [← hw j]
    cases b <;> simp [curve, cut, span, hk.not_gt] <;> rfl
end Refine.Moulin.Coordinator
