import Refine.Freshet.Proof.Prepare.Deal
import Refine.Freshet.Proof.Prepare.Spares
/-! # Reads of what a party holds -/
noncomputable section
namespace Refine.Freshet.Prepare.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (Within modQ Words)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings vget sget vempty zref zmut znew vext aext dext
  vto vfrom vrange srange vpush vfill vmut flatMap_range_get nats_get fq_get fq_length fq_cut fq_drop fq_take q_val)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen lagrange points numbers blend addVals)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

theorem branch_ok {T E : Type} (a : T) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok a : core.result.Result T E) =
    ok (.Continue a) := rfl
theorem branch_err {T E : Type} (k : E) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err k : core.result.Result T E) =
    ok (.Break (.Err k)) := rfl
theorem residual_err {T E : Type} (k : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame E) (.Err k) = ok (.Err k) := Refine.Nilas.residual_eq T k
theorem except_ok {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem numbers_bytes (l : List U8) : numbers (bytes l) = nats l := Refine.Nilas.map_val_bytes l
theorem all_get {l : List ℕ} {p : ℕ → Prop} : (∀ k < l.length, p l[k]!) ↔ ∀ i ∈ l, p i :=
  ⟨fun c i hi => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi; rw [← getElem!_pos l k hk]; exact c k hk,
    fun c k hk => c _ (by rw [getElem!_pos l k hk]; exact List.getElem_mem hk)⟩
theorem nats_mem {ty : UScalarTy} (l : List (UScalar ty)) {j : ℕ} (h : j < l.length) : (l[j]!).val ∈ nats l := by
  rw [getElem!_pos l j h]; exact List.mem_map_of_mem (List.getElem_mem h)
theorem flat_succ {α : Type} (F : ℕ → List α) (j : ℕ) : (List.range (j + 1)).flatMap F = (List.range j).flatMap F ++ F j := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem flat_nats {ty : UScalarTy} {α : Type} (l : List (UScalar ty)) (F : ℕ → List α) :
    (List.range l.length).flatMap (fun k => F (l[k]!).val) = (nats l).flatMap F := by
  rw [← flatMap_range_get (nats l), nats_length]
  simp only [nats_get]
theorem nodup_length {n : ℕ} {S : List ℕ} (h : S.Nodup) (h' : S ⊆ List.range' 1 n) : S.length ≤ n := by
  simpa using (List.subperm_of_subset h h').length_le
theorem rising_sub {S : List ℕ} (h : g.s.Rising S) : S ⊆ g.s.parties := fun p hp => mem_parties.2 (h.2 p hp)
theorem rising_nodup {S : List ℕ} (h : g.s.Rising S) : S.Nodup := h.1.imp Nat.ne_of_lt
theorem rising_length {S : List ℕ} (h : g.s.Rising S) : S.length ≤ g.s.n := nodup_length (rising_nodup h) (rising_sub h)
theorem rising_take {S : List ℕ} (h : g.s.Rising S) (t : ℕ) : g.s.Rising (S.take t) :=
  ⟨h.1.sublist (List.take_sublist _ _), fun p hp => h.2 p (List.mem_of_mem_take hp)⟩
theorem rows_get (l : List (alloc.vec.Vec U32)) (i : ℕ) : (rowsOf l)[i]! = fq (l[i]!).val := by
  by_cases h : i < l.length
  · simp [rowsOf, h]
  · simp [rowsOf, h]; rfl
theorem red_get {l : List (alloc.vec.Vec U32)} (h : AllRed l) (i : ℕ) : Red (l[i]!).val := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact Refine.RangeKeys.Red.nil
instance : Inhabited lot.Sorted := ⟨⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩
theorem sorted_get (l : List lot.Sorted) {i : ℕ} (h : i < l.length) : (l.map sortedOf)[i]! = sortedOf l[i]! := by simp [h]
theorem vget' {T : Type} [Inhabited T] (v : alloc.vec.Vec T) {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < v.val.length) :
    v.index_usize i = ok v.val[k]! := by
  refine Refine.RangeKeys.eq_ok ?_
  step as ⟨x, hx⟩
  subst hi
  rw [hx, getElem!_pos v.val i.val h]
/-- The place of a party in a list with one entry for each party. -/
theorem less8 (i : U8) (h : 1 ≤ i.val) :
    ∃ j : Usize, (UScalar.cast .Usize i - 1#usize : Result Usize) = ok j ∧ j.val = i.val - 1 :=
  Refine.RangeKeys.less _ (by simp; omega)
theorem view_eq : shape.VIEW = ok 36#usize := by
  refine Refine.RangeKeys.eq_ok ?_
  unfold shape.VIEW
  have := locks_len
  step as ⟨r, hr⟩
  exact UScalar.eq_of_val_eq (by rw [hr, this]; rfl)
/-- The test on the group, in the terms of the specification. -/
theorem session_on (h : GroupIs grp g) (fit : g.m.Fit g.s) (x : party.Session) : x.on grp ⦃ r =>
    Gives id id (fun _ => bytes x.group.val = g.mark) r ((sessionOf x).on g) ⦄ := by
  refine spec_mono (on_spec h fit x) fun r hr => ?_
  subst hr
  by_cases c : bytes x.group.val = g.mark
  · rw [if_pos c]; exact ⟨if_pos c, c⟩
  · rw [if_neg c]; exact if_neg c

variable {h : party.Held} {s : Session}
theorem held_lengths (hh : (heldOf h).Ok g s) : h.low.val.val.length = g.s.n ∧ h.high.val.val.length = g.s.n ∧
    h.digests.val.length = g.s.n ∧ h.headers.val.length = g.s.n ∧ h.sieves.val.val.length = g.s.n ∧
    h.links.out.val.length = g.s.n := by
  obtain ⟨a, b, c, d, e, f, -⟩ := hh
  simpa [heldOf, rowsOf, owned, arrays, linksOf] using And.intro a (And.intro b (And.intro c (And.intro d (And.intro e f.2.1))))
/-- The points of a dealer that passed have their lengths. -/
theorem held_at (hh : (heldOf h).Ok g s) {i : ℕ} (hi : (heldOf h).low[i]! ≠ []) :
    (h.low.val.val[i]!).val.length = s.shape.low g ∧ (h.high.val.val[i]!).val.length = s.shape.high g := by
  obtain ⟨a, b, -⟩ := hh.2.2.2.2.2.2.2 i hi
  rw [show (heldOf h).low = rowsOf h.low.val.val from rfl, rows_get, fq_length] at a
  rw [show (heldOf h).high = rowsOf h.high.val.val from rfl, rows_get, fq_length] at b
  exact ⟨a, b⟩
/-- All sorted lots are lots of the shape. -/
theorem spare_lt {t : Sorted} (ht : t.Ok g sh) {a : ℕ} (ha : a ∈ t.spare) : a < sh.lots g := by
  rw [← List.take_append_drop (sh.keys * sh.spareKeys) t.spare, List.mem_append] at ha
  rcases ha with c | c
  · have := ht.2.2.2.2.1 a c; unfold Shape.lots; omega
  · exact (ht.2.2.2.2.2 a (List.mem_append_left _ c)).2

end Refine.Freshet.Prepare.Decide
