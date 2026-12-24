import NistP.Small.Aeneas.Extra.Call
import NistP.Small.Aeneas.Glue.Verify
/-! # A further run, by its items -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump

/-- The tables of the comb, if the run has one, are given. -/
def Handed (K : Kit C) (cmb : Option ℕ) (tb : Slice U64) (ι : ℕ → List ℕ) : Prop := ∀ k ∈ cmb, Seam.words K.D k ≤ tb.length ∧
  ∀ (pre rest : List W) pos, pre.length = pos → ∀ x ∈ K.D.tablesGiven pos (K.D.comb k), x.Holds K.X ι (pre ++ (wl tb.val).take (Seam.words K.D k) ++ rest)

theorem Handed.of (g : K.Good) (f : Fine K) {k} (hk : k ∈ [1, 2, 3]) {Z P t} {tb : Slice U64} {ι} (s : Begun Z (K.D.comb k).shape P t) (h : Tabled C K.D K.X K.split k tb.val t)
    (d : Describes ((K.D.comb k).at'.length - 1) ι t) : Handed K (some k) tb ι := by
  rintro _ ⟨⟩; exact ⟨h.1, fun pre rest _ e => tables_given g f hk s h d pre rest e⟩

/-- tables_given for any tables of the right sizes -/
theorem tables_sized (g : K.Good) (f : Fine K) {k} (hk : k ∈ [1, 2, 3]) {t : List (List (C.F × C.F))} {tb : List U64} {ι}
    (s : ∀ m < (K.D.comb k).at'.length - 1, ∀ j < 2, (t.getD m []).length ≤ Seam.size K.D k m ∧ ∀ e < (t.getD m []).length, (m, e, j) ∈ Seam.places K.D k) (h : Tabled C K.D K.X K.split k tb t)
    (d : Describes ((K.D.comb k).at'.length - 1) ι t) (pre rest : List W) {pos} (e : pre.length = pos) :
    ∀ x ∈ K.D.tablesGiven pos (K.D.comb k), x.Holds K.X ι (pre ++ (wl tb).take (Seam.words K.D k) ++ rest) := by
  refine tablesGiven_holds fun m hm j hj => ?_
  have := f.base
  simp only [fineBase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := (this.2 k (List.mem_cons_of_mem _ hk)).2 m hm
  have z3 := z3.resolve_left (by simp at hk; omega) j (by simp; omega)
  have l := s m hm j hj
  have len : ((wl tb).take (Seam.words K.D k)).length = Seam.words K.D k := by simpa [wl] using h.1
  intro size
  have d := d m hm
  rw [show size = _ from z1.symm, half_shift, words_mid _ _ _ e (by rwa [len]), Format.has, if_neg z0.ne',
    show words (List.take _ _) _ = words (wl tb) _ from List.map_congr_left fun c hc => by simp [List.getD_eq_getElem?_getD, List.getElem?_take, z3 c hc]]
  have r := h.2 m hm
  generalize t.getD m [] = u at l r d ⊢
  have val (f : C.F × C.F → C.F) (e) (he : e < u.length) : (((u.map fun x => (f x).val).getD e 0 : ℕ) : C.F) = f u[e] := by simp [he]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [Nat.add_zero, d.1]
    exact g.lays.halves k hk m 0 _ _ (by simpa using l.2) (by simpa using l.1) fun e he => val (·.1) e (by simpa using he) ▸ (r e _).1
  · rw [show 100 + 2 * m + 1 = 101 + 2 * m by omega, d.2]
    exact g.lays.halves k hk m 1 _ _ (by simpa using l.2) (by simpa using l.1) fun e he => val (·.2) e (by simpa using he) ▸ (r e _).2

/-- What a run without strings gives, before (w = id) or after COLD is cleared. -/
def Gave (K : Kit C) (i : ℕ) (aft kp : List Item) (ι : ℕ → List ℕ) (m : machine.Memory) (b : Bool) (m' : machine.Memory) : Prop :=
  Same (kp.flatMap K.D.cells) m m' ∧ Constant K.D m' K.free ∧ ∃ v, Out K m' aft v ∧ Says C K.D.consts ι i (st b :: v)

theorem Out.same {m m'} : ∀ {l : List Item} {v}, Same (l.flatMap K.D.cells) m m' → Out K m l v → Out K m' l v
  | [], _, _, h => h
  | x :: l, _, s, h => by
    have t : Same (l.flatMap K.D.cells) m m' := fun c hc => s c (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hc)
    have a := s.item (x := x) List.mem_cons_self
    cases x with
    | number i => obtain ⟨r, e, o⟩ := h; exact ⟨r, by rw [show slotOf m' (17 + i) = slotOf m (17 + i) from a.slot fun _ h => h]; exact e, o.same t⟩
    | point i => obtain ⟨r, e, o⟩ := h; exact ⟨r, by rw [show slotOf m' (25 + i) = slotOf m (25 + i) from a.slot fun _ h => h]; exact e, o.same t⟩
    | work i => obtain ⟨r, e, o⟩ := h; exact ⟨r, by rw [show slotOf m' (21 + i) = slotOf m (21 + i) from a.slot fun _ h => h]; exact e, o.same t⟩
    | element e c _ => obtain ⟨u, r, e, x, o⟩ := h; exact ⟨u, r, e, a.el (fun _ h => h) x, o.same t⟩
    | fixed e n => obtain ⟨u, r, e, x, o⟩ := h; exact ⟨u, r, e, a.el (fun _ h => h) x, o.same t⟩
    | digits n =>
      obtain ⟨r, e, o⟩ := h
      refine ⟨r, e.trans (congrArg (· ++ r) (List.map_congr_left fun j hj => ?_)), o.same t⟩
      have := a (250 + j / 4) (by have := List.mem_range.1 hj; simp only [cells, digitsAt, List.mem_range'_1]; omega)
      simp only [dig, List.getElem!_eq_getElem?_getD, this]

theorem Gave.cool (f : Fine K) {i aft kp ι m b m'} (h : Gave K i aft kp ι m b m') : Gave K i aft kp ι m b (cool m') :=
  let ⟨k, c, v, o, s⟩ := h
  ⟨fun x hx => (cool_same _ _ x hx).trans (k x hx), c.cool f.free.2, v, o.same (cool_same _ _), s⟩

theorem bare_items {i} (o : Performs C K.D K.X (system.Field.run K.f) K.free i) {i' bef aft cmb} {kp : List Item}
    (e : K.D.run i = { K.D.make i' bef aft cmb 0 0 0 false with keeps := kp.flatMap K.D.cells }) (z : i' ∉ [0, 2, 15]) {prog : Slice U64} (hp : (K.D.run i).prog <+: nl prog.val)
    {m} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free) (hb : ∀ x ∈ bef, In K m ι x) (ht : Handed K cmb tb ι) (ho : out.length = 0) (hm : Meets C K.D.consts ι i) :
    system.Field.run K.f prog m tb (a, b) out ⦃ y => Gave K i aft kp ι m y.1 y.2.1 ⦄ := by
  have tl : (K.D.run i).tables ≤ tb.length := by
    rw [e]; cases cmb with
    | none => simp [make, z]
    | some k => exact (ht k rfl).1
  refine spec_mono (o prog m tb a b out ι ⟨hp, hc, tl, by rw [e]; exact Nat.zero_le _, by rw [e]; exact Nat.zero_le _, by rw [e]; exact ho⟩ ?_ hm) ?_
  · rw [e] at tl ⊢
    simp only [make, argsOf, List.forall_mem_append, Run.in1At, Run.in0At, Run.tableAt] at tl ⊢
    refine ⟨⟨⟨List.forall_mem_flatMap.2 fun x hx => ?_, ?_⟩, by simp [bytesGiven, cellsOf]⟩, by simp [bytesGiven, cellsOf]⟩
    · obtain ⟨h, w⟩ := placed (wl m.val) bef [] _ rfl x hx
      have h := hb _ h
      rw [List.nil_append] at w
      obtain ⟨x, l⟩ := x
      cases x <;> simp only [List.forall_mem_singleton, Given.Holds, List.append_assoc, List.not_mem_nil, false_imp_iff, implies_true] <;> rw [w] <;> exact h
    · cases cmb with
      | none => simp
      | some k => rw [List.append_assoc]; exact (ht k rfl).2 _ _ _ (words_length ..)
  · rintro y ⟨l, k, x, v, sh, sy⟩
    refine ⟨fun c hc => k c (by rwa [e]), x (by rw [e]; simp [make]), ?_⟩
    rw [e] at sh
    obtain ⟨_, v, rfl, h1, h2⟩ := Sh.split (by simpa only [make, resultsOf] using Shows.sh sh)
    refine ⟨v, out_of _ aft _ (by simp [packed_length]; omega) h2, ?_⟩
    obtain _ | ⟨⟨_, h0⟩, h1⟩ := h1
    obtain rfl : _ = [number _] := h0
    cases h1
    convert sy using 2
    cases y.1 <;> rfl

section
variable (f : Fine K) {i} (o : Performs C K.D K.X (system.Field.run K.f) K.free i) {i' bef aft cmb} {kp : List Item}
  (e : K.D.run i = { K.D.make i' bef aft cmb 0 0 0 false with keeps := kp.flatMap K.D.cells }) (z : i' ∉ [0, 2, 15]) (ne : (K.D.run i).prog ≠ [])
  {j : Usize} {m : machine.Memory} {tb : Slice U64} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free) (hb : ∀ x ∈ bef, In K m ι x) (ht : Handed K cmb tb ι) (hm : Meets C K.D.consts ι i)
include f o e z ne hc hb ht hm

/-- By Extra::step -/
theorem extra_step {x : curve.public.Extra L} (h : Planned K x.plan x.programs) (hj : j.val < 34) (pe : (K.D.run i).prog = K.D.extras.getD j.val []) :
    curve.public.Extra.step x j m tb ⦃ m' => ∃ b, Gave K i aft kp ι m b m' ⦄ := by
  obtain ⟨prog, hp, q⟩ := plan_eq h hj (pe ▸ ne)
  unfold curve.public.Extra.step curve.public.Extra.call
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  exact spec_bind (q _ _ _ _ (fun y => Gave K i aft kp ι m y.1 y.2.1) (spec_mono (bare_items o e z (pe ▸ hp) ι hc hb ht rfl hm) fun _ h => h.cool f)) fun ⟨b, _, _⟩ hy => (spec_ok _).2 ⟨b, hy⟩

/-- By Curve::call -/
theorem curve_call {c : curve.Curve L} (r : Ready K c) (hj : j.val < 21) (pe : (K.D.run i).prog = K.D.programs.getD j.val []) {a b out : Slice U8} (ho : out.length = 0) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Gave K i aft kp ι m y.1 y.2.1 ⦄ := by
  obtain ⟨prog, hp, q⟩ := call_eq' r hj (pe ▸ ne)
  exact q _ _ _ _ _ (spec_mono (bare_items o e z (pe ▸ hp) ι hc hb ht ho hm) fun _ h => h.cool f)
end

end NistP.Small.Aeneas
