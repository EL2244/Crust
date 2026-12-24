import NistP.Small.Aeneas.Glue.Base
import NistP.Small.Aeneas.Glue.Items
import NistP.Small.Tables
/-! # A call of a program, by the items of its run -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

open Dump

def In (K : Kit C) (m : machine.Memory) (ι : ℕ → List ℕ) : Item → Prop
  | .number i => ι (10 + i) = [slotOf m (17 + i)]
  | .element e c h => El K m c e ((ι h).headD 0 : ℕ)
  | .fixed e n => El K m (if n = 0 then K.D.zeros else 0) e n
  | .digits _ => True
  | .point j => ι (16 + j) = [slotOf m (25 + j)]
  | .work j => ι (44 + j) = [slotOf m (21 + j)]

def Out (K : Kit C) (m : machine.Memory) : List Item → List (List ℕ) → Prop
  | [], v => v = []
  | .number i :: l, v => ∃ r, v = [slotOf m (17 + i)] :: r ∧ Out K m l r
  | .element e c _ :: l, v => ∃ u r, v = [u.val] :: r ∧ El K m c e u ∧ Out K m l r
  | .fixed e n :: l, v => ∃ u r, v = [u.val] :: r ∧ El K m (if n = 0 then K.D.zeros else 0) e u ∧ Out K m l r
  | .point j :: l, v => ∃ r, v = [slotOf m (25 + j)] :: r ∧ Out K m l r
  | .work j :: l, v => ∃ r, v = [slotOf m (21 + j)] :: r ∧ Out K m l r
  | .digits n :: l, v => ∃ r, v = (List.range n).map (fun j => [dig m j]) ++ r ∧ Out K m l r

/-- Curve::call is the run of a program that begins with program j of the dump, and then COLD is cleared. -/
theorem call_eq' {c : curve.Curve L} (r : Ready K c) {j : Usize} (hj : j.val < 21) (ne : K.D.programs.getD j.val [] ≠ []) : ∃ prog : Slice U64, K.D.programs.getD j.val [] <+: nl prog.val ∧
    ∀ m tb i out Q, (system.Field.run K.f prog m tb i out ⦃ y => Q (y.1, cool y.2.1, y.2.2) ⦄) → curve.Curve.call c j m tb i out ⦃ Q ⦄ := by
  have p := r.programs.1 j.val hj
  have lt : (c.start.val[j.val]!).val < c.programs.length := by
    have := p.length_le; have := List.length_pos_iff.2 ne; simp [nl] at *; omega
  have : (do let i ← Array.index_usize c.start j
             let q ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U64) c.programs { start := i }
             let n ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize q.len 256#usize
             let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) q { «end» := n }
             system.prefetch s
             ok q) ⦃ q => q.val = c.programs.val.drop (c.start.val[j.val]!).val ⦄ := by
    have e := getElem!_pos c.start.val j.val (by scalar_tac)
    step*
  obtain ⟨q, hq, e⟩ := spec_imp_exists this
  refine ⟨q, by simpa [nl, e] using p, fun m tb i out Q h => ?_⟩
  have hq := fun k : Slice U64 → Result (Bool × machine.Memory × Slice U8) => congrArg (· >>= k) hq
  simp only [bind_assoc, bind_tc_ok] at hq
  unfold curve.Curve.call
  rw [hq, r.params.field]
  refine spec_bind h fun ⟨b, m1, o⟩ y => ?_
  have l1 := m1.property
  step as ⟨u, hu⟩; step as ⟨j, hj⟩; step as ⟨w, hw⟩; step as ⟨z, hz⟩; step as ⟨a, hk⟩
  obtain rfl : j = 119#usize := UScalar.eq_of_val_eq hj
  have e : a = cool m1 := by rw [hk, cool, UScalar.eq_of_val_eq hz, hw, hu, getElem!_pos m1.val 119 (by simp)]; unfold machine.COLD; rfl
  exact e ▸ y

theorem call_eq (f : Fine K) {c : curve.Curve L} (r : Ready K c) {j : Usize} (hj : j.val < 15) : ∃ prog : Slice U64, K.D.programs.getD j.val [] <+: nl prog.val ∧
    ∀ m tb i out Q, (system.Field.run K.f prog m tb i out ⦃ y => Q (y.1, cool y.2.1, y.2.2) ⦄) → curve.Curve.call c j m tb i out ⦃ Q ⦄ :=
  call_eq' r (by omega) (by have := f.base; simp only [fineBase, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne] at this; exact this.1.1 _ hj)

theorem cells_ge (D : Dump) (x : Item) : ∀ c ∈ D.cells x, 170 ≤ c := fun c hc => by
  cases x <;> simp only [cells, number9, slot, t0, digitsAt, List.mem_range'_1] at hc
  case element | fixed => exact le_trans (by decide) (element_ge _ _ c hc)
  all_goals omega
theorem cool_same (m) (l : List Item) : Same (l.flatMap K.D.cells) m (cool m) := fun c hc => by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hc
  exact cool_at _ (by have := cells_ge _ _ _ hx; omega)

theorem out_of (m : machine.Memory) : ∀ (l : List Item) (pre : List W) {pos v}, pre.length = pos →
    Sh K.X (pre ++ words (wl m.val) (l.flatMap K.D.cells)) ((K.D.places pos l).flatMap fun
      | (.number _, l) | (.point _, l) | (.work _, l) => [.data 0 l] | (.element _ w _, l) => [.elem w l] | (.fixed _ n, l) => [.elem (if n = 0 then K.D.zeros else 0) l]
      | (.digits n, l) => (List.range n).map fun j => .bits (l.getD (j / 4) 0) (16 * (j % 4)) 15) v → Out K m l v
  | [], _, _, _, _, h => by cases h; rfl
  | x :: l, pre, _, v, rfl, h => by
    have e := (placed (D := K.D) (wl m.val) (x :: l) pre [] rfl _ List.mem_cons_self).2
    rw [List.append_nil] at e
    obtain ⟨s, t, rfl, hs, ht⟩ := Sh.split (by simpa only [places, List.flatMap_cons] using h)
    have ih := out_of m l (pre ++ words (wl m.val) (K.D.cells x)) (pos := pre.length + (K.D.cells x).length) (by simp [words]) (by simpa only [words_append, List.append_assoc] using ht)
    simp only [List.flatMap_cons] at e
    cases x with
    | number i | point i | work i => obtain _ | ⟨⟨u, x⟩, _ | _⟩ := hs; exact ⟨t, congrArg (· :: t) ((show _ = [number _] from x).trans (by rw [e]; rfl)), ih⟩
    | element i w _ => obtain _ | ⟨⟨u, x, y⟩, _ | _⟩ := hs; exact ⟨u, t, congrArg (· :: t) y, by rwa [e] at x, ih⟩
    | fixed i _ => obtain _ | ⟨⟨u, x, y⟩, _ | _⟩ := hs; exact ⟨u, t, congrArg (· :: t) y, by rwa [e] at x, ih⟩
    | digits n =>
      refine ⟨t, congrArg (· ++ t) (hs.map fun j hj u d x => ?_), ih⟩
      have lt : j / 4 < (n + 3) / 4 := by have := List.mem_range.1 hj; omega
      have := congrArg (·.getD (j / 4) 0) e
      simp only [words, cells, List.length_range', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' lt, Option.map_some, Option.getD_some] at this
      simp only [Arg.Holds, words, cells, List.length_range', List.getD_eq_getElem?_getD, List.getElem?_range' lt, Option.getD_some] at x
      rw [x, this, dig, wl, List.getElem?_map, Nat.one_mul, List.getElem!_eq_getElem?_getD]
      rw [show digitsAt = 250 from rfl]; cases m.val[250 + j / 4]? <;> rfl

theorem tables_given (g : K.Good) (f : Fine K) {k} (hk : k ∈ [1, 2, 3]) {Z P t} {tb : List U64} {ι} (s : Begun Z (K.D.comb k).shape P t) (h : Tabled C K.D K.X K.split k tb t)
    (d : Describes ((K.D.comb k).at'.length - 1) ι t) (pre rest : List W) {pos} (e : pre.length = pos) :
    ∀ x ∈ K.D.tablesGiven pos (K.D.comb k), x.Holds K.X ι (pre ++ (wl tb).take (Seam.words K.D k) ++ rest) := by
  refine tablesGiven_holds fun m hm j hj => ?_
  have := f.base
  simp only [fineBase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := (this.2 k (List.mem_cons_of_mem _ hk)).2 m hm
  have z3 := z3.resolve_left (by simp at hk; omega) j (by simp; omega)
  have l : (t.getD m []).length ≤ Seam.size K.D k m ∧ ∀ e < (t.getD m []).length, (m, e, j) ∈ Seam.places K.D k := by
    rw [f.tables (by simp at hk; omega)] at hm
    by_cases c : m < (K.D.comb k).shape.count
    · rw [(s.1 m c).1, ← z2.resolve_left c.ne]; exact ⟨le_rfl, fun e he => Seam.mem_places c he hj⟩
    · obtain ⟨rfl, n⟩ : m = (K.D.comb k).shape.count ∧ ¬ (k = 2 ∨ (K.D.comb k).shape.join ≠ 0) := by split at hm <;> [omega; exact ⟨by omega, ‹_›⟩]
      rw [s.2.1]; exact ⟨z0, fun e he => Nat.lt_one_iff.1 he ▸ Seam.mem_start (not_or.1 n).1 (not_not.1 (not_or.1 n).2) hj⟩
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

/-- The words tb are the tables of comb k as the inputs have them. -/
def Given (K : Kit C) (ι : ℕ → List ℕ) (k : ℕ) (tb : List U64) : Prop := Seam.words K.D k ≤ tb.length ∧
  ∀ (pre rest : List W) pos, pre.length = pos → ∀ x ∈ K.D.tablesGiven pos (K.D.comb k), x.Holds K.X ι (pre ++ (wl tb).take (Seam.words K.D k) ++ rest)

theorem run_items {run} {i} (R : Runs C K.D K.X run K.free i) {bef aft cmb n0 n1 no sec pr} {kp : List Item}
    (e : K.D.run i = { K.D.make i bef aft cmb n0 n1 no sec with keeps := kp.flatMap K.D.cells, prog := pr }) {prog : Slice U64} (hp : pr <+: nl prog.val)
    {m u₀} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free u₀) (hb : ∀ x ∈ bef, In K m ι x) (ht : ∀ k ∈ cmb, Given K ι k tb.val)
    (h0 : n0 = 0 ∨ a.length = n0 ∧ ι 0 = values (bl a.val)) (h1 : n1 = 0 ∨ b.length = n1 ∧ ι 1 = values (bl b.val)) (ho : out.length = no)
    (hm : Meets C K.D.consts ι i ∨ i = 3) (hu : u₀ ∈ K.D.highs i) (ha : cmb = none → i ∈ [0, 2, 15] → K.D.ahead ≤ tb.length)
    (cl : machine.Memory → machine.Memory) (cs : ∀ m (l : List Item), Same (l.flatMap K.D.cells) m (cl m)) (cc : ∀ m, Constant K.D m K.free u₀ → Constant K.D (cl m) K.free u₀) :
    run prog m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Same (kp.flatMap K.D.cells) m (cl y.2.1) ∧ (sec = false → Constant K.D (cl y.2.1) K.free u₀) ∧
      (Meets C K.D.consts ι i → ∃ v, Out K (cl y.2.1) aft v ∧ Says C K.D.consts ι i (st y.1 :: shown (bl y.2.2.val) ++ v)) ∧
      (i = 3 → ∀ u v, ι 0 = values u → ι 1 = values v → u.length = C.bytes → v.length = C.bytes → ¬ (InRange C u ∧ InRange C v) → y.1 = false) ⦄ := by
  have tl : (K.D.run i).tables ≤ tb.length := by
    rw [e]; cases cmb with
    | none => show (if _ then _ else _) ≤ _; split; exacts [ha rfl ‹_›, Nat.zero_le _]
    | some k => exact (ht k rfl).1
  refine spec_mono (R u₀ hu prog m tb a b out ι ⟨by rw [e]; exact hp, hc, tl, by rw [e]; show n0 ≤ _; omega, by rw [e]; show n1 ≤ _; omega, by rw [e]; exact ho⟩ ?_ hm) ?_
  · rw [e] at tl ⊢
    simp only [make, argsOf, List.forall_mem_append, Run.in1At, Run.in0At, Run.tableAt] at tl ⊢
    refine ⟨⟨⟨List.forall_mem_flatMap.2 fun x hx => ?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨h, w⟩ := placed (wl m.val) bef [] _ rfl x hx
      have h := hb _ h
      rw [List.nil_append] at w
      obtain ⟨x, l⟩ := x
      cases x <;> simp only [List.forall_mem_singleton, Given.Holds, List.append_assoc, List.not_mem_nil, false_imp_iff, implies_true] <;> rw [w] <;> exact h
    · cases cmb with
      | none => simp
      | some k => rw [List.append_assoc]; exact (ht k rfl).2 _ _ _ (words_length ..)
    · exact bytes_given (by simp only [List.length_append, words_length, List.length_take, wl, List.length_map, Nat.min_eq_left tl]) h0
    · rw [← List.append_nil (_ ++ packed b.val n1)]; exact bytes_given (by simp only [List.length_append, words_length, List.length_take, wl, List.length_map, packed_length, Nat.min_eq_left tl]) h1
  · rintro y ⟨l, k, x, s, t⟩
    refine ⟨l, fun c hc => (cs _ _ c hc).trans (k c (by rwa [e])), fun h => cc _ (x (by rw [e]; simp [make, h])), fun h => ?_, t⟩
    obtain ⟨v, sh, sy⟩ := s h
    rw [e] at sh
    obtain ⟨_, v, rfl, h1, h2⟩ := Sh.split (by simpa only [make, resultsOf] using Shows.sh sh)
    rw [← words_same (cs y.2.1 aft)] at h2
    refine ⟨v, out_of _ aft _ (by simp [packed_length]; omega) h2, ?_⟩
    obtain _ | ⟨⟨_, h0⟩, h1⟩ := h1
    obtain rfl : _ = [number _] := h0
    obtain rfl : y.2.2.val.length = no := l.trans ho
    rw [Sh.map h1 (g := fun j => [(y.2.2.val[j]!).val]) fun j hj _ d x => ?_] at sy
    · convert sy using 3
      · cases y.1 <;> rfl
      · exact List.ext_getElem (by simp [shown, bl]) fun j h _ => by simp only [shown, bl, List.length_map] at h; simp [shown, bl, h]
    · have lt := List.mem_range.1 hj
      rw [show d = _ from x, getElem!_pos y.2.2.val j lt, ← packed_byte _ lt]
      exact congrArg (fun w : W => [w.toNat / _ % _]) (getD_mid [_] (packed _ _) _ (by rw [packed_length, cellsOf]; omega))


theorem call_given (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {i} (hi : i < K.D.count) {bef aft cmb n0 n1 no sec} {kp : List Item}
    (e : K.D.run i = { K.D.make i bef aft cmb n0 n1 no sec with keeps := kp.flatMap K.D.cells })
    {j : Usize} (hj : j.val = K.D.place i) {m u₀} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free u₀) (hb : ∀ x ∈ bef, In K m ι x) (ht : ∀ k ∈ cmb, Given K ι k tb.val)
    (h0 : n0 = 0 ∨ a.length = n0 ∧ ι 0 = values (bl a.val)) (h1 : n1 = 0 ∨ b.length = n1 ∧ ι 1 = values (bl b.val)) (ho : out.length = no)
    (hm : Meets C K.D.consts ι i ∨ i = 3) (hu : u₀ ∈ K.D.highs i) (ha : cmb = none → i ∈ [0, 2, 15] → K.D.ahead ≤ tb.length) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Same (kp.flatMap K.D.cells) m y.2.1 ∧ (sec = false → Constant K.D y.2.1 K.free u₀) ∧
      (Meets C K.D.consts ι i → ∃ v, Out K y.2.1 aft v ∧ Says C K.D.consts ι i (st y.1 :: shown (bl y.2.2.val) ++ v)) ∧
      (i = 3 → ∀ u v, ι 0 = values u → ι 1 = values v → u.length = C.bytes → v.length = C.bytes → ¬ (InRange C u ∧ InRange C v) → y.1 = false) ⦄ := by
  have i19 : i < 19 ∧ (K.D.has 6 → i < 18) := by unfold Dump.count at hi; split_ifs at hi <;> simp_all <;> omega
  have pe : (K.D.run i).prog = K.D.programs.getD j.val [] := by rw [e, hj]; exact if_pos (by omega)
  have ne : (K.D.run i).prog ≠ [] := by have := f.base; simp only [fineBase, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne] at this; exact this.1.2 _ i19.1
  obtain ⟨prog, hp, q⟩ := call_eq' r (j := j) (by
    have : cNumber i < 21 ∨ cNumber i = 99 := by have := i19.1; interval_cases i <;> decide
    have : j.val < 21 ∨ j.val = 99 := by rw [hj, Dump.place]; split_ifs with _ _ _ _ q <;> first | omega | (have := i19.2 q; omega)
    exact this.resolve_right fun c => ne (by rw [pe, List.getD_eq_default _ _ (f.programs.trans (by omega))])) (pe ▸ ne)
  exact q _ _ _ _ _ (run_items (g.obeys.runs i hi) e (by rw [e] at pe; exact pe ▸ hp) ι hc hb ht h0 h1 ho hm hu ha cool cool_same fun _ x => x.cool f.free.2)

theorem call_items (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {i} (hi : i < K.D.count) {bef aft cmb n0 n1 no sec} {kp : List Item}
    (e : K.D.run i = { K.D.make i bef aft cmb n0 n1 no sec with keeps := kp.flatMap K.D.cells })
    {j : Usize} (hj : j.val = K.D.place i) {m u₀} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free u₀) (hb : ∀ x ∈ bef, In K m ι x)
    (ht : ∀ k ∈ cmb, k ∈ [1, 2, 3] ∧ ∃ Z P t, Begun Z (K.D.comb k).shape P t ∧ Tabled C K.D K.X K.split k tb.val t ∧ Describes ((K.D.comb k).at'.length - 1) ι t)
    (h0 : n0 = 0 ∨ a.length = n0 ∧ ι 0 = values (bl a.val)) (h1 : n1 = 0 ∨ b.length = n1 ∧ ι 1 = values (bl b.val)) (ho : out.length = no)
    (hm : Meets C K.D.consts ι i ∨ i = 3) (hu : u₀ ∈ K.D.highs i := by exact zero_high (by decide))
    (ha : cmb = none → i ∈ [0, 2, 15] → K.D.ahead ≤ tb.length := by simp) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Same (kp.flatMap K.D.cells) m y.2.1 ∧ (sec = false → Constant K.D y.2.1 K.free u₀) ∧
      (Meets C K.D.consts ι i → ∃ v, Out K y.2.1 aft v ∧ Says C K.D.consts ι i (st y.1 :: shown (bl y.2.2.val) ++ v)) ∧
      (i = 3 → ∀ u v, ι 0 = values u → ι 1 = values v → u.length = C.bytes → v.length = C.bytes → ¬ (InRange C u ∧ InRange C v) → y.1 = false) ⦄ :=
  call_given g f r hi e hj ι hc hb (fun k q => let ⟨hk, _, _, _, s, h, d⟩ := ht k q; ⟨h.1, fun _ _ _ => tables_given g f hk s h d _ _⟩) h0 h1 ho hm hu ha

theorem step_of {c : curve.Curve L} {j m tb} {Q : machine.Memory → Prop}
    (h : ∀ a b out : Slice U8, a.val = [] → b.val = [] → out.val = [] → curve.Curve.call c j m tb (a, b) out ⦃ y => Q y.2.1 ⦄) : curve.Curve.step c j m tb ⦃ Q ⦄ := by
  unfold curve.Curve.step
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  exact spec_bind (h _ _ _ rfl rfl rfl) fun ⟨_, _, _⟩ hy => by simpa using hy
theorem run_of {c : curve.Curve L} {j m tb i out} {Q} (h : curve.Curve.call c j m tb i out ⦃ Q ⦄) :
    curve.Curve.run c j m tb i out ⦃ y => ∃ b, status y.1 = st b ∧ y.1 = (if b then .Ok () else .Err ()) ∧ Q (b, y.2) ⦄ := by
  unfold curve.Curve.run
  refine spec_bind h fun y hy => ?_
  obtain ⟨b, m, o⟩ := y
  step*
  exact ⟨b, by cases b <;> simp [*, status, st], by simp [*], hy⟩

end NistP.Small.Aeneas
