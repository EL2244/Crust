import Refine.MoulinUnaided.Proof.Program.Opens
import Refine.MoulinUnaided.Proof.Program.Order
/-! # The program's values as the model's formulas

A view V fixes all that a run shows, and the run R lists the same values in the order in which they open. St says how far
a program has come: it has opened the labels ls, and the first heard of them have returned. -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable (k : Kind)
/-- The place of a product, and that of the constant 1. -/
def prodAt (x : Pr) : ℕ := 16384 * (k.cts + ((placing k).pair x).val) + k.address (x.sides k).1 % 16384
def oneOf : ℕ := 16384 * (k.cts + k.pairs.length)
/-- A formula as a function of the base values. -/
def ev : Lin →ₗ[Fp] Val := Lin.lift (fun
  | .cell x => if x.Uses k then cell (k.address x) else 0
  | .prod x => if x.Uses k then cell (prodAt k x) else 0
  | .loose .. => 0) (cell (oneOf k))
def shownOf : List ℕ := (shownSlots k).map fun x => place k (.inr x)
/-- The fresh value that hides what a label shows. -/
def maskOf : Lab → Option Name | .tie m => some (.mask m) | .Δ x => some (k.base (.inl x)) | _ => none

variable (V : View) (R : Run) (p : program.Program)
structure Told : Prop where
  valid : V.k.Valid
  sq : ∀ s, s.Uses V.k → ∃ i, (shownOf V.k)[i]? = some (prodAt V.k (.sign s)) ∧ R.vals i = V.sq s
  sh : ∀ j l, (plan V)[j]? = some l → R.vals ((shownOf V.k).length + j) = V.sh l
  rest : ∀ l, l ∉ plan V → V.sh l = 0
structure St (ls : List Lab) (heard c : ℕ) : Prop where
  good : Good R p
  layout : LayoutIs p.layout V.k.cts V.k.pairs (shownOf V.k)
  opens : opens R p = (shownOf V.k).map cell ++ ls.map fun l => ev V.k (V.told l)
  used : ∀ s, Used p s → ∃ l ∈ ls, ∃ x ∈ maskOf V.k l, V.k.address x = s
  heard : p.values.val.length = (shownOf V.k).length + heard
  size : size p ≤ c
/-- The place among all opened values at which the label after ls opens. -/
def next (ls : List Lab) : ℕ := (shownOf V.k).length + ls.length
/-- The vector denotes the formulas X, one wire denotes x, and the vector lies at the slots of the names x. -/
abbrev Means (ws : program.Wires) (n : ℕ) (X : ℕ → Lin) : Prop := Has R p ws n fun i => ev V.k (X i)
abbrev IsL (w : U32) (x : Lin) : Prop := Is R p w (ev V.k x)
structure Names (ws : program.Wires) (n : ℕ) (x : ℕ → Name) : Prop where
  wires : At p ws n fun i => V.k.address (x i)
  uses : ∀ i < n, (x i).Uses V.k
/-- The vector lies at the free slots from number first on. -/
abbrev FreeAt (ws : program.Wires) (n first : ℕ) : Prop := At p ws n fun t => Nat.nth V.k.Free (first + t)
/-- From p to p' the labels ms open, at the cost d. -/
structure Go (p' : program.Program) (ls ms : List Lab) (heard c d : ℕ) : Prop where
  later : Later R p p'
  st : St V R p' (ls ++ ms) heard (c + d)

variable {V R p} {p' p'' : program.Program} {ls ms ms' : List Lab} {h c d d' n : ℕ} {u v r r' : program.Wires} {X Y : ℕ → Lin}
theorem lift_atom {S : Type} [AddCommGroup S] [Module Fp S] (f : Atom → S) (o : S) (a : Atom) : Lin.lift f o (atom a) = f a := by
  show Finsupp.linearCombination Fp f (Finsupp.single a 1) + (0 : Fp) • o = f a
  simp
theorem lift_one {S : Type} [AddCommGroup S] [Module Fp S] (f : Atom → S) (o : S) : Lin.lift f o 1 = o := by
  show Finsupp.linearCombination Fp f 0 + (1 : Fp) • o = o
  simp
theorem ev_name {k : Kind} {x : Name} (hx : x.Uses k) : ev k (atom (.cell x)) = cell (k.address x) := by
  rw [ev, lift_atom]; exact if_pos hx
theorem ev_cell {k : Kind} {m : Mask} (hx : (Name.mask m).Uses k) : ev k (MoulinUnaided.Layout.cell m) = cell (k.address (.mask m)) :=
  ev_name (x := .mask m) hx
theorem ev_prod {k : Kind} {x : Pr} (hx : x.Uses k) : ev k (prod x) = cell (prodAt k x) := by
  rw [ev, prod, lift_atom]; exact if_pos hx
theorem ev_one (k : Kind) : ev k 1 = cell (oneOf k) := lift_one _ _
theorem map_range_eq {α β : Type} {l : List α} {f : α → β} {g : ℕ → β} (hn : l.length = n)
    (e : ∀ i a, l[i]? = some a → f a = g i) : (List.range n).map g = l.map f := by
  refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact (e i _ (List.getElem?_eq_getElem _)).symm
theorem ties_length (m : ℕ → Mask) : (ties n m).length = n := by simp [ties]
theorem ties_get {m : ℕ → Mask} {i l} (hi : (ties n m)[i]? = some l) : i < n ∧ l = .tie (m i) := by
  have lt : i < n := by simpa [ties] using (List.getElem?_eq_some_iff.1 hi).1
  simp [ties, lt] at hi
  exact ⟨lt, hi.symm⟩
theorem ties_at {m : ℕ → Mask} {i} (hi : i < n) : (ties n m)[i]? = some (.tie (m i)) := by simp [ties, hi]
theorem mem_ties {m : ℕ → Mask} {l} : l ∈ ties n m ↔ ∃ i < n, .tie (m i) = l := by simp [ties]
theorem maskOf_uses {l x} (hl : V.Shows l) (e : maskOf V.k l = some x) : x.Uses V.k := by
  cases l <;> simp only [maskOf, Option.some.injEq, reduceCtorEq] at e <;> subst e
  · exact hl.1
  · have : V.k = .keygen := hl
    rw [this]; exact .inl rfl
theorem maskOf_inj {l l' x} (hl : V.Shows l) (hl' : V.Shows l') (e : maskOf V.k l = some x) (e' : maskOf V.k l' = some x) :
    l = l' := by
  cases l <;> simp only [maskOf, Option.some.injEq, reduceCtorEq] at e <;>
    cases l' <;> simp only [maskOf, Option.some.injEq, reduceCtorEq] at e' <;> subst e
  · cases e'; rfl
  · have : V.k = .keygen := hl'
    rw [this] at e'; cases e'
  · have : V.k = .keygen := hl
    rw [this] at e'; cases e'
  · have : V.k = .keygen := hl
    rw [this] at e'; cases e'; rfl
theorem St.oneAt (s : St V R p ls h c) : oneAt p = oneOf V.k := by
  have := congrArg List.length s.layout.pairs_eq
  simp only [List.length_map] at this
  rw [Prog.oneAt, oneOf, s.layout.cts_eq, this]
theorem St.unit (s : St V R p ls h c) : unit p = ev V.k 1 := by rw [Prog.unit, s.oneAt, ev_one]
theorem St.count (s : St V R p ls h c) : p.count.val = next V ls := by
  rw [← s.good.toFormed.opens_length, s.opens]; simp [next]
theorem St.room (s : St V R p ls h c) (hc : c + d < 2 ^ 31) : Room p d := by have := s.size; unfold Room; omega
theorem St.weaken (s : St V R p ls h c) (hc : c ≤ d) : St V R p ls h d := { s with size := s.size.trans hc }
theorem St.quiet (s : St V R p ls h c) (q : Quiet R p p' d) : Go V R p p' ls [] h c d := by
  refine ⟨q.toLater, q.good, q.layout ▸ s.layout, ?_, fun a ha => ?_, q.same ▸ s.heard, q.size.trans (by have := s.size; omega)⟩
  · rw [q.opens, s.opens]; simp
  · simpa using s.used a ((q.used a ha).resolve_right id)
theorem Go.refl (s : St V R p ls h c) : Go V R p p ls [] h c 0 := ⟨Later.refl R p, by simpa using s⟩
theorem Go.trans (g : Go V R p p' ls ms h c d) (g' : Go V R p' p'' (ls ++ ms) ms' h (c + d) d') :
    Go V R p p'' ls (ms ++ ms') h c (d + d') := ⟨g.later.trans g'.later, by simpa only [List.append_assoc, Nat.add_assoc] using g'.st⟩
theorem Go.weaken (g : Go V R p p' ls ms h c d) (hd : d ≤ d') : Go V R p p' ls ms h c d' := ⟨g.later, g.st.weaken (by omega)⟩
theorem Names.mono {x} (a : Names V p u n x) (l : Later R p p') : Names V p' u n x := ⟨a.wires.mono l, a.uses⟩
/-- Labels of the plan are shown, so their masks are in use. -/
theorem Told.shows (T : Told V R) (hp : ls ++ ms <+: plan V) {l} (hl : l ∈ ms) : V.Shows l := (mem_plan T.valid l).1 (hp.subset (List.mem_append_right _ hl))
theorem Told.value (T : Told V R) (hp : ls ++ ms <+: plan V) {i l} (hi : ms[i]? = some l) : R.vals (next V ls + i) = V.sh l := by
  obtain ⟨t, ht⟩ := hp
  have lt := (List.getElem?_eq_some_iff.1 hi).1
  rw [next, Nat.add_assoc]
  refine T.sh _ _ ?_
  rw [← ht, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left lt, hi]
theorem Told.name_lt (T : Told V R) {x : Name} (hx : x.Uses V.k) : V.k.address x < 16384 * V.k.cts := by have := MoulinUnaided.Proof.Placing.address_lt T.valid hx; omega
theorem Names.means (T : Told V R) (s : St V R p ls h c) {x} (a : Names V p u n x) :
    Means V R p u n (fun i => atom (.cell (x i))) ∧ Rdys p u := by
  have b := a.wires.base s.good.toFormed fun i hi => by
    have := T.name_lt (a.uses i hi); rw [s.oneAt, oneOf]; omega
  exact ⟨b.1.congr fun i hi => (ev_name (a.uses i hi)).symm, b.2⟩
theorem Told.joins (T : Told V R) {x : Pr} (hx : x.Uses V.k) :
    Joins V.k.pairs ((placing V.k).pair x).val (V.k.address (x.sides V.k).1) (V.k.address (x.sides V.k).2) ∧
      Joins V.k.pairs ((placing V.k).pair x).val (V.k.address (x.sides V.k).2) (V.k.address (x.sides V.k).1) ∧
      prodAt V.k x < oneOf V.k := by
  obtain ⟨e, m⟩ := MoulinUnaided.Proof.Placing.sides T.valid hx
  have lt := List.idxOf_lt_length_of_mem m
  have l1 := (MoulinUnaided.Proof.Placing.listed T.valid).1
  have v : ((placing V.k).pair x).val = V.k.pairs.idxOf (V.k.address (x.sides V.k).1 / 16384, V.k.address (x.sides V.k).2 / 16384) :=
    Nat.mod_eq_of_lt (lt.trans_le l1)
  have g : V.k.pairs[((placing V.k).pair x).val]? = some (V.k.address (x.sides V.k).1 / 16384, V.k.address (x.sides V.k).2 / 16384) := by
    rw [v, List.getElem?_eq_getElem lt, List.getElem_idxOf]
  refine ⟨⟨e, .inl g⟩, ⟨e.symm, .inr g⟩, ?_⟩
  unfold prodAt oneOf; omega
/-- Masks whose labels come later in the plan are unused. -/
theorem St.unused (T : Told V R) (s : St V R p ls h c) (hp : ls ++ ms <+: plan V) {x : ℕ → Name} {l : ℕ → Lab}
    (a : Names V p r n x) (hl : ∀ i < n, l i ∈ ms ∧ maskOf V.k (l i) = some (x i)) (inj : ∀ i < n, ∀ j < n, l i = l j → i = j) :
    Unused p r n fun i => V.k.address (x i) := by
  have nd : (ls ++ ms).Nodup := hp.sublist.nodup (plan_nodup T.valid)
  have sh {y} (hy : y ∈ ls) : V.Shows y := (mem_plan T.valid y).1 (hp.subset (List.mem_append_left _ hy))
  refine ⟨a.wires, fun i hi => s.layout.cts_eq ▸ T.name_lt (a.uses i hi), fun i hi hu => ?_, fun i hi j hj e => ?_⟩
  · obtain ⟨y, hy, z, hz, e⟩ := s.used _ hu
    cases MoulinUnaided.Proof.Placing.address_inj T.valid (maskOf_uses (sh hy) hz) (a.uses i hi) e
    cases maskOf_inj (sh hy) (T.shows hp (hl i hi).1) hz (hl i hi).2
    exact List.disjoint_of_nodup_append nd hy (hl i hi).1
  · have e := MoulinUnaided.Proof.Placing.address_inj T.valid (a.uses i hi) (a.uses j hj) e
    exact inj i hi j hj (maskOf_inj (T.shows hp (hl i hi).1) (T.shows hp (hl j hj).1) (hl i hi).2 (e ▸ (hl j hj).2))
/-- A step that opens the formulas of ms under their masks. -/
theorem St.step (s : St V R p ls h c) {m : Set ℕ} (t : Step R p p' d (ms.map fun l => ev V.k (V.told l)) m)
    (hm : ∀ a ∈ m, ∃ l ∈ ms, ∃ x ∈ maskOf V.k l, V.k.address x = a) : Go V R p p' ls ms h c d := by
  refine ⟨t.toLater, t.good, t.layout ▸ s.layout, ?_, fun a ha => ?_, t.same ▸ s.heard, t.size.trans (by have := s.size; omega)⟩
  · rw [t.opens, s.opens]; simp
  · rcases t.used a ha with u | u
    · obtain ⟨y, hy, z⟩ := s.used a u; exact ⟨y, List.mem_append_left _ hy, z⟩
    · obtain ⟨y, hy, z⟩ := hm a u; exact ⟨y, List.mem_append_right _ hy, z⟩

theorem joined (T : Told V R) {x : ℕ → Pr} {a b : ℕ → Name} (use : ∀ i < n, (x i).Uses V.k)
    (hx : ∀ i < n, (x i).sides V.k = (a i, b i) ∨ (x i).sides V.k = (b i, a i)) :
    Joined V.k.cts V.k.pairs n (fun i => V.k.address (a i)) (fun i => V.k.address (b i)) fun i => prodAt V.k (x i) := fun i hi => by
  obtain ⟨j, j', -⟩ := T.joins (use i hi)
  refine ⟨((placing V.k).pair (x i)).val, ?_⟩
  unfold prodAt
  beta_reduce
  rcases hx i hi with e | e <;> rw [e] at j j' ⊢
  · exact ⟨j, rfl⟩
  · exact ⟨j', by rw [j.1]⟩
theorem unused_ties (T : Told V R) (s : St V R p ls h c) {m : ℕ → Mask} (hr : Names V p r n fun i => .mask (m i))
    (hp : ls ++ ties n m <+: plan V) : Unused p r n fun i => V.k.address (.mask (m i)) :=
  s.unused T hp hr (l := fun i => .tie (m i)) (fun i hi => ⟨mem_ties.2 ⟨i, hi, rfl⟩, rfl⟩) fun i hi j hj e =>
    (List.getElem?_inj (by rwa [ties_length]) (hp.sublist.nodup (plan_nodup T.valid)).of_append_right).1
      (by rw [ties_at hi, ties_at hj, e])
theorem step_ties (s : St V R p ls h c) {m : ℕ → Mask} {A : ℕ → Val} (use : ∀ i < n, (Name.mask (m i)).Uses V.k)
    (hA : ∀ i < n, A i = ev V.k (V.tiedTo (m i)))
    (t : Step R p p' d ((List.range n).map fun i => A i - cell (V.k.address (.mask (m i)))) (upTo n fun i => V.k.address (.mask (m i)))) :
    Go V R p p' ls (ties n m) h c d := by
  refine s.step (m := upTo n fun i => V.k.address (.mask (m i))) ?_ ?_
  · rwa [← map_range_eq (g := fun i => A i - cell (V.k.address (.mask (m i)))) (ties_length m) fun i l e => by
      obtain ⟨hi, rfl⟩ := ties_get e
      rw [View.told, map_sub, hA i hi, ev_cell (use i hi)]]
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, mem_ties.2 ⟨i, hi, rfl⟩, _, rfl, rfl⟩

variable [Ext] (T : Told V R) (s : St V R p ls h c)
include T s
/-- Opens values with no mask. -/
theorem show_spec (hv : Means V R p v n X) (rdy : Rdys p v) (hn : ms.length = n) (hp : ls ++ ms <+: plan V)
    (hX : ∀ i l, ms[i]? = some l → V.told l = X i) (hc : c + (n + 1) < 2 ^ 31) :
    p.open v ⦃ y => Go V R p y.2 ls ms h c (n + 1) ∧ y.1.first.val = next V ls ∧ y.1.step.val = 1 ⦄ := by
  refine spec_mono (open_spec s.good hv rdy (s.room hc)) fun y ⟨t, f, o⟩ => ⟨s.step (m := ∅) ?_ (by simp), f ▸ s.count, o⟩
  rwa [← map_range_eq (g := fun i => ev V.k (X i)) hn fun i l e => by rw [hX i l e]]
/-- Opens values under the masks x. -/
theorem masked_spec (hv : Means V R p v n X) (rdy : Rdys p v) {x : ℕ → Name} (hr : Names V p r n x) (hn : ms.length = n)
    (hp : ls ++ ms <+: plan V) (hX : ∀ i l, ms[i]? = some l → V.told l = X i - atom (.cell (x i)) ∧ maskOf V.k l = some (x i))
    (hc : c + (2 * n + 4) < 2 ^ 31) :
    p.open_masked v r ⦃ y => Go V R p y.2 ls ms h c (2 * n + 4) ∧ y.1.first.val = next V ls ∧ y.1.step.val = 1 ⦄ := by
  have get {i} (hi : i < n) : ms[i]? = some (ms.getD i (.o 0)) := by simp [List.getD, List.getElem?_eq_getElem (hn ▸ hi)]
  have nd : ms.Nodup := (hp.sublist.nodup (plan_nodup T.valid)).of_append_right
  have un := s.unused T hp hr (l := fun i => ms.getD i (.o 0)) (fun i hi => ⟨List.mem_of_getElem? (get hi), (hX i _ (get hi)).2⟩)
    fun i hi j hj e => (List.getElem?_inj (hn ▸ hi) nd).1 (by rw [get hi, get hj, e])
  refine spec_mono (open_masked_spec s.good hv rdy un (s.room hc)) fun y ⟨t, f, o⟩ =>
    ⟨s.step (m := upTo n fun i => V.k.address (x i)) ?_ ?_, f ▸ s.count, o⟩
  · rwa [← map_range_eq (g := fun i => ev V.k (X i) - cell (V.k.address (x i))) hn fun i l e => by
      rw [(hX i l e).1, map_sub, ev_name (hr.uses i (hn ▸ (List.getElem?_eq_some_iff.1 e).1))]]
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, List.mem_of_getElem? (get hi), _, (hX i _ (get hi)).2, rfl⟩
theorem tie_spec (hv : Means V R p v n X) (rdy : Rdys p v) {m : ℕ → Mask} (hr : Names V p r n fun i => .mask (m i))
    (hp : ls ++ ties n m <+: plan V) (hX : ∀ i < n, V.tiedTo (m i) = X i) (hc : c + (2 * n + 4) < 2 ^ 31) :
    p.open_masked v r ⦃ y => Go V R p y.2 ls (ties n m) h c (2 * n + 4) ∧ y.1.first.val = next V ls ∧ y.1.step.val = 1 ⦄ := masked_spec T s hv rdy hr (ties_length m) hp (fun i l e => by
    obtain ⟨hi, rfl⟩ := ties_get e
    exact ⟨hX i hi ▸ rfl, rfl⟩) hc
theorem products_spec' {x : ℕ → Pr} {a b : ℕ → Name} (hu : Names V p u n a) (hv : Names V p v n b)
    (hx : ∀ i < n, (x i).sides V.k = (a i, b i) ∨ (x i).sides V.k = (b i, a i)) (hc : c + (n + 1) < 2 ^ 31) :
    p.products_of u v ⦃ y => Go V R p y.2 ls [] h c (n + 1) ∧ Means V R y.2 y.1 n (fun i => prod (x i)) ∧ Rdys y.2 y.1 ⦄ := by
  have use (i) (hi : i < n) : (x i).Uses V.k := by
    rcases hx i hi with e | e <;> rw [Pr.Uses, e]
    exacts [⟨hu.uses i hi, hv.uses i hi⟩, ⟨hv.uses i hi, hu.uses i hi⟩]
  have j := joined T (a := a) (b := b) use hx
  refine spec_mono (products_of_spec s.good s.layout hu.wires hv.wires j (s.room hc)) fun y ⟨q, w, lt⟩ => ?_
  have e : oneAt y.2 = oneAt p := by rw [oneAt, q.layout]; rfl
  have b := w.base q.good.toFormed fun i hi => e ▸ (lt i hi).le
  exact ⟨s.quiet q, b.1.congr fun i hi => (ev_prod (use i hi)).symm, b.2⟩
theorem square_ties {β : ℕ → Blind} (hv : Means V R p v n X) (rdy : Rdys p v) (hr : Names V p r n fun i => .mask (.blind (β i)))
    (hp : ls ++ ties n (fun i => .blind (β i)) <+: plan V) (hX : ∀ i < n, V.blinded (β i) = X i) (hc : c + (4 * n + 9) < 2 ^ 31) :
    p.square v r ⦃ y => Go V R p y.2 ls (ties n fun i => .blind (β i)) h c (4 * n + 9) ∧
      Means V R y.2 y.1 n fun i => V.square (β i) ⦄ := by
  have un := unused_ties T s hr hp
  have use (i) (hi : i < n) : (Pr.blind (β i)).Uses V.k := ⟨hr.uses i hi, hr.uses i hi⟩
  have j := joined T (a := fun i => .mask (.blind (β i))) (b := fun i => .mask (.blind (β i))) use fun i hi => .inl rfl
  refine spec_mono (square_call s.good s.layout hv rdy un j (s.room hc)) fun y ⟨t, w⟩ =>
    ⟨step_ties s hr.uses (fun i hi => by rw [← hX i hi]; rfl) t, w.congr fun i hi => ?_⟩
  simp only [s.count, T.value hp (ties_at hi), View.square, map_add, map_smul, ← s.unit, ev_cell (hr.uses i hi), ev_prod (use i hi)]
theorem and_ties {β : ℕ → Blind} (hu : Means V R p u n X) (hv : Means V R p v n Y) (ru : Rdys p u) (rv : Rdys p v)
    (hr : Names V p r n fun i => .mask (.blind (β i))) (hp : ls ++ ties n (fun i => .blind (β i)) <+: plan V)
    (hX : ∀ i < n, V.blinded (β i) = X i + Y i) (hc : c + (6 * n + 16) < 2 ^ 31) :
    p.and u v r ⦃ y => Go V R p y.2 ls (ties n fun i => .blind (β i)) h c (6 * n + 16) ∧
      Means V R y.2 y.1 n fun i => V.both (β i) (X i) (Y i) ⦄ := by
  have un := unused_ties T s hr hp
  have use (i) (hi : i < n) : (Pr.blind (β i)).Uses V.k := ⟨hr.uses i hi, hr.uses i hi⟩
  have j := joined T (a := fun i => .mask (.blind (β i))) (b := fun i => .mask (.blind (β i))) use fun i hi => .inl rfl
  refine spec_mono (and_call s.good s.layout hu hv ru rv un j (s.room hc)) fun y ⟨t, w⟩ =>
    ⟨step_ties s (A := fun i => ev V.k (X i) + ev V.k (Y i)) hr.uses (fun i hi => by rw [← map_add, ← hX i hi]; rfl) t,
      w.congr fun i hi => ?_⟩
  simp only [s.count, T.value hp (ties_at hi), View.both, View.square, map_add, map_sub, map_smul, ← s.unit,
    ev_cell (hr.uses i hi), ev_prod (use i hi)]
theorem twin_ties {τ : ℕ → Factors} (hu : Means V R p u n X) (hv : Means V R p v n Y) (ru : Rdys p u) (rv : Rdys p v)
    (hr : Names V p r n fun i => .mask (.left (τ i))) (hr' : Names V p r' n fun i => .mask (.right (τ i)))
    (hp : ls ++ twinTies n τ <+: plan V) (hX : ∀ i < n, V.tiedTo (.left (τ i)) = X i ∧ V.tiedTo (.right (τ i)) = Y i)
    (hc : c + (8 * n + 14) < 2 ^ 31) :
    p.product u v r r' ⦃ y => Go V R p y.2 ls (twinTies n τ) h c (8 * n + 14) ∧
      Means V R y.2 y.1 n fun i => V.twins (.left (τ i)) (.right (τ i)) (.twin (τ i)) ⦄ := by
  have at0 {i} (hi : i < n) : (twinTies n τ)[2 * i]? = some (.tie (.left (τ i))) := by
    rw [twinTies, ties_at (by omega)]; simp
  have at1 {i} (hi : i < n) : (twinTies n τ)[2 * i + 1]? = some (.tie (.right (τ i))) := by
    rw [twinTies, ties_at (by omega), if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  have nd : (twinTies n τ).Nodup := (hp.sublist.nodup (plan_nodup T.valid)).of_append_right
  have len : (twinTies n τ).length = n * 2 := ties_length _
  have un := s.unused T hp hr (l := fun i => .tie (.left (τ i))) (fun i hi => ⟨List.mem_of_getElem? (at0 hi), rfl⟩) fun i hi j hj e => by
    have := (List.getElem?_inj (i := 2 * i) (j := 2 * j) (by omega) nd).1 (by rw [at0 hi, at0 hj, e]); omega
  have un' := s.unused T hp hr' (l := fun i => .tie (.right (τ i))) (fun i hi => ⟨List.mem_of_getElem? (at1 hi), rfl⟩) fun i hi j hj e => by
    have := (List.getElem?_inj (i := 2 * i + 1) (j := 2 * j + 1) (by omega) nd).1 (by rw [at1 hi, at1 hj, e]); omega
  have use (i) (hi : i < n) : (Pr.twin (τ i)).Uses V.k := ⟨hr.uses i hi, hr'.uses i hi⟩
  have j := joined T (a := fun i => .mask (.left (τ i))) (b := fun i => .mask (.right (τ i))) use fun i hi => .inl rfl
  refine spec_mono (product_call s.good s.layout hu hv ru rv un un' (fun i hi j hj e => ?_) j (s.room hc)) fun y ⟨t, w⟩ =>
    ⟨s.step (m := upTo n (fun i => V.k.address (.mask (.left (τ i)))) ∪ upTo n fun i => V.k.address (.mask (.right (τ i)))) ?_ ?_,
      w.congr fun i hi => ?_⟩
  · cases MoulinUnaided.Proof.Placing.address_inj T.valid (hr.uses i hi) (hr'.uses j hj) e
  · rw [← map_range_eq len (fun i l e => ?_)]
    · exact t
    obtain ⟨hi, rfl⟩ := ties_get e
    have lt : i / 2 < n := by omega
    split_ifs
    · rw [View.told, map_sub, (hX _ lt).1, ev_cell (hr.uses _ lt)]
    · rw [View.told, map_sub, (hX _ lt).2, ev_cell (hr'.uses _ lt)]
  · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    exacts [⟨_, List.mem_of_getElem? (at0 hi), _, rfl, rfl⟩, ⟨_, List.mem_of_getElem? (at1 hi), _, rfl, rfl⟩]
  · simp only [s.count, Nat.add_assoc, T.value hp (at0 hi), T.value hp (at1 hi), View.twins, map_add, map_smul, ← s.unit,
      ev_cell (hr.uses i hi), ev_cell (hr'.uses i hi), ev_prod (use i hi)]
/-- The opened square of a sign's source. -/
theorem opened_square {x : Sign} (hx : x.Uses V.k) {a : Usize} (ha : a.val = V.k.address (.sign x)) :
    p.layout.square a ⦃ w => p.opened_product w ⦃ y => Word y (V.sq x) ⦄ ⦄ := by
  have use : (Pr.sign x).Uses V.k := ⟨hx, hx⟩
  obtain ⟨i, hi, e⟩ := T.sq x hx
  refine spec_mono (square_spec s.layout (p := ((placing V.k).pair (.sign x)).val) (ha ▸ (T.joins use).1)) fun w hw => ?_
  refine e ▸ opened_product_spec s.good.toFormed s.layout (by rw [s.heard]; omega) ?_
  rw [hi, hw, ha]; rfl
end Refine.MoulinUnaided.Prog
