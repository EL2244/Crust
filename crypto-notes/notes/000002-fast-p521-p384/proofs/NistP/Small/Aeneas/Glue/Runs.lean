import NistP.Small.Aeneas.Glue.Comb
/-! # The runs of verification -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

open Dump Expect Classical

theorem Same.item {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') {x} (hx : x ∈ kp) : Same (K.D.cells x) m m' :=
  fun c hc => h c (List.mem_flatMap.2 ⟨x, hx, hc⟩)
theorem Same.num {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') (i) (hx : .number i ∈ kp) : slotOf m' (17 + i) = slotOf m (17 + i) :=
  (h.item hx).slot fun _ h => h
theorem Same.pt {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') (hx : [.point 0, .point 1, .point 2] ⊆ kp) : Pt m m' := fun j hj =>
  (h.item (hx (a := .point j) (by interval_cases j <;> simp))).slot fun _ h => h
theorem Same.both {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') (hx : Dump.both ⊆ kp) (x : Both K m) : Both K m' :=
  ⟨(h.item (hx (a := .fixed 0 0) (by simp [Dump.both]))).el (fun _ h => h) x.1, (h.item (hx (a := .fixed 1 1) (by simp [Dump.both]))).el (fun _ h => h) x.2⟩
theorem Same.scale {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') (hx : Dump.scale ⊆ kp) {Z q} (x : Scale K m Z q) : Scale K m' Z q :=
  ⟨(h.item (hx (a := .element 12 1 26) (by simp [Dump.scale]))).el (fun _ h => h) x.1, (h.item (hx (a := .element 13 1 27) (by simp [Dump.scale]))).el (fun _ h => h) x.2.1,
    (h.item (hx (a := .element 10 1 24) (by simp [Dump.scale]))).el (fun _ h => h) x.2.2.1, (h.item (hx (a := .element 11 1 25) (by simp [Dump.scale]))).el (fun _ h => h) x.2.2.2⟩

/-- The result (X, N, F², F³). -/
def Sum4 (K : Kit C) (m : machine.Memory) (v : C.F × C.F) (E : C.F) : Prop := El K m 2 2 v.1 ∧ El K m 1 3 v.2 ∧ El K m 1 4 (E ^ 2) ∧ El K m 1 5 (E ^ 3)
theorem Same.result {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') (hx : Dump.result ⊆ kp) {v E} (x : Sum4 K m v E) : Sum4 K m' v E :=
  ⟨(h.item (hx (a := .element 2 2 20) (by simp [Dump.result]))).el (fun _ h => h) x.1, (h.item (hx (a := .element 3 1 21) (by simp [Dump.result]))).el (fun _ h => h) x.2.1,
    (h.item (hx (a := .element 4 1 22) (by simp [Dump.result]))).el (fun _ h => h) x.2.2.1, (h.item (hx (a := .element 5 1 23) (by simp [Dump.result]))).el (fun _ h => h) x.2.2.2⟩

theorem val_inj {u v : C.F} (h : u.val = v.val) : u = v := ZMod.val_injective _ h
theorem st_zero {b} (h : st b = [0]) : b = true := by cases b <;> simp_all [st]
theorem nil_out {out out' : Slice U8} (h : out'.length = out.length) (o : out.length = 0) : shown (bl out'.val) = [] := by
  rw [List.eq_nil_of_length_eq_zero (h.trans o)]; rfl
theorem in_both {m ι} (h : Both K m) : ∀ x ∈ Dump.both, In K m ι x := by
  simp only [Dump.both, List.forall_mem_cons, In]; exact ⟨Nat.cast_zero (R := C.F) ▸ h.1, Nat.cast_one (R := C.F) ▸ h.2, nofun⟩

variable (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {j : Usize} {m : machine.Memory} {tb : Slice U64} {a b out : Slice U8} {u₀ : ℕ} (hc : Constant K.D m K.free u₀) (ho : out.length = 0)
include g f r hc ho

theorem run3 (hj : j.val = 4) (he : slotOf m 19 < 2 * C.n) (la : a.length = C.bytes) (lb : b.length = C.bytes) (hu : u₀ ∈ K.D.highs 3 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ ((∀ Z q, Scale K m Z q → Scale K y.2.1 Z q) ∧ Pt m y.2.1) ∧
      if InRange C (bl a.val) ∧ InRange C (bl b.val) then y.1 = true ∧ Both K y.2.1 ∧ slotOf y.2.1 17 = beNat (bl a.val) ∧
        Halves C (slotOf m 19) (beNat (bl a.val)) (beNat (bl b.val)) (slotOf y.2.1 19) (slotOf y.2.1 18) else y.1 = false ⦄ := by
  have sz : K.D.form.size = C.bytes := (g.ok.of false).size
  have la' : (bl a.val).length = C.bytes := by simpa [bl] using la
  have lb' : (bl b.val).length = C.bytes := by simpa [bl] using lb
  refine spec_mono (call_items g f r (i := 3) (cmb := none) (kp := Dump.scale ++ [.point 0, .point 1, .point 2]) (few _ (by decide)) rfl hj (laid [(0, values (bl a.val)), (1, values (bl b.val))] fun _ => [slotOf m 19]) hc
    (by simp [In, laid, List.lookup]) nofun (.inr ⟨la.trans sz.symm, rfl⟩) (.inr ⟨lb.trans sz.symm, rfl⟩) ho (.inr rfl) hu) fun y ⟨h1, h2, h3, h4, h5⟩ => ⟨h3 rfl, ⟨fun _ _ => h2.scale (List.subset_append_left ..), h2.pt (List.subset_append_right ..)⟩, ?_⟩
  split <;> rename_i v
  · obtain ⟨_, ⟨_, rfl, _, rfl, _, rfl, u, _, rfl, e0, w, _, rfl, e1, rfl⟩, s⟩ := h4 fun h => by obtain ⟨_, _, -, z⟩ := h [] _ _ _ rfl rfl rfl la' lb' he v.1 v.2; cases z
    obtain ⟨k₁, k₂, hv, z⟩ := s _ _ _ rfl rfl rfl la' lb' he v.1 v.2
    simp only [nil_out h1 ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
    obtain ⟨z0, z1, z2, z3, z4, z5⟩ := z
    haveI := Fact.mk C.p_prime.one_lt
    obtain rfl : u = 0 := (ZMod.val_eq_zero _).1 z4
    obtain rfl : w = 1 := val_inj (by rw [z5, ZMod.val_one])
    exact ⟨st_zero z0, ⟨e0, e1⟩, z1, by rwa [z2, z3]⟩
  · exact h5 rfl _ _ rfl rfl la' lb' v

theorem run16 (t : K.D.has 3 ∨ K.D.has 6) (hj : j.val = 16) (hx : slotOf m 25 < C.p) (hy : slotOf m 26 < C.p) (hb : slotOf m 20 = K.D.b) (hu : u₀ ∈ K.D.highs 16 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ Pt m y.2.1 ∧ slotOf y.2.1 19 = slotOf m 19 ∧ (y.1 = true ↔ offBy C (slotOf m 25) (slotOf m 26) = 0) ⦄ := by
  have M : Meets C K.D.consts (laid [(16, [slotOf m 25]), (17, [slotOf m 26])] fun _ => [slotOf m 20]) 16 := fun s => by
    cases (if_pos (c := K.D.consts.times = true ∨ K.D.consts.opens = true) t).mp (s []) _ _ hx hy rfl rfl (congrArg ([·]) hb)
  refine spec_mono (call_items g f r (i := 16) (kp := [.number 2, .point 0, .point 1, .point 2]) (bef := [.number 3, .point 0, .point 1]) (aft := []) (cmb := none) (n0 := 0) (n1 := 0) (no := 0) (sec := false) (by unfold Dump.count; split_ifs <;> simp_all)
    (by simp only [Dump.run, Dump.plain, Bool.or_eq_true_iff.2 t, if_true]; rfl) hj _ hc (by simp [In, laid, List.lookup]) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu)
    fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.pt (by simp), k.num 2 (by simp), ?_⟩
  obtain ⟨_, rfl, s⟩ := h4 M
  have z := (if_pos (c := K.D.consts.times = true ∨ K.D.consts.opens = true) t).mp s _ _ hx hy rfl rfl (congrArg ([·]) hb)
  rw [nil_out l ho] at z
  revert z; cases y.1 <;> by_cases e : offBy C (slotOf m 25) (slotOf m 26) = 0 <;> simp [st, e]

theorem run15 (n6 : K.D.has 6 = false) (u : K.D.sums) (t : K.D.has 3) (hj : j.val = 15) {Q : C.Point} (hx : slotOf m 25 < C.p) (hy : slotOf m 26 < C.p) (hQ : IsAff Q (slotOf m 25 : C.F) (slotOf m 26)) (hz : slotOf m 27 = 1)
    (hb : Both K m) (h1 : slotOf m 19 < C.n) (h2 : slotOf m 18 < C.n) (z1 : slotOf m 19 ≠ 0) (z2 : slotOf m 18 ≠ 0) (ha : K.D.ahead ≤ tb.length) (hu : u₀ ∈ K.D.highs 15 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => y.1 = true ∧ Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ ∃ X ZZ : C.F, slotOf y.2.1 20 = ZZ.val ∧ El K y.2.1 2 2 X ∧ El K y.2.1 1 4 ZZ ∧
      Decides ((2 * (slotOf m 19 : ℕ) : C.S) • C.G + (2 * (slotOf m 18 : ℕ) : C.S) • Q) X ZZ ⦄ := by
  let ι := laid [(11, [slotOf m 18]), (12, [slotOf m 19]), (16, [slotOf m 25]), (17, [slotOf m 26])] fun _ => [slotOf m 27]
  have S {v} (s : Says C K.D.consts ι 15 v) := (if_pos (c := K.D.consts.sums = true ∧ K.D.consts.times = true) ⟨u, t⟩).mp ((if_neg (c := K.D.consts.opens = true) (n6 ▸ nofun : ¬ K.D.has 6 = true)).mp s) Q _ _ ⟨_, _, rfl, rfl, hx, hy, hQ⟩ (congrArg ([·]) hz) rfl rfl h1 h2 z1 z2
  have M : Meets C K.D.consts ι 15 := fun s => by obtain ⟨_, _, z, -⟩ := S (s []); cases z
  refine spec_mono (call_items g f r (i := 15) (kp := [.number 0]) (bef := Dump.both ++ [.number 1, .number 2, .point 0, .point 1, .point 2]) (aft := [.number 3, .element 2 2 0, .element 4 1 0])
    (cmb := none) (n0 := 0) (n1 := 0) (no := 0) (sec := false) (by simp [Dump.count, t, n6]) (by simp only [Dump.run, Dump.plain, u, t, n6, Bool.false_eq_true, if_false, Bool.and_self, if_true]; rfl) hj ι hc
    (List.forall_mem_append.2 ⟨in_both hb, by simp [ι, In, laid, List.lookup]⟩) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu fun _ _ => ha) fun y ⟨l, k, h3, h4, _⟩ => ?_
  obtain ⟨_, ⟨_, rfl, u0, _, rfl, e0, u1, _, rfl, e1, rfl⟩, s⟩ := h4 M
  obtain ⟨X, ZZ, z, d⟩ := S s
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨st_zero z.1, h3 rfl, k.num 0 (by simp), X, ZZ, z.2.1, val_inj z.2.2.1 ▸ e0, val_inj z.2.2.2 ▸ e1, d⟩

theorem run8 (hj : j.val = 12) (h : slotOf m 17 < C.p) {X ZZ} (hX : El K m 2 2 X) (hZ : El K m 1 4 ZZ) (hu : u₀ ∈ K.D.highs 8 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ El K y.2.1 2 2 X ∧ El K y.2.1 1 4 ZZ ∧
      slotOf y.2.1 20 = (X - slotOf m 17 * ZZ).val ∧ slotOf y.2.1 19 = ZZ.val ⦄ := by
  have M : Meets C K.D.consts (laid [(20, [X.val]), (22, [ZZ.val])] fun _ => [slotOf m 17]) 8 := fun s => by cases s [] _ X ZZ rfl h rfl rfl
  refine spec_mono (call_items g f r (i := 8) (kp := [.number 0, .element 2 2 0, .element 4 1 0]) (few _ (by decide)) rfl hj _ hc (by simpa [In, laid, List.lookup, -CharP.cast_eq_zero] using ⟨hX, hZ⟩) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu)
    fun y ⟨h1, h2, h3, h4, _⟩ => ?_
  obtain ⟨_, ⟨_, rfl, _, rfl, rfl⟩, s⟩ := h4 M
  have z := s _ X ZZ rfl h rfl rfl
  simp only [nil_out h1 ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨h3 rfl, h2.num 0 (by simp), (h2.item (x := .element 2 2 0) (by simp)).el (fun _ h => h) hX, (h2.item (x := .element 4 1 0) (by simp)).el (fun _ h => h) hZ, z.2.1, z.2.2⟩

omit g f r hc ho in
theorem digits_of {y : machine.Memory} {n} {l : List ℕ} {v} (o : Out K y [.digits n] v) {x} (z : x :: v = [0] :: l.map ([·])) : (List.range n).map (dig y) = l := by
  obtain ⟨_, rfl, rfl⟩ := o
  exact List.map_injective_iff.2 (fun _ _ => List.singleton_inj.1) ((List.map_map ..).trans (by simpa [Function.comp_def] using (List.cons.inj z).2))

theorem run4 (hj : j.val = 5) (h1 : slotOf m 19 < C.n) (h2 : slotOf m 18 < C.n) (hu : u₀ ∈ K.D.highs 4 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ (Both K m → Both K y.2.1) ∧ (List.range (2 * K.D.points + if K.D.top then 0 else 1)).map (dig y.2.1) =
      digitsOf C (K.D.comb 0).shape (slotOf m 19 + K.D.consts.lift) ++ digitsOf C (K.D.comb 0).shape (slotOf m 18 + 2 ^ (K.D.comb 0).shape.columns) ++ K.D.consts.last ⦄ := by
  have M : Meets C K.D.consts (laid [(11, [slotOf m 18])] fun _ => [slotOf m 19]) 4 := fun s => by cases s [] _ _ rfl rfl h1 h2
  refine spec_mono (call_items g f r (i := 4) (kp := .number 0 :: Dump.both) (few _ (by decide)) rfl hj _ hc (by simp [In, laid, List.lookup]) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu)
    fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.num 0 (by simp), k.both (by simp), ?_⟩
  obtain ⟨_, o, s⟩ := h4 M
  have := s _ _ rfl rfl h1 h2
  rw [nil_out l ho] at this
  exact digits_of o this

theorem run11 (hj : j.val = 10) (h1 : slotOf m 19 < C.n) (hu : u₀ ∈ K.D.highs 11 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ slotOf y.2.1 18 = slotOf m 18 ∧ (Both K m → Both K y.2.1) ∧
      (∀ Z q, Scale K m Z q → Scale K y.2.1 Z q) ∧ (∀ v E, Sum4 K m v E → Sum4 K y.2.1 v E) ∧
      (List.range (K.D.points + 1)).map (dig y.2.1) = digitsOf C (K.D.comb 0).shape (slotOf m 19) ++ [0] ⦄ := by
  have M : Meets C K.D.consts (fun _ => [slotOf m 19]) 11 := fun s => by cases s [] _ rfl h1
  refine spec_mono (call_items g f r (i := 11) (kp := [Item.number 0, .number 1] ++ Dump.both ++ Dump.scale ++ Dump.result) (few _ (by decide)) rfl hj _ hc (by simp [In]) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu)
    fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.num 0 (by simp), k.num 1 (by simp), k.both (fun _ h => by simp [h]), fun _ _ => k.scale (fun _ h => by simp [h]), fun _ _ => k.result (fun _ h => by simp [h]), ?_⟩
  obtain ⟨_, o, s⟩ := h4 M
  have := s _ rfl h1
  rw [nil_out l ho] at this
  exact digits_of o this

/-- What the runs before the fall-back of verify keep. -/
def Stay (K : Kit C) (m m' : machine.Memory) : Prop :=
  slotOf m' 17 = slotOf m 17 ∧ slotOf m' 18 = slotOf m 18 ∧ slotOf m' 19 = slotOf m 19 ∧ (Both K m → Both K m') ∧ ∀ Z q, Scale K m Z q → Scale K m' Z q
omit g f r hc ho in
theorem Same.stay {m'} (k : Same (([Item.number 0, .number 1, .number 2] ++ Dump.both ++ Dump.scale).flatMap K.D.cells) m m') : Stay K m m' :=
  ⟨k.num 0 (by simp), k.num 1 (by simp), k.num 2 (by simp), k.both (fun _ h => by simp [h]), fun _ _ => k.scale fun _ h => by simp [h]⟩

theorem run13 (hj : j.val = 7) (h1 : slotOf m 19 < C.n) (h2 : slotOf m 18 < C.n) (hu : u₀ ∈ K.D.highs 13 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ Stay K m y.2.1 ∧ (K.D.windows ≠ 0 → slotOf y.2.1 20 = quarter C (slotOf m 18)) ∧
      (List.range (K.D.points + 1)).map (dig y.2.1) = digitsOf C (K.D.comb 0).shape (slotOf m 19 + 2 ^ (K.D.comb 0).shape.columns) ++ [0] ⦄ := by
  have M : Meets C K.D.consts (laid [(11, [slotOf m 18])] fun _ => [slotOf m 19]) 13 := fun s => by cases s [] _ _ rfl h1 (fun _ => rfl) h2
  refine spec_mono (call_items g f r (i := 13) (few _ (by decide)) rfl hj _ hc (by unfold Dump.quarter; split <;> simp [In, laid, List.lookup]) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu)
    fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.stay, ?_⟩
  obtain ⟨_, ⟨v, rfl, o⟩, s⟩ := h4 M
  have z := (List.cons.inj (s _ _ rfl h1 (fun _ => rfl) h2)).2
  rw [nil_out l ho, List.map_append] at z
  obtain ⟨z1, z2⟩ := List.append_inj (show _ ++ v = _ from z) (by simp [digitsOf, Dump.points, Dump.consts, Nat.mul_comm])
  refine ⟨fun w => ?_, List.map_injective_iff.2 (fun _ _ => List.singleton_inj.1) ((List.map_map ..).trans z1)⟩
  rw [Dump.quarter, if_neg w] at o
  obtain ⟨_, rfl, rfl⟩ := o
  simpa [show ¬ K.D.consts.windows = 0 from w] using z2

/-- Inputs for the halves of tables, and from 1000 on for points. -/
def pts (t : List (List (C.F × C.F))) (l : List (C.F × C.F)) (h : ℕ) : List ℕ :=
  if h < 1000 then (t.getD ((h - 100) / 2) []).map fun q => if h % 2 = 0 then q.1.val else q.2.val
  else [if h < 1000 + l.length then (l.getD (h - 1000) 0).1.val else (l.getD (h - (1000 + l.length)) 0).2.val]
/-- The points l from element 16 on. -/
def Points (K : Kit C) (m : machine.Memory) (l : List (C.F × C.F)) : Prop := ∀ i (h : i < l.length), El K m 0 (16 + i) l[i].1 ∧ El K m 1 (16 + (l.length + i)) l[i].2
def Start (K : Kit C) (m : machine.Memory) (a : ℕ) (q : C.F × C.F) : Prop := El K m 1 a q.1 ∧ El K m 1 (a + 1) q.2

omit g f r hc ho in
theorem laid_skip {l rest h} (x : ∀ a ∈ l, a.1 < h) : laid l rest h = rest h := by
  rw [laid, List.lookup_eq_none_iff.2 fun a ha => by have := x a ha; simp; omega]; rfl
omit g f r hc ho in
theorem pts_picked {t} {q : List (C.F × C.F)} {l} (x : ∀ a ∈ l, a.1 < 1000) : Picked (laid l (pts t q)) q := fun i h => by
  rw [laid_skip fun a ha => by have := x a ha; omega, laid_skip fun a ha => by have := x a ha; omega]
  simp only [pts]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ h]
  exact ⟨rfl, rfl⟩
omit g f r hc ho in
theorem in_points {n q ι} (p : Points K m q) (e : q.length = n) (x : Picked ι q) : ∀ y ∈ Dump.picked n, In K m ι y := by
  subst e
  simp only [Dump.picked, List.forall_mem_map, List.mem_range, In]
  intro i hi
  by_cases c : i < q.length
  · simpa [c, (x i c).1, -CharP.cast_eq_zero] using (p i c).1
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    simpa [(x i (by omega)).2, -CharP.cast_eq_zero] using (p i (by omega)).2
omit g f r hc ho in
theorem pts_describes {n} {t : List (List (C.F × C.F))} {q l} (hn : n ≤ 400) (x : ∀ a ∈ l, a.1 < 100) : Describes n (laid l (pts t q)) t := fun k _ => by
  rw [laid_skip fun a ha => by have := x a ha; omega, laid_skip fun a ha => by have := x a ha; omega]
  simp only [pts, show (100 + 2 * k - 100) / 2 = k by omega, show (101 + 2 * k - 100) / 2 = k by omega, show (100 + 2 * k) % 2 = 0 by omega, show (101 + 2 * k) % 2 = 1 by omega,
    show 100 + 2 * k < 1000 by omega, show 101 + 2 * k < 1000 by omega]
  simp
omit g f r hc ho in
theorem rows_length (sides t t' u u') : (rowsFor C (K.D.comb 0).shape sides t t' u u').length = sides * K.D.points := by
  simp only [rowsFor, Ops.rows, List.length_map, List.length_range, Dump.points]; ring

/-- The inputs of a run on the comb of a point seen once. -/
def onceIn (u q : ℕ) (Z : C.F) (s : C.F × C.F) : List (ℕ × List ℕ) := [(11, [u]), (13, [q]), (24, [(Z ^ 2).val]), (25, [(Z ^ 3).val]), (26, [s.1.val]), (27, [s.2.val])]

section
variable {Q : C.Point} {Z t} (z0 : Z ≠ 0) (s : Begun Z (K.D.comb 2).shape Q t) (ht : Tabled C K.D K.X K.split 2 tb.val t) (hb : Both K m) (hs : Scale K m Z (startOf (K.D.comb 2).shape t)) (h1 : slotOf m 18 < C.n)
include z0 s ht hb hs h1

omit r hc ho h1 in
theorem once_in (q) : let ι := laid (onceIn (slotOf m 18) (slotOf m 20) Z (startOf (K.D.comb 2).shape t)) (pts t q)
    HasComb K.D.consts 2 ι Q ∧ (∀ n ∈ [1, 3], ∀ x ∈ Dump.both ++ .number n :: Dump.scale, In K m ι x) ∧
      ∀ k ∈ some 2, k ∈ [1, 2, 3] ∧ ∃ Z P t, Begun Z (K.D.comb k).shape P t ∧ Tabled C K.D K.X K.split k tb.val t ∧ Describes ((K.D.comb k).at'.length - 1) ι t := by
  have one : (K.D.comb 2).shape.count = 1 := (g.ok.of false).both.2.1
  refine ⟨⟨Z, t, z0, s, pts_describes (one.trans_le (by decide)) (by simp [onceIn]), ⟨rfl, rfl⟩, rfl, rfl⟩,
    fun n hn => List.forall_mem_append.2 ⟨in_both hb, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl <;> simpa [In, onceIn, laid, List.lookup, Dump.scale, Scale, -CharP.cast_eq_zero] using hs⟩, ?_⟩
  rintro _ ⟨⟩
  exact ⟨by simp, Z, Q, t, s, ht, pts_describes (by rw [f.tables (by decide), one]; simp) (by simp [onceIn])⟩

theorem run6 (hj : j.val = 9) (hQ : Q ≠ 0) (h0 : slotOf m 18 ≠ 0) (hu : u₀ ∈ K.D.highs 6 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ Stay K m y.2.1 ∧ ∃ E v, E ≠ 0 ∧ Over E ((2 * (slotOf m 18 : ℕ) : C.S) • Q) v ∧ Sum4 K y.2.1 v E ⦄ := by
  obtain ⟨H, I, T⟩ := once_in g f z0 s ht hb hs []
  have M : Meets C K.D.consts _ 6 := fun s => by obtain ⟨_, _, -, -, z⟩ := s [] _ _ hQ H rfl h1 h0; cases z
  refine spec_mono (call_items g f r (i := 6) (few _ (by decide)) rfl hj _ hc (I 1 (by simp)) T (.inl rfl) (.inl rfl) ho (.inl M) hu) fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.stay, ?_⟩
  obtain ⟨_, ⟨u0, _, rfl, e0, u1, _, rfl, e1, u2, _, rfl, e2, u3, _, rfl, e3, rfl⟩, s⟩ := h4 M
  obtain ⟨E, v, E0, o, z⟩ := s _ _ hQ H rfl h1 h0
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨E, v, E0, o, val_inj z.2.1 ▸ e0, val_inj z.2.2.1 ▸ e1, val_inj z.2.2.2.1 ▸ e2, val_inj z.2.2.2.2 ▸ e3⟩

theorem run14 (hj : j.val = 8) {t0 k₁} (h0 : Scaled 1 (K.D.comb 0).shape C.G t0) (hk : k₁ < C.n) (hq : K.D.windows ≠ 0 → slotOf m 20 = quarter C (slotOf m 18))
    (p : Points K m (rowsFor C (K.D.comb 0).shape 1 t0 t0 (k₁ + 2 ^ (K.D.comb 0).shape.columns) (k₁ + 2 ^ (K.D.comb 0).shape.columns))) (hu : u₀ ∈ K.D.highs 14 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ Stay K m y.2.1 ∧ ∃ X ZZ : C.F, slotOf y.2.1 20 = ZZ.val ∧ El K y.2.1 2 2 X ∧ El K y.2.1 1 4 ZZ ∧
      Decides ((2 * k₁ : C.S) • C.G + (2 * (slotOf m 18 : ℕ) : C.S) • Q) X ZZ ⦄ := by
  obtain ⟨H, I, T⟩ := once_in g f z0 s ht hb hs (rowsFor C (K.D.comb 0).shape 1 t0 t0 (k₁ + 2 ^ (K.D.comb 0).shape.columns) (k₁ + 2 ^ (K.D.comb 0).shape.columns))
  have P := pts_picked (t := t) (q := rowsFor C (K.D.comb 0).shape 1 t0 t0 (k₁ + 2 ^ (K.D.comb 0).shape.columns) (k₁ + 2 ^ (K.D.comb 0).shape.columns))
    (l := onceIn (slotOf m 18) (slotOf m 20) Z (startOf (K.D.comb 2).shape t)) (by simp [onceIn])
  have e {ι : ℕ → List ℕ} (a : ι 11 = [slotOf m 18]) (b : ι 13 = [slotOf m 20]) : if K.D.consts.windows = 0 then ι 11 = [slotOf m 18] else ι 13 = [quarter C (slotOf m 18)] := by
    split <;> [exact a; exact hq ‹_› ▸ b]
  have M : Meets C K.D.consts _ 14 := fun s => by obtain ⟨_, _, z, -⟩ := s [] _ _ _ _ _ h0 H hk h1 (e rfl rfl) P; cases z
  refine spec_mono (call_items g f r (i := 14) (few _ (by decide)) rfl hj _ hc (List.forall_mem_append.2 ⟨I _ (by split <;> simp), in_points p ((rows_length ..).trans (one_mul _)) P⟩) T (.inl rfl) (.inl rfl) ho (.inl M) hu)
    fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.stay, ?_⟩
  obtain ⟨_, ⟨_, rfl, u0, _, rfl, e0, u1, _, rfl, e1, rfl⟩, s⟩ := h4 M
  obtain ⟨X, ZZ, z, d, -⟩ := s _ _ _ _ _ h0 H hk h1 (e rfl rfl) P
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨X, ZZ, z.2.1, val_inj z.2.2.1 ▸ e0, val_inj z.2.2.2 ▸ e1, d⟩
end

theorem run18 (n6 : K.D.has 6 = false) (t : K.D.has 3) (hj : j.val = 17) {Q : C.Point} (hx : slotOf m 25 < C.p) (hy : slotOf m 26 < C.p) (hQ : IsAff Q (slotOf m 25 : C.F) (slotOf m 26)) (hz : slotOf m 27 = 1)
    (h2 : slotOf m 18 < C.n) (z2 : slotOf m 18 ≠ 0) (hu : u₀ ∈ K.D.highs 18 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ slotOf y.2.1 18 = slotOf m 18 ∧ slotOf y.2.1 19 = slotOf m 19 ∧ (Both K m → Both K y.2.1) ∧
      ∃ E v, E ≠ 0 ∧ Over E ((2 * (slotOf m 18 : ℕ) : C.S) • Q) v ∧ Sum4 K y.2.1 v E ⦄ := by
  let ι := laid [(11, [slotOf m 18]), (16, [slotOf m 25]), (17, [slotOf m 26])] fun _ => [slotOf m 27]
  have S {v} (s : Says C K.D.consts ι 18 v) := (if_pos (c := K.D.consts.times = true) t).mp ((if_neg (c := K.D.consts.opens = true) (n6 ▸ nofun : ¬ K.D.has 6 = true)).mp s) Q _ ⟨_, _, rfl, rfl, hx, hy, hQ⟩ (congrArg ([·]) hz) rfl h2 z2
  have M : Meets C K.D.consts ι 18 := fun s => by obtain ⟨_, _, -, -, z⟩ := S (s []); cases z
  refine spec_mono (call_items g f r (i := 18) (kp := [Item.number 0, .number 1, .number 2] ++ Dump.both) (bef := [.number 1, .point 0, .point 1, .point 2]) (aft := Dump.result)
    (cmb := none) (n0 := 0) (n1 := 0) (no := 0) (sec := false) (by simp [Dump.count, t, n6]) (by simp only [Dump.run, Dump.plain, t, n6, Bool.false_eq_true, if_false, if_true]; rfl) (by simp [Dump.place, hj, n6]) ι hc
    (by simp [ι, In, laid, List.lookup]) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu) fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.num 0 (by simp), k.num 1 (by simp), k.num 2 (by simp), k.both (fun _ h => by simp [h]), ?_⟩
  obtain ⟨_, ⟨u0, _, rfl, e0, u1, _, rfl, e1, u2, _, rfl, e2, u3, _, rfl, e3, rfl⟩, s⟩ := h4 M
  obtain ⟨E, v, E0, o, z⟩ := S s
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨E, v, E0, o, val_inj z.2.1 ▸ e0, val_inj z.2.2.1 ▸ e1, val_inj z.2.2.2.1 ▸ e2, val_inj z.2.2.2.2 ▸ e3⟩

omit g f r hc ho in
/-- The two multiples by doubles, from WORK on and from POINT on -/
def Pair (m : machine.Memory) (A B : C.Point) : Prop := ∃ a b G d e E : C.F, (slotOf m 21 = a.val ∧ slotOf m 22 = b.val ∧ slotOf m 23 = G.val ∧ slotOf m 25 = d.val ∧ slotOf m 26 = e.val ∧ slotOf m 27 = E.val) ∧ Rep.jac B a b G ∧ Rep.jac A d e E

omit r f in
theorem run18' (t : K.D.has 6) {prog : Slice U64} (hp : K.D.programs.getD 21 [] <+: nl prog.val) {Q : C.Point} (hx : slotOf m 25 < C.p) (hy : slotOf m 26 < C.p) (hQ : IsAff Q (slotOf m 25 : C.F) (slotOf m 26)) (hz : slotOf m 27 = 1)
    (h1 : slotOf m 19 < C.n) (h2 : slotOf m 18 < C.n) (z1 : slotOf m 19 ≠ 0) (z2 : slotOf m 18 ≠ 0) (hu : u₀ ∈ K.D.highs 18 := by exact zero_high (by decide)) :
    system.Field.run { K.f with kind := .Open384 } prog m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ (Both K m → Both K y.2.1) ∧
      Pair y.2.1 ((2 * (slotOf m 18 : ℕ) : C.S) • Q) ((2 * (slotOf m 19 : ℕ) : C.S) • C.G) ⦄ := by
  let ι := laid [(11, [slotOf m 18]), (12, [slotOf m 19]), (16, [slotOf m 25]), (17, [slotOf m 26])] fun _ => [slotOf m 27]
  have S {v} (s : Says C K.D.consts ι 18 v) := (if_pos (c := K.D.consts.opens = true) t).mp s Q _ _ ⟨_, _, rfl, rfl, hx, hy, hQ⟩ (congrArg ([·]) hz) rfl rfl h1 h2 z1 z2
  have M : Meets C K.D.consts ι 18 := fun s => by obtain ⟨_, _, _, _, _, _, z, -⟩ := S (s []); cases z
  have e : K.D.run 18 = { K.D.make 18 [.number 1, .number 2, .point 0, .point 1, .point 2] [.work 0, .work 1, .work 2, .point 0, .point 1, .point 2] none 0 0 0 false with
      keeps := ([Item.number 0] ++ Dump.both).flatMap K.D.cells } := by simp only [Dump.run, Dump.plain, t, if_true]; rfl
  refine spec_mono (run_items (g.opened t) e (by simpa [Dump.make, Dump.place, t] using hp) ι hc
    (by simp [ι, In, laid, List.lookup]) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu (by simp) id (fun _ _ _ _ => rfl) fun _ => id) fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.num 0 (by simp), k.both (fun _ h => by simp [h]), ?_⟩
  obtain ⟨_, ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩, s⟩ := h4 M
  obtain ⟨a, b, G, d, e, E, z, j⟩ := S s
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd, id] at z
  exact ⟨a, b, G, d, e, E, z.2, j⟩

theorem run15' (t : K.D.has 6) (hj : j.val = 15) {A B : C.Point} (hb : Both K m) (p : Pair m A B) (ha : K.D.ahead ≤ tb.length) (hu : u₀ ∈ K.D.highs 15) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => y.1 = true ∧ Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ ∃ X ZZ : C.F, slotOf y.2.1 20 = ZZ.val ∧ El K y.2.1 2 2 X ∧ El K y.2.1 1 4 ZZ ∧ Decides (B + A) X ZZ ⦄ := by
  obtain ⟨a', b', G, d, e, E, ⟨e1, e2, e3, e4, e5, e6⟩, jb, ja⟩ := p
  let ι := laid [(44, [slotOf m 21]), (45, [slotOf m 22]), (46, [slotOf m 23]), (16, [slotOf m 25]), (17, [slotOf m 26])] fun _ => [slotOf m 27]
  have S {v} (s : Says C K.D.consts ι 15 v) := (if_pos (c := K.D.consts.opens = true) t).mp s A B a' b' G d e E
    ⟨congrArg ([·]) e1, congrArg ([·]) e2, congrArg ([·]) e3, congrArg ([·]) e4, congrArg ([·]) e5, congrArg ([·]) e6⟩ jb ja
  have M : Meets C K.D.consts ι 15 := fun s => by obtain ⟨_, _, z, -⟩ := S (s []); cases z
  refine spec_mono (call_items g f r (i := 15) (kp := [.number 0]) (bef := Dump.both ++ [.work 0, .work 1, .work 2, .point 0, .point 1, .point 2]) (aft := [.number 3, .element 2 2 0, .element 4 1 0])
    (cmb := none) (n0 := 0) (n1 := 0) (no := 0) (sec := false) (by simp [Dump.count, t]) (by simp only [Dump.run, Dump.plain, t, if_true]; rfl) hj ι hc
    (List.forall_mem_append.2 ⟨in_both hb, by simp [ι, In, laid, List.lookup]⟩) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu fun _ _ => ha) fun y ⟨l, k, h3, h4, _⟩ => ?_
  obtain ⟨_, ⟨_, rfl, u0, _, rfl, e0, u1, _, rfl, e1, rfl⟩, s⟩ := h4 M
  obtain ⟨X, ZZ, z, d⟩ := S s
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨st_zero z.1, h3 rfl, k.num 0 (by simp), X, ZZ, z.2.1, val_inj z.2.2.1 ▸ e0, val_inj z.2.2.2 ▸ e1, d⟩

theorem run5 (hj : j.val = 6) {P Q : C.Point} {t t' k₁ k₂} (ht : Begun 1 (K.D.comb 0).shape P t) (ht' : Scaled 1 (K.D.comb 0).shape Q t') (h1 : k₁ < C.n) (h2 : k₂ < C.n) (hb : Both K m)
    (hs : K.D.top = false → Start K m 2 (startOf (K.D.comb 0).shape t)) (p : Points K m (rowsFor C (K.D.comb 0).shape 2 t t' (k₁ + K.D.consts.lift) (k₂ + 2 ^ (K.D.comb 0).shape.columns))) (hu : u₀ ∈ K.D.highs 5 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ ∃ X ZZ : C.F, slotOf y.2.1 20 = ZZ.val ∧ El K y.2.1 2 2 X ∧ El K y.2.1 1 4 ZZ ∧
      Decides ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) X ZZ ⦄ := by
  have P := pts_picked (t := t) (q := rowsFor C (K.D.comb 0).shape 2 t t' (k₁ + K.D.consts.lift) (k₂ + 2 ^ (K.D.comb 0).shape.columns))
    (l := [(30, [(startOf (K.D.comb 0).shape t).1.val]), (31, [(startOf (K.D.comb 0).shape t).2.val])]) (by simp)
  have M : Meets C K.D.consts _ 5 := fun s => by obtain ⟨_, _, z, -⟩ := s [] _ _ _ _ _ _ ht ht' h1 h2 P (fun _ => ⟨rfl, rfl⟩); cases z
  refine spec_mono (call_items g f r (i := 5) (kp := [.number 0]) (few _ (by decide)) rfl hj _ hc (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨in_both hb,
    by
      split <;> rename_i c; · nofun
      simpa [In, laid, List.lookup, Dump.begun, Start, -CharP.cast_eq_zero] using hs (by simpa using c)⟩, in_points p (rows_length ..) P⟩) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu)
    fun y ⟨l, k, h3, h4, _⟩ => ⟨h3 rfl, k.num 0 (by simp), ?_⟩
  obtain ⟨_, ⟨_, rfl, u0, _, rfl, e0, u1, _, rfl, e1, rfl⟩, s⟩ := h4 M
  obtain ⟨X, ZZ, z, d, -⟩ := s _ _ _ _ _ _ ht ht' h1 h2 P fun _ => ⟨rfl, rfl⟩
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨X, ZZ, z.2.1, val_inj z.2.2.1 ▸ e0, val_inj z.2.2.2 ▸ e1, d⟩

theorem run7 (hj : j.val = 11) {t k₁ A E v} (ht : Begun 1 (K.D.comb 0).shape C.G t) (hb : Both K m) (hs : Sum4 K m v E) (h1 : k₁ < C.n) (h0 : k₁ ≠ 0) (E0 : E ≠ 0) (o : Over E A v)
    (st : Start K m 6 (startOf (K.D.comb 0).shape t)) (p : Points K m (rowsFor C (K.D.comb 0).shape 1 t t k₁ k₁)) (hu : u₀ ∈ K.D.highs 7 := by exact zero_high (by decide)) :
    curve.Curve.call c j m tb (a, b) out ⦃ y => let B := (2 * k₁ : C.S) • C.G
      y.1 = true ∧ Constant K.D y.2.1 K.free u₀ ∧ slotOf y.2.1 17 = slotOf m 17 ∧ slotOf y.2.1 18 = slotOf m 18 ∧ Both K y.2.1 ∧ (∀ Z q, Scale K m Z q → Scale K y.2.1 Z q) ∧
      ∃ u X ZZ : C.F, slotOf y.2.1 19 = u.val ∧ slotOf y.2.1 20 = ZZ.val ∧ El K y.2.1 2 2 X ∧ El K y.2.1 1 4 ZZ ∧
        Decides (A + B) X ZZ ∧ (ZZ = 0 → (u = 0 → A = B) ∧ (u ≠ 0 → A + B = 0)) ⦄ := by
  have P := pts_picked (t := t) (q := rowsFor C (K.D.comb 0).shape 1 t t k₁ k₁) (l := [(20, [v.1.val]), (21, [v.2.val]), (22, [(E ^ 2).val]), (23, [(E ^ 3).val]),
    (30, [(startOf (K.D.comb 0).shape t).1.val]), (31, [(startOf (K.D.comb 0).shape t).2.val])]) (by simp)
  have M : Meets C K.D.consts _ 7 := fun s => by obtain ⟨_, _, _, z, -⟩ := s [] _ _ _ _ _ ht P ⟨rfl, rfl⟩ h1 h0 E0 o ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; cases z
  refine spec_mono (call_items g f r (i := 7) (kp := [Item.number 0, .number 1] ++ Dump.both ++ Dump.scale) (few _ (by decide)) rfl hj _ hc (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨in_both hb,
    by simpa [In, laid, List.lookup, Dump.result, Sum4, -CharP.cast_eq_zero] using hs⟩, by simpa [In, laid, List.lookup, Dump.begun, Start, -CharP.cast_eq_zero] using st⟩,
    in_points p ((rows_length ..).trans (one_mul _)) P⟩) nofun (.inl rfl) (.inl rfl) ho (.inl M) hu) fun y ⟨l, k, h3, h4, _⟩ => ?_
  obtain ⟨_, ⟨_, rfl, _, rfl, u0, _, rfl, e0, u1, _, rfl, e1, rfl⟩, s⟩ := h4 M
  obtain ⟨u, X, ZZ, z, w⟩ := s _ _ _ _ _ ht P ⟨rfl, rfl⟩ h1 h0 E0 o ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  simp only [nil_out l ho, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.reduceAdd] at z
  exact ⟨st_zero z.1, h3 rfl, k.num 0 (by simp), k.num 1 (by simp), k.both (fun _ h => by simp [h]) hb, fun _ _ => k.scale (fun _ h => by simp [h]),
    u, X, ZZ, z.2.1, z.2.2.1, val_inj z.2.2.2.1 ▸ e0, val_inj z.2.2.2.2 ▸ e1, w⟩

end NistP.Small.Aeneas
