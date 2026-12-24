import NistP.Small.Aeneas.Glue.Call
import NistP.Small.Aeneas.Glue.Lay
/-! # The test on the curve, and the comb of a point seen once -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
open Expect (places)
variable {C : Curve} {K : Kit C} {L : Usize}

def fineOnce (D : Dump) : Prop := (D.comb 2).shape.count = 1 ∧ (D.comb 2).shape.join = 0 ∧ D.made ≤ 10000 ∧ 0 < D.form.entry ∧ (D.comb 2).at'.getD 0 0 ≤ (D.comb 2).at'.getD 1 0 ∧
  Seam.size D 2 0 = 32 ∧ (D.comb 2).at'.getD 0 0 ≤ Seam.words D 2 ∧ ∀ j < 32, inside D (D.made + j) ∧ inside D (D.made + 32 + j)
instance (D) : Decidable (fineOnce D) := by unfold fineOnce; infer_instance

theorem Shaped.at_spec {D i h s} (x : Shaped D i h s) (jn : (D.comb i).shape.join = 0) (j : Usize) (hj : j.val < 18) : s.at.index_usize j ⦃ r => r.val = (D.comb i).at'.getD j.val 0 ⦄ := by
  have := s.at.property
  step*
  have e := congrArg (·.getD j.val 0) x.at'
  simp only [padded, if_pos jn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show j.val < s.at.val.length by scalar_tac), Option.map_some, Option.getD_some, List.getElem?_append,
    List.getElem?_replicate] at e
  rw [r_post, e, List.getD_eq_getElem?_getD]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; split <;> rfl

theorem entries_spec (f : Fine K) {i h s} (x : Shaped K.D i h s) (jn : (K.D.comb i).shape.join = 0) (en : 0 < K.D.form.entry) (k : Usize) (hk : k.val < 17)
    (mono : (K.D.comb i).at'.getD k.val 0 ≤ (K.D.comb i).at'.getD (k.val + 1) 0) : comb.Field.entries K.f s k ⦃ r => r.val = Seam.size K.D i k.val ⦄ := by
  have := f.entry
  unfold comb.Field.entries
  step as ⟨j, hj⟩
  step with Shaped.at_spec x jn as ⟨a, ha⟩
  step with Shaped.at_spec x jn as ⟨b, hb⟩
  rw [hj] at ha
  step*
  simp_all [Seam.size]

theorem setSlice_tail {α} (u s : List α) {off} (h : s.length = u.length - off) : u.setSlice! off s = u.take off ++ s := by
  rw [List.setSlice!, h, min_self, List.take_of_length_le h.le, List.drop_of_length_le (by omega), List.append_nil]

theorem write_entry_spec (f : Fine K) {i h s} (hs : Shaped K.D i h s) (jn : (K.D.comb i).shape.join = 0) (en : 0 < K.D.form.entry) {k q x y : Usize} (hk : k.val < 17) {m} {u : Slice U64}
    (mono : (K.D.comb i).at'.getD k.val 0 ≤ (K.D.comb i).at'.getD (k.val + 1) 0) (ol : (K.D.comb i).at'.getD k.val 0 ≤ u.length) {Q : List U64 → Prop}
    (h : ∀ (s1 : Slice U64) (z : Usize), s1.val = u.val.drop ((K.D.comb i).at'.getD k.val 0) → z.val = Seam.size K.D i k.val →
      field.Field.table K.f m ⟨x, 1#usize⟩ ⟨y, 1#usize⟩ s1 q z s.secret ⦃ s2 => s2.length = s1.length ∧ Q (u.val.take ((K.D.comb i).at'.getD k.val 0) ++ s2.val) ⦄) :
    comb.Field.write_entry K.f m s u (Array.make 4#usize [k, q, x, y]) ⦃ t => Q t.val ⦄ := by
  unfold comb.Field.write_entry comb.run
  step as ⟨_, z0⟩; step as ⟨_, z1⟩; step as ⟨_, z2⟩; step as ⟨_, z3⟩
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at z0 z1 z2 z3
  subst z0 z1 z2 z3
  step with Shaped.at_spec hs jn as ⟨off, hoff⟩
  step as ⟨s1, back, e1, _, hb⟩
  step with entries_spec f hs jn en as ⟨z, hz⟩
  refine spec_bind (h s1 z (hoff ▸ e1) hz) fun s2 ⟨l2, d⟩ => (spec_ok _).2 ?_
  rwa [hb, setSlice_tail _ _ (by rw [show s2.val.length = s1.val.length from l2, e1, List.length_drop]), hoff]

theorem six_at : sixPlaces.length = 32 ∧ sixPlaces.Nodup ∧ ∀ j < 32, sixPlaces[j]? = some (8 * (3 - j % 4) + if j < 16 then 7 - j / 4 % 4 else j / 4 % 4) := by decide +kernel

/-- The places are taken from both ends in turn. -/
def ends (k : ℕ) : ℕ := if k % 2 = 1 then 31 - k / 2 else k / 2
theorem ends_at : (∀ k < 32, ends k < 32 ∧ ∀ j < k, sixPlaces.getD (ends j) 0 ≠ sixPlaces.getD (ends k) 0) ∧ ∀ j < 32, ∃ k < 32, ends k = j := by decide +kernel

theorem once_tables (g : K.Good) (f : Fine K) (fo : fineOnce K.D) {s} (hs : Shaped K.D 2 1 s) (m) (t : Slice U64) (w : Seam.words K.D 2 ≤ t.length) {made : Usize} {base} (hm : made.val = base)
    (room : base ≤ 10000 ∧ ∀ j < 32, inside K.D (base + j) ∧ inside K.D (base + 32 + j))
    {l : List (C.F × C.F)} (len : 32 ≤ l.length) (h : ∀ j (hj : j < 32), El K m K.D.form.entryClass (base + j) l[j].1 ∧ El K m K.D.form.entryClass (base + 32 + j) l[j].2) :
    comb.Field.write_once K.f m s t made ⦃ t' => Done K 2 t.val ((places (K.D.comb 2).shape true).zip l) t'.val ⦄ := by
  obtain ⟨c1, jn, -, en, mono, sz, ol, -⟩ := fo
  obtain ⟨md, ins⟩ := room
  let Z (k : ℕ) : Entry C := ((0, sixPlaces.getD (ends k) 0), l.getD (ends k) (0, 0))
  unfold comb.Field.write_once comb.Field.write_once_loop
  refine loop.spec_decr_nat (fun x => 32 - x.1.start.val) (fun x => x.1.end = 32#usize ∧ x.1.start.val ≤ 32 ∧ Done K 2 t.val ((List.range x.1.start.val).map Z) x.2.val) _ _ _ ?_
    ⟨rfl, by simp, rfl, rfl, by simp⟩
  rintro ⟨it, u⟩ ⟨e, le, d⟩
  dsimp only at e le d ⊢
  unfold comb.Field.write_once_loop.body
  by_cases c : it.start.val < it.end.val
  · have lt : it.start.val < 32 := by simpa [e] using c
    have ul := d.1
    step as ⟨o, it', ho, he⟩
    obtain ⟨rfl, hi⟩ : o = some it.start ∧ it'.start.val = it.start.val + 1 := by simpa [c] using ho
    refine spec_bind (Pₘ := fun z : Usize => z.val = ends it.start.val) (by unfold ends comb.from_ends; step; split <;> step* <;> split <;> scalar_tac) fun p hp => ?_
    obtain ⟨pl, new⟩ := ends_at.1 _ lt
    rw [← hp] at pl
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨j, hj⟩; step as ⟨a2, ha2⟩; step as ⟨a3, ha3⟩
    refine spec_bind (Pₘ := fun z : Usize => z.val = if p.val < 16 then 7 - j.val else j.val) (by split <;> step* <;> split <;> scalar_tac) fun j1 hj1 => ?_
    have : j1.val < 8 := by split at hj1 <;> omega
    step as ⟨q, hq⟩; step as ⟨x, hx⟩; step as ⟨y0, hy0⟩; step as ⟨y, hy⟩
    have at' : sixPlaces.getD (ends it.start.val) 0 = q.val := by rw [← hp, List.getD_eq_getElem?_getD, six_at.2.2 _ pl, Option.getD_some, hq, ha3, ha2, ha, hj1, hj, hb]
    have item : Z it.start.val = ((0, q.val), l[p.val].1, l[p.val].2) := by simp only [Z, at']; rw [← hp, List.getD_eq_getElem _ _ (pl.trans_le len)]
    obtain ⟨hu, hv⟩ := h p.val pl
    have q32 : q.val < Seam.size K.D 2 0 := by omega
    refine spec_bind (write_entry_spec f hs jn en (k := 0#usize) (by decide) mono (ol.trans (w.trans ul.ge)) (Q := Done K 2 t.val ((List.range (it.start.val + 1)).map Z))
      fun s1 z e1 hz => ?_) fun _ d => (spec_ok _).2 ⟨he.trans e, by dsimp only; omega, hi ▸ d, by dsimp only; omega⟩
    rw [hs.secret, List.range_succ, List.map_append, List.map_singleton, item]
    exact spec_mono (lay_step g.lays (i := 2) (by decide) d w (k := 0) (by rw [f.tables (by decide)]; simp [c1]) (e := q) (x := ⟨x, 1#usize⟩) (n := ⟨y, 1#usize⟩) q32 hz rfl rfl
      (inside_of (by rw [hx, hm]; exact (ins _ pl).1)) (inside_of (by rw [hy, hy0, hm]; exact (ins _ pl).2)) ol
      (fun _ hz z => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz; exact absurd ((Prod.mk.inj z).2.trans at'.symm) (new j (List.mem_range.1 hj))) e1
      (by rw [hx, hm]; exact hu) (by rw [hy, hy0, hm]; exact hv)) fun s2 ⟨l2, _, d2⟩ => ⟨l2, d2 fun _ => Seam.mem_places (by omega) q32⟩
  · step*
    refine ⟨d.1, d.2.1, fun x hx => d.2.2 x ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have j32 : j < 32 := by simp [places, six_at.1] at hj; omega
    obtain ⟨k, hk, rfl⟩ := ends_at.2 j j32
    exact List.mem_map.2 ⟨k, List.mem_range.2 (by scalar_tac), by simp [Z, places, six_at.1, j32, j32.trans_le len]⟩

def Both (K : Kit C) (m : machine.Memory) : Prop := El K m K.D.zeros 0 0 ∧ El K m 0 1 1
/-- The start q of a point seen once, with Z² and Z³. -/
def Scale (K : Kit C) (m : machine.Memory) (Z : C.F) (q : C.F × C.F) : Prop := El K m 1 12 q.1 ∧ El K m 1 13 q.2 ∧ El K m 1 10 (Z ^ 2) ∧ El K m 1 11 (Z ^ 3)
def InPlane (K : Kit C) (m : machine.Memory) (σ η t H : C.F) : Prop :=
  if K.D.windows ≠ 0 then El K m 0 2 σ ∧ El K m 0 3 η ∧ El K m 0 6 t ∧ El K m 0 7 H else El K m K.D.narrow 20 σ ∧ El K m K.D.narrow 21 η ∧ El K m K.D.narrow 22 t ∧ El K m K.D.narrow 23 H
theorem out_plane {m v} (h : Out K m K.D.plane v) : ∃ σ η t H : C.F, v = [[σ.val], [η.val], [t.val], [H.val]] ∧ InPlane K m σ η t H := by
  unfold InPlane; unfold Dump.plane at h
  split at h <;> rename_i c <;> simp only [c, if_true, if_false, ne_eq, not_false_eq_true] <;>
    obtain ⟨_, _, rfl, p0, _, _, rfl, p1, _, _, rfl, p2, _, _, rfl, p3, rfl⟩ := h <;> exact ⟨_, _, _, _, rfl, p0, p1, p2, p3⟩

theorem val_eq {u v : C.F} (h : [u.val] = [v.val]) : u = v := ZMod.val_injective _ (List.singleton_injective h)

theorem on_curve (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {j : Usize} (hj : j.val = 13) {m} (tb) (hc : Constant K.D m K.free)
    (hx : slotOf m 17 < C.p) (hy : slotOf m 18 < C.p) (hb : slotOf m 20 = (4 * C.b : C.F).val) : curve.Curve.step c j m tb ⦃ m' => Constant K.D m' K.free ∧ Both K m' ∧
      slotOf m' 19 = slotOf m 19 ∧ (slotOf m' 20 = 0 ↔ ∃ P : C.Point, IsAff P (slotOf m 17 : C.F) (slotOf m 18)) ∧
      ∃ σ η t H, InPlane K m' σ η t H ∧ ∀ P : C.Point, IsAff P (slotOf m 17 : C.F) (slotOf m 18) → Opened K.D.consts P σ η t H ⦄ := by
  refine step_of fun a b out _ _ ho => ?_
  have me : Meets C K.D.consts (fun h => [slotOf m (h + 7)]) 9 := fun h => by obtain ⟨_, _, _, _, z, -⟩ := h [] _ _ hx hy rfl rfl (congrArg ([·]) hb); cases z
  refine spec_mono (call_items g f r (i := 9) (few _ (by decide)) (kp := [.number 0, .number 1, .number 2]) rfl hj (fun h => [slotOf m (h + 7)]) hc
    (by simp only [List.forall_mem_cons, In]; exact ⟨trivial, trivial, trivial, nofun⟩) nofun (.inl rfl) (.inl rfl) (by simp [ho]) (.inl me)) fun y ⟨l, s, k, v, _⟩ => ?_
  obtain ⟨_, ⟨_, rfl, u, _, rfl, e0, u', _, rfl, e1, pl⟩, v⟩ := v me
  replace pl := out_plane pl
  obtain ⟨_, _, _, _, rfl, pl⟩ := pl
  obtain ⟨σ, η, t, H, v, en⟩ := v _ _ hx hy rfl rfl (congrArg ([·]) hb)
  rw [List.length_eq_zero_iff.1 (show y.2.2.val.length = 0 by simpa [ho] using l)] at v
  simp only [bl, shown, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true] at v
  obtain ⟨-, v2, v0, v1, w0, w1, w2, w3⟩ := v
  obtain rfl : u = 0 := (ZMod.val_eq_zero _).1 v0
  obtain rfl : u' = 1 := ZMod.val_injective _ (v1.trans (ZMod.val_one _).symm)
  refine ⟨k rfl, ⟨e0, e1⟩, s.slot (by simp [Dump.cells, t0]), ?_, σ, η, t, H,
    ZMod.val_injective _ w0 ▸ ZMod.val_injective _ w1 ▸ ZMod.val_injective _ w2 ▸ ZMod.val_injective _ w3 ▸ pl, en⟩
  have four : (4 : C.F) ≠ 0 := by rw [show (4 : C.F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne two_ne
  rw [show slotOf y.2.1 20 = _ from v2, ZMod.val_eq_zero, offBy, mul_eq_zero, or_iff_right four, sub_eq_zero]
  exact ⟨Curve.exists_isAff_of_eqn, fun ⟨_, h⟩ => h.eqn⟩

theorem out_pairs {m c a b tail} : ∀ (js : List ℕ) (l : List (C.F × C.F)) {rest}, l.length = js.length →
    Out K m (js.flatMap (fun j => [Dump.Item.element (a + j) c 0, .element (b + j) c 0]) ++ tail) (listed l ++ rest) →
    List.Forall₂ (fun j q => El K m c (a + j) q.1 ∧ El K m c (b + j) q.2) js l ∧ Out K m tail rest
  | [], [], _, _, h => ⟨.nil, h⟩
  | j :: js, q :: l, _, e, ⟨u, _, e1, hu, v, _, e0, hv, h⟩ => by
    subst e0
    simp only [listed, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, and_true] at e1
    obtain ⟨e1, e2, rfl⟩ := e1
    obtain ⟨x, y⟩ := out_pairs js l (Nat.succ.inj e) h
    exact ⟨.cons ⟨ZMod.val_injective _ e1 ▸ hu, ZMod.val_injective _ e2 ▸ hv⟩ x, y⟩

theorem once_comb (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {j : Usize} (hj : j.val = 14) {m} (tb) (hc : Constant K.D m K.free) (hb : Both K m)
    (hf : 0 < slotOf m 19 ∧ slotOf m 19 < C.p) {P : C.Point} (hP : P ≠ 0) {σ η t H} (pl : InPlane K m σ η t H) (en : Opened K.D.consts P σ η t H) :
    curve.Curve.step c j m tb ⦃ m' => Constant K.D m' K.free ∧ ∃ Z l, Z ≠ 0 ∧
      List.Forall₂ (fun a q => Over Z (entryOf (K.D.comb 2).shape P a) q) (places (K.D.comb 2).shape true ++ [((K.D.comb 2).shape.count, 0)]) l ∧ (∀ q ∈ l.getLast?, Scale K m' Z q) ∧
      ∃ len : 32 ≤ l.length, ∀ j (hj : j < 32), El K m' K.D.form.entryClass (K.D.made + j) l[j].1 ∧ El K m' K.D.form.entryClass (K.D.made + 32 + j) l[j].2 ⦄ := by
  refine step_of fun a b out _ _ ho => ?_
  let ι := laid [(40, [σ.val]), (41, [η.val]), (42, [t.val]), (43, [H.val])] fun _ => [slotOf m 19]
  have fa : Factor C ι 2 := fun _ => ⟨_, rfl, hf⟩
  have me : Meets C K.D.consts ι 10 := fun h => by
    obtain ⟨_, _, _, _, _, e⟩ := h [] P _ _ _ _ hP en ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fa
    cases e
  refine spec_mono (call_items g f r (i := 10) (few _ (by decide)) (kp := Dump.both) rfl hj ι hc
    (by by_cases c : K.D.windows = 0 <;> simpa [c, Dump.both, Dump.plane, In, ι, laid, List.lookup, Both, InPlane, and_assoc, -CharP.cast_eq_zero] using And.intro hb pl) nofun (.inl rfl) (.inl rfl) (by simp [ho]) (.inl me)) fun y ⟨l, s, k, v, _⟩ => ⟨k rfl, ?_⟩
  obtain ⟨v, o, e⟩ := v me
  obtain ⟨Z, _, z0, -, ⟨l', hl, rfl⟩, e⟩ := e P _ _ _ _ hP en ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fa
  rw [List.length_eq_zero_iff.1 (show y.2.2.val.length = 0 by simpa [ho] using l)] at e
  have len : l'.length = 33 := hl.length_eq.symm.trans (by simp [places, six_at.1])
  obtain ⟨l, q, rfl⟩ := (List.eq_nil_or_concat' l').resolve_left (by rintro rfl; cases len)
  obtain rfl : v = listed l ++ [[q.1.val], [q.2.val], [(Z ^ 2).val], [(Z ^ 3).val]] := (List.cons.inj e).2.trans (by simp [listed])
  have len : l.length = 32 := by simpa using len
  obtain ⟨x, _, _, e1, h1, _, _, rfl, h2, _, _, rfl, h3, _, _, rfl, h4, -⟩ := out_pairs (List.range _) l (len.trans List.length_range.symm) o
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e1, e2, e3, e4, -⟩ := e1
  refine ⟨Z, _, z0, hl, ?_, by simp [len], fun j hj => ?_⟩
  · simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq, forall_eq']
    exact ⟨ZMod.val_injective _ e1 ▸ h1, ZMod.val_injective _ e2 ▸ h2, ZMod.val_injective _ e3 ▸ h3, ZMod.val_injective _ e4 ▸ h4⟩
  · simpa [List.getElem_append_left (len ▸ hj)] using x.get (i := j) (by simpa using hj) (len ▸ hj)

end NistP.Small.Aeneas
