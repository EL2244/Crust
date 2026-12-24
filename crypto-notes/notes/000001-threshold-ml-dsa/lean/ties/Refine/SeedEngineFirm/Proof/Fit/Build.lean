import Refine.SeedEngineFirm.Proof.Fit.Agree
import Refine.SeedEngine.Proof.Plan.Vecs
import Refine.SeedEngine.Proof.Plan.Consts
/-! # How a chart is made, and the comparison of two vectors -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
variable {t : keys.Terms} {ring : program.Ring} {count : Usize} {A R : Type} [CommRing A] [CommRing R]

/-- The ring R of the claims over the ring A of the points, where an element has D coefficients. -/
structure Reading (t : keys.Terms) (ring : program.Ring) (count : ℕ) (A R : Type) [CommRing A] [CommRing R] where
  x : ℕ → A
  pick : Weights → A
  ι : A →+* R
  z : R
  D : ℕ
  val : Vec → List R
  wrap : List R → Vec
  free : ∀ c, joinOn ι z D c = 0 → ∀ i < D, c i = 0
  pos : 0 < D
  apart : Apart x (range t.n.val)
  holder : ∀ j, pick (holderAt (degreeOf t) j) = x j
  share : ∀ P a j, pick (sharesAt t P a j) = share x P (pick a) j
  lie : ∀ S y, Lie t ring count S y ↔ OnCurve (fun l => ι (x l)) t.f.val count S fun l => val (y l)
  comb : ∀ (P : Finset ℕ) w y, combine ring count P w y = wrap ((List.range count).map fun i => ∑ j ∈ P, ι (pick (w j)) * (val (y j)).getD i 0)
  back : ∀ l, val (wrap l) = l ∧ (wrap l).There
variable (G : Reading t ring count.val A R)
/-- The elements with the coefficients u. -/
def Reading.of (u : ℕ → A) (i : ℕ) : R := joinOn G.ι G.z G.D fun c => u (G.D * i + c)
def Reading.Shows (y : Vec) (u : ℕ → A) : Prop := ∀ i < count.val, (G.val y).getD i 0 = G.of u i
theorem place_lt {D c i n : ℕ} (hi : i < n) (hc : c < D) : D * i + c < D * n := by nlinarith
theorem all_places {D n : ℕ} (h : 0 < D) {p : ℕ → Prop} : (∀ i < n, ∀ c < D, p (D * i + c)) ↔ ∀ j < D * n, p j :=
  ⟨fun k j hj => Nat.div_add_mod j D ▸ k _ (Nat.div_lt_of_lt_mul hj) _ (Nat.mod_lt _ h), fun k _ hi _ hc => k _ (place_lt hi hc)⟩

def Reading.chart (len : ℕ) (hl : len = G.D * count.val) (Exact : Prop) (Has : store.Data → (ℕ → A) → Prop)
    (congr : ∀ d u v, Has d u → (∀ i < len, u i = v i) → Has d v)
    (has : ∀ d y, IsVec (degreeOf t) (degreeOf t) ring count.val d y → y.There → ∃ u, Has d u ∧ G.Shows y u)
    (through : ∀ a (H U : U32) (d : Slice store.Data) (v : ℕ → ℕ → A), Setting t (ring = .Residue) a H.val U.val → 0 < (listed H.val).length →
      List.Forall₂ (fun z l => Has z (v l)) d.val (listed H.val) → firm.fit.through t ring count H d U a ⦃ r =>
        IsVec (degreeOf t) (degreeOf t) ring count.val r
          (G.wrap ((List.range count.val).map (G.of fun i => lagr G.x (members U.val) (G.pick (pointAt t a)) (v · i)))) ⦄)
    (differs : ∀ a b u v, Has a u → Has b v → firm.fit.differs ring count a b ⦃ Gap (fun i => u i ≠ v i) len Exact ⦄) : Chart t ring count A where
  x := G.x
  pick := G.pick
  len := len
  Exact := Exact
  Has := Has
  Shows := G.Shows
  apart := G.apart
  holder := G.holder
  has := has
  lie S y v hS h := by
    rw [G.lie, hl, ← all_places G.pos]
    refine forall₂_congr fun i hi => ?_
    rw [← curve_join G.free (G.apart.mono (members_range hS)) fun l c => v l (G.D * i + c)]
    exact curve_congr fun l hl => h l hl i hi
  through a H U d v S h0 hd := spec_mono (through a H U d v S h0 hd) fun r hr => by
    refine ⟨?_, fun y hy => ?_⟩
    · obtain ⟨u, h1, h2⟩ := has _ _ hr (G.back _).2
      refine congr _ _ _ h1 (hl ▸ (all_places G.pos).1 fun i hi => joinOn_inj G.free ((h2 i hi).symm.trans ?_))
      rw [(G.back _).1, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]; rfl
    · rw [G.comb, List.map_congr_left fun i hi => ?_]
      · exact hr
      rw [sum_congr rfl fun j hj => by rw [hy j hj i (List.mem_range.1 hi), G.share, Reading.of], joinOn_sum]; rfl
  differs := differs

theorem joinOn_one (c : ℕ → R) : joinOn (RingHom.id R) 0 1 c = c 0 := by simp [joinOn]
theorem free_one (c : ℕ → R) (h : joinOn (RingHom.id R) 0 1 c = 0) (i : ℕ) (hi : i < 1) : c i = 0 := by
  rwa [joinOn_one, ← show i = 0 by omega] at h
theorem getD_map {T : Type} [Inhabited T] (f : T → R) {l : List T} {i : ℕ} (h : i < l.length) : (l.map f).getD i 0 = f l[i]! := by
  simp [List.getD_eq_getElem?_getD, h]
theorem Cells.congr {T B : Type} [Inhabited T] {Is : T → B → Prop} {l n u v} (h : Cells Is l n u) (e : ∀ i < n, u i = v i) : Cells Is l n v :=
  ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem all_of {T : Type} [Inhabited T] {l : List T} {p : T → Prop} (h : ∀ i < l.length, p l[i]!) : ∀ a ∈ l, p a := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simpa only [getElem!_pos l i hi] using h i hi
theorem at_mem {T : Type} [Inhabited T] {l : List T} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by rw [getElem!_pos l i h]; exact List.getElem_mem h

/-! ## Points are apart -/
theorem apart_nat {p : ℕ} [Fact p.Prime] (hp : 40 < p) {n : ℕ} (hn : n ≤ 31) : Apart (fun j => ((j + 1 : ℕ) : ZMod p)) (range n) := fun i hi j hj ne => by
  have := mem_range.1 hi
  have := mem_range.1 hj
  refine (sub_ne_zero.2 fun e => ne ?_).isUnit
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega
theorem apart_E (h : Valid t) : Apart (pointE (degreeOf t)) (range t.n.val) := fun i hi j hj ne => by
  have := mem_range.1 hi
  have := mem_range.1 hj
  have := sizes h
  exact unit_K.2 (sub_ne_zero.2 fun e => ne (by have := inE_inj (degree_of h).1 (by omega) (by omega) e; omega))
theorem apart_Z (h : Valid t) {n : ℕ} (h1 : 1 ≤ n) : Apart (pointZ (degreeOf t) n) (range t.n.val) := fun i hi j hj ne => by
  have := mem_range.1 hi
  have := mem_range.1 hj
  have := sizes h
  exact unit_digitsZ (degree_of h).1 h1 (by omega) (by omega) (by omega)

/-! ## The comparison -/
/-- The bits of a word that count. -/
def counted : program.Ring → ℕ
  | .Z n | .L n => n.val
  | _ => 64
theorem differs_spec (W : Words64) (a b : store.Data) {m : ℕ} (hn : ∀ n, ring = .Z n ∨ ring = .L n → n.val < 64) (hc : count.val < cap)
    (h1 : (rowOf a).length = (rowOf b).length) (h1' : (rowOf b).length < 2 ^ 60) (h2 : (wordsOf a).length = m * ((count.val + 63) / 64))
    (h2' : (wordsOf b).length = m * ((count.val + 63) / 64)) (h3 : (flatOf a).length = (flatOf b).length) (h3' : (flatOf b).length < 2 ^ 60)
    (h4 : ring = .K → count.val ≤ (ksOf a).length ∧ count.val ≤ (ksOf b).length) :
    let w := (count.val + 63) / 64
    let F1 := Finds (fun i => ((rowOf a)[i]!).val % 2 ^ counted ring ≠ ((rowOf b)[i]!).val % 2 ^ counted ring) (rowOf a).length
    let F2 := Finds (fun p => ∃ c < m, bit (wordsOf a) (64 * (c * w) + p) ≠ bit (wordsOf b) (64 * (c * w) + p)) (64 * w)
    let F3 := if ring = .K then Finds (fun i => (ksOf a)[i]! ≠ (ksOf b)[i]!) count.val else Finds (fun i => (flatOf a)[i]! ≠ (flatOf b)[i]!) (flatOf a).length
    firm.fit.differs ring count a b ⦃ r => if r = none then F1 r ∧ F2 r ∧ F3 r else F1 r ∨ F2 r ∨ F3 r ⦄ := by
  intro w F1 F2 F3
  have := umax W
  have := cap_eq
  unfold firm.fit.differs
  step with row_spec a (by omega) as ⟨u, hu⟩
  step with row_spec b (by omega) as ⟨v, hv⟩
  have mask : firm.fit.mask ring core.num.U64.MAX ⦃ r => r.val = 2 ^ counted ring - 1 ⦄ := by
    cases ring <;> first | exact mask_spec _ (hn _ (.inl rfl)) | exact mask_spec _ (hn _ (.inr rfl)) | exact (spec_ok _).2 (by decide)
  step with mask as ⟨bits, hb⟩
  step with differs_wide_spec u.deref v.deref bits hb (by simp [hu, hv, h1]) as ⟨o, ho⟩
  simp only [deref_val, hu, hv] at ho
  cases o
  swap
  · exact (spec_ok _).2 (by simpa using .inl ho)
  step as ⟨s, hs⟩
  step as ⟨s', hs'⟩
  step as ⟨i, hi⟩
  have hi : i.val = w := by simpa using hi
  step with differs_bits_spec W s s' i (m := m) (by rw [hs, hi, h2]) (by rw [hs', hi, h2']) (by omega) as ⟨o', ho'⟩
  rw [hs, hs', hi] at ho'
  cases o'
  swap
  · exact (spec_ok _).2 (by simpa using .inr (.inl ho'))
  have last {r} (h : F3 r) : if r = none then F1 r ∧ F2 r ∧ F3 r else F1 r ∨ F2 r ∨ F3 r := by
    split
    · subst r; exact ⟨ho, ho', h⟩
    · exact .inr (.inr h)
  simp only [ringEq_eq, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i c
  · step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    exact spec_mono (differs_k_spec p q count (hp ▸ (h4 c).1) (hq ▸ (h4 c).2)) fun r hr => last (by simpa only [F3, if_pos c, ← hp, ← hq] using hr)
  · step with flat_spec a (by omega) as ⟨p, hp⟩
    step with flat_spec b (by omega) as ⟨q, hq⟩
    exact spec_mono (differs_values_spec p.deref q.deref (by simp [hp, hq, h3])) fun r hr =>
      last (by simpa only [F3, if_neg c, ← hp, ← hq, deref_val] using hr)
theorem finds_nil {bad} {r : Option Usize} (h : r ≠ none) : ¬ Finds bad 0 r := by cases r <;> simp_all [Finds]
theorem finds_false {bad n} {r : Option Usize} (h : r ≠ none) (no : ∀ i, ¬ bad i) : ¬ Finds bad n r := by cases r <;> simp_all [Finds]
theorem Finds.gap {bad bad' : ℕ → Prop} {n r} {E : Prop} (h : Finds bad n r) (e : ∀ i < n, bad i ↔ bad' i) : Gap bad' n E r := by
  cases r
  · exact fun i hi c => h i hi ((e i hi).2 c)
  · exact ⟨_, h.1, (e _ h.1).1 h.2, fun _ => rfl⟩
/-- Vectors of residues, of words, of elements of K, and of planes. -/
theorem differs_flat (W : Words64) {B : Type} {Is : U32 → B → Prop} (inj : ∀ a b x y, Is a x → Is b y → (a = b ↔ x = y)) {a b : store.Data} {len u v}
    (hr : (∀ n, ring ≠ .Z n ∧ ring ≠ .L n) ∧ ring ≠ .K) (hc : count.val < cap) (hl : len < 2 ^ 60) (ha : rowOf a = [] ∧ wordsOf a = [] ∧ Cells Is (flatOf a) len u)
    (hb : rowOf b = [] ∧ wordsOf b = [] ∧ Cells Is (flatOf b) len v) : firm.fit.differs ring count a b ⦃ Gap (fun i => u i ≠ v i) len True ⦄ := by
  refine spec_mono (differs_spec W a b (m := 0) (fun n c => (c.elim (hr.1 n).1 (hr.1 n).2).elim) hc (by simp [ha.1, hb.1]) (by simp [hb.1]) (by simp [ha.2.1])
    (by simp [hb.2.1]) (by rw [ha.2.2.1, hb.2.2.1]) (by rwa [hb.2.2.1]) fun c => absurd c hr.2) fun r h => ?_
  rw [if_neg hr.2, ha.2.2.1, ha.1] at h
  refine Finds.gap (bad := fun i => (flatOf a)[i]! ≠ (flatOf b)[i]!) ?_ fun i hi => (inj _ _ _ _ (ha.2.2.2 i hi) (hb.2.2.2 i hi)).not
  split at h
  · exact h.2.2
  · exact (h.resolve_left (finds_nil ‹_›)).resolve_left (finds_false ‹_› (by simp))
theorem differs_row (W : Words64) {a b : store.Data} {len} (hn : ∀ n, ring = .Z n ∨ ring = .L n → n.val < 64) (hr : ring ≠ .K) (hc : count.val < cap)
    (hl : len < 2 ^ 60) (ha : wordsOf a = [] ∧ flatOf a = [] ∧ (rowOf a).length = len) (hb : wordsOf b = [] ∧ flatOf b = [] ∧ (rowOf b).length = len) :
    firm.fit.differs ring count a b ⦃ Finds (fun i => ((rowOf a)[i]!).val % 2 ^ counted ring ≠ ((rowOf b)[i]!).val % 2 ^ counted ring) len ⦄ := by
  refine spec_mono (differs_spec W a b (m := 0) hn hc (by rw [ha.2.2, hb.2.2]) (by rwa [hb.2.2]) (by simp [ha.1]) (by simp [hb.1])
    (by rw [ha.2.1, hb.2.1]) (by simp [hb.2.1]) fun c => absurd c hr) fun r h => ?_
  rw [if_neg hr, ha.2.2, ha.2.1] at h
  split at h
  · exact h.1
  · exact h.resolve_right fun k => k.elim (finds_false ‹_› (by simp)) (finds_nil ‹_›)
theorem differs_K (W : Words64) (hc : count.val < cap) (a b : alloc.vec.Vec k.K) {u v} (ha : Cells (elK · = ·) a.val count.val u)
    (hb : Cells (elK · = ·) b.val count.val v) : firm.fit.differs .K count (.K a) (.K b) ⦃ Gap (fun i => u i ≠ v i) count.val True ⦄ := by
  refine spec_mono (differs_spec W (.K a) (.K b) (m := 0) nofun hc rfl (by simp [rowOf, wideOf, lsOf, largeOf]) (by simp [wordsOf]) (by simp [wordsOf]) rfl
    (by simp [flatOf, residuesIn, fsOf, psOf]) fun _ => ⟨ha.1.ge, hb.1.ge⟩) fun r h => ?_
  rw [if_pos rfl] at h
  refine Finds.gap (bad := fun i => a.val[i]! ≠ b.val[i]!) ?_ fun i hi => by rw [← ha.2 i hi, ← hb.2 i hi]; exact elK_inj.ne_iff.symm
  split at h
  · exact h.2.2
  · exact (h.resolve_left (finds_nil ‹_›)).resolve_left (finds_false ‹_› (by simp))
theorem differs_planes (W : Words64) {m : ℕ} (hm : Degree m) (hc : count.val < cap) (a b : alloc.vec.Vec U64) {x y} (ha : Planes m m count.val a.val x)
    (hb : Planes m m count.val b.val y) :
    firm.fit.differs .Bit count (.Words a) (.Words b) ⦃ Gap (fun i => x.getD i 0 ≠ y.getD i 0) count.val True ⦄ := by
  refine spec_mono (differs_spec W (.Words a) (.Words b) (m := m) nofun hc rfl (by simp [rowOf, wideOf, lsOf, largeOf]) ha.1 hb.1 rfl
    (by simp [flatOf, residuesIn, fsOf, psOf]) nofun) fun r h => ?_
  rw [if_neg (show program.Ring.Bit ≠ .K from nofun)] at h
  have key {p} (hp : p < 64 * ((count.val + 63) / 64)) : (∃ c < m, bit a.val (64 * (c * ((count.val + 63) / 64)) + p) ≠
      bit b.val (64 * (c * ((count.val + 63) / 64)) + p)) ↔ x.getD p 0 ≠ y.getD p 0 := by
    rw [← ha.lane_getD hp, ← hb.lane_getD hp, ← not_iff_not, not_not]
    push Not
    exact ⟨fun k => sum_congr rfl fun c hc => by rw [k c (mem_range.1 hc)], Rings.bits_of_sum hm⟩
  cases r
  · rw [if_pos rfl] at h
    exact fun i hi c => h.2.1 i (by omega) ((key (by omega)).2 c)
  · rw [if_neg nofun] at h
    obtain ⟨h1, h2⟩ := (h.resolve_left (finds_nil nofun)).resolve_right (finds_nil nofun)
    refine ⟨_, not_le.1 fun c => (key h1).1 h2 ?_, (key h1).1 h2, fun _ => rfl⟩
    rw [List.getD_eq_default _ _ (by rw [ha.length]; omega), List.getD_eq_default _ _ (by rw [hb.length]; omega)]

end Refine.SeedEngineFirm.Proof.Fit
