import ExactSeeds.Robust.Proof.ProgressCourse
import ExactSeeds.Robust.Proof.AccountsAffine
import ExactSeeds.Robust.Proof.AccountsRows
import RobustTools.Proof.FormsAffine
/-! Progress: the items of an account, its caps, its rows and its summary. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open RobustTools (Quad Claim Checks Affine Lies veil)
open SeedEngine (Meets)
open Shares (Rg)
section Lists
variable {α β : Type}
theorem nodup_items (l : List α) (k : ℕ) (f : α → List β) (h : ∀ a, (f a).Nodup) :
    ((l.zipIdx k).flatMap fun y => (f y.1).map (y.2, ·)).Nodup := by
  induction l generalizing k with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.nodup_append]
    refine ⟨(h a).map fun _ _ e => (Prod.mk.inj e).2, ih _, fun y hy z hz e => ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨w, hw, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    have := List.le_snd_of_mem_zipIdx hw
    have := (Prod.mk.inj e).1
    omega
theorem card_index (l : List α) (q : α → Bool) (S : Finset ℕ) (h : ∀ n ∈ S, ∃ z, l[n]? = some z ∧ q z) : #S ≤ l.countP q := by
  induction l using List.reverseRecOn generalizing S with
  | nil => exact (card_eq_zero.2 (eq_empty_of_forall_notMem fun n hn => let ⟨_, e, _⟩ := h n hn; by simp at e)).le
  | append_singleton l a ih =>
    have k := ih (S.erase l.length) fun n hn => by
      obtain ⟨z, e, hz⟩ := h n (mem_of_mem_erase hn)
      have lt := (List.getElem?_eq_some_iff.1 e).1
      have ne := ne_of_mem_erase hn
      rw [List.length_append, List.length_singleton] at lt
      exact ⟨z, (List.getElem?_append_left (by omega)).symm.trans e, hz⟩
    rw [List.countP_append, List.countP_singleton]
    by_cases m : l.length ∈ S
    · obtain ⟨z, e, hz⟩ := h _ m
      obtain rfl : a = z := by simpa using e
      rw [if_pos hz, ← card_erase_add_one m]
      omega
    · rw [erase_eq_of_notMem m] at k
      omega
end Lists

section Projection
variable {X : Setup} (m : X.Mem) {c : Rg}
/-- The store with zeros on all addresses that the memory has not fixed. -/
def fixedPart (h : X.G.Store) : X.G.Store where
  wire c w s := if m.Out c w then h.wire c w s else 0
  mask x y s := if m.shown x.1 then h.mask x y s else 0
  blind x c i s := if m.shown x.1.1 then h.blind x c i s else 0
  word := h.word
  tally := h.tally
theorem match_fixed (h : X.G.Store) : Acc.Match m h (fixedPart m h) :=
  ⟨fun _ _ o => funext fun _ => (if_pos o).symm, fun _ o => ⟨funext₂ fun _ _ => (if_pos o).symm,
    fun _ => funext₃ fun _ _ _ => (if_pos o).symm⟩, rfl, rfl⟩
/-- A form on this part is a form on fixed addresses. -/
theorem forms_fixed {φ} (h : φ ∈ Acc.whole X.G c) : (fun v => φ (fixedPart m v)) ∈ X.G.forms m.Out m.shown c := by
  have z {F : X.G.Store → X.G.K c} (e : ∀ v, F v = 0) : F ∈ X.G.forms m.Out m.shown c := (funext e : F = 0) ▸ zero_mem _
  have r {F G : X.G.Store → X.G.K c} (k : X.G.Reads m.Out m.shown c G) (e : ∀ v, F v = G v) : F ∈ X.G.forms m.Out m.shown c :=
    (funext e : F = G) ▸ Submodule.subset_span k
  induction h using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul k _ _ a => exact Submodule.smul_mem _ k a
  | mem F k =>
    cases k with
    | one => exact r .one fun _ => rfl
    | wire w s =>
      by_cases o : m.Out c w
      exacts [r (.wire w s o) fun _ => congrArg _ (if_pos o), z fun _ => (congrArg _ (if_neg o)).trans (map_zero _)]
    | mask x y s =>
      by_cases o : m.shown x.1
      exacts [r (.mask x y s o) fun _ => congrArg _ (if_pos o), z fun _ => (congrArg _ (if_neg o)).trans (map_zero _)]
    | level x au t n s =>
      by_cases o : m.shown x.1
      exacts [r (.level x au t n s o) fun _ => if_pos o, z fun _ => if_neg o]
    | opened x au t s =>
      by_cases o : m.shown x.1
      exacts [r (.opened x au t s o) fun _ => if_pos o, z fun _ => if_neg o]
    | blind x i s =>
      by_cases o : m.shown x.1.1
      exacts [r (.blind x i s o) fun _ => if_pos o, z fun _ => if_neg o]
    | word n g e P σ j => exact r (.word n g e P σ j) fun _ => rfl
    | tally g P j => exact r (.tally g P j) fun _ => rfl
/-- The masks of an account are a linear function of the points on all masks. -/
def masksMap (j : X.G.H) (st : X.G.Dg) (S : X.G.accounts.Statement) (c : Rg) : (X.G.Cell → X.G.K c) →ₗ[X.G.K c] (RobustTools.Mask → X.G.K c) where
  toFun := Engine.masks j st S c
  map_add' a b := funext fun i => by cases i <;> simp only [Engine.masks, Pi.add_apply] <;> split_ifs <;> simp
  map_smul' k a := funext fun i => by cases i <;> simp only [Engine.masks, Pi.smul_apply, RingHom.id_apply] <;> split_ifs <;> simp
theorem emb_inj (c : Rg) : Injective (X.G.emb c) := by
  haveI : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
  cases c
  exacts [X.fits.engine.embeds, X.G.embP.injective, RingHom.injective (R := ZMod 8380417) X.G.embQ]
theorem elem_inj (e : X.G.Elem c) : Injective e.emb := by
  cases e
  exacts [emb_inj c, emb_inj c, emb_inj c, injective_id, injective_id]
end Projection

variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u : Y.G.Sight} {j : Y.G.H} {l : Y.G.Items ℕ} {c : Rg}
  {p : Y.G.Sight → (c : Rg) → Option (Y.G.Elem c) → Prop} {st g : Y.G.Dg} {t : Y.G.accounts.Talk} {S : Y.G.accounts.Statement}
/-- The items that meet the test belong to this message, and their rounds bear them. -/
def Current (J : Turn Y) (m : Y.X.Mem) (j : Y.G.H) (p : Y.G.Sight → (c : Rg) → Option (Y.G.Elem c) → Prop) : Prop :=
  ∀ z ∈ m.trail j, ∀ c i, p z.u c i → (z.u.seen 0).name = (J.b, 0) ∧ Bears z c i
theorem mem_items {y} : y ∈ m.items j p c ↔ ∃ z, (m.trail j)[y.1]? = some z ∧ p z.u c y.2 := by
  simp only [Mem.items, List.mem_flatMap, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨a, ha, e, he, ey⟩ => ?_, fun ⟨z, hz, hp⟩ => ⟨(z, y.1), List.mem_zipIdx_iff_getElem?.2 hz, y.2, hp, rfl⟩⟩
  subst ey
  exact ⟨a.1, List.mem_zipIdx_iff_getElem?.1 ha, he⟩
theorem items_has (k : Current J m j p) : ∀ c, ∀ y ∈ m.items j p c, m.Has Y.X.t j c y := fun c y hy => by
  obtain ⟨z, hz, hp⟩ := mem_items.1 hy
  have := (k z (List.mem_of_getElem? hz) c _ hp).2
  refine ⟨z, hz, ?_⟩
  obtain ⟨n, _ | e⟩ := y <;> exact this
theorem round_lt {u v : Y.G.Sight} (q : TransGen Y.X.Follows u v) : u.round < v.round := by
  induction q with
  | single s => rw [follows_round s]; omega
  | tail _ s ih => rw [follows_round s]; omega
theorem single_of_count (h : u.count = 1) : u.Single := by
  unfold Sight.count Sight.key at h
  unfold Sight.Single
  cases q : u.task <;> rw [q] at h <;> exact h
theorem clash_symm {v : Y.G.Sight} (h : u.Clash Y.X.t v) : v.Clash Y.X.t u :=
  h.imp (fun ⟨a, x, b, d⟩ => ⟨a, x, d, b⟩) fun ⟨x, b, x', d, e⟩ => ⟨x', d, x, b, e.symm⟩
/-- Two views on the one attempt of this message, of which the first comes before the second, do not clash. -/
theorem no_clash {v : Y.G.Sight} (g : Y.X.Grown u) (g' : Y.X.Grown v) (n : u.count = 1) (n' : v.count = 1) (a : (u.seen 0).name = (J.b, 0))
    (a' : (v.seen 0).name = (J.b, 0)) (b : J.Before u v) : ¬ u.Clash Y.X.t v := by
  rintro (⟨i, x, hu, hv⟩ | ⟨x, q, x', q', e⟩)
  · refine once g (b a a' ?_) hu hv
    rcases x with ⟨c, x⟩ | _ | _
    · rw [Bool.eq_iff_iff]
      exact ⟨fun k => (((g.holds_lt hu).2.2.2 k).2.2 c x rfl).elim, fun k => (((g'.holds_lt hv).2.2.2 k).2.2 c x rfl).elim⟩
    · exact hu.1.symm.trans hv.1
    · exact hu.1.symm.trans hv.1
  · have au : u.au = v.au := by rw [Bool.eq_iff_iff, ← use_audit q, ← use_audit q', e]
    have p := b a a' au
    obtain ⟨k, ex⟩ := Steps.check_zero g n q
    obtain ⟨k', ex'⟩ := Steps.check_zero g' n' q'
    obtain rfl : u = v := check_once g p.to_reflTransGen q q' ⟨by rw [ex, ex', Steps.test_zero, Steps.test_zero, a, a'], e⟩
    exact lt_irrefl _ (round_lt p)
/-- The rounds of the items of this message are on one attempt, and no two of them clash. -/
theorem items_apart (P : J.Paused m u w) (k : Current J m j p) {y} (hy : y ∈ m.items j p c) {z} (hz : (m.trail j)[y.1]? = some z) :
    z.u.Single ∧ ∀ y' ∈ m.items j p c, ∀ z' ∈ (m.trail j)[y'.1]?, z.u.Clash Y.X.t z'.u → y.1 = y'.1 := by
  have cur {y z} (hy : y ∈ m.items j p c) (hz : (m.trail j)[y.1]? = some z) :
      Y.X.Grown z.u ∧ z.u.count = 1 ∧ (z.u.seen 0).name = (J.b, 0) := by
    obtain ⟨s, hs, hp⟩ := mem_items.1 hy
    obtain rfl : s = z := Option.some.inj (hs.symm.trans hz)
    have hm := List.mem_of_getElem? hz
    obtain ⟨a, -, b, -⟩ := P.noted.views j _ hm
    exact ⟨a.grown, b, (k _ hm _ _ hp).1⟩
  obtain ⟨g, n, a⟩ := cur hy hz
  refine ⟨single_of_count n, fun y' hy' z' hz' cl => ?_⟩
  obtain ⟨g', n', a'⟩ := cur hy' hz'
  have ord := List.pairwise_iff_getElem.1 (P.noted.ordered j)
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 hz'
  rcases lt_trichotomy y.1 y'.1 with lt | e | lt
  exacts [(no_clash g g' n n' a a' (ord _ _ l l' lt) cl).elim, e, (no_clash g' g n' n a' a (ord _ _ l' l lt) (clash_symm cl)).elim]
theorem items_capped (P : J.Paused m u w) (k : Current J m j p) : Capped (m.claim Y.X.A Y.X.t j (m.items j p)) := by
  refine Y.serves #J.r.O _ _ _ m j _ fun c => ⟨nodup_items _ 0 (fun z : Y.G.Said => (univ.filter (p z.u c)).toList) fun _ => nodup_toList _, ?_,
    fun y hy => ⟨items_has k c y hy, fun z hz => items_apart P k hy hz⟩⟩
  refine (card_index (m.trail j) (fun z => J.b ≤ (z.u.seen 0).name.1) _ fun n hn => ?_).trans ((P.noted.count j).trans ?_)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hn)
    obtain ⟨z, hz, hp⟩ := mem_items.1 hy
    exact ⟨z, hz, by rw [(k z (List.mem_of_getElem? hz) c _ hp).1]; simp⟩
  · have := P.course.round_le P.named P.goes
    rw [spent, (P.course.facts P.named).1]
    split_ifs at this ⊢ <;> omega
theorem claim_congr (e : m'.trail j = m.trail j) : m'.claim Y.X.A Y.X.t j l = m.claim Y.X.A Y.X.t j l ∧
    ∀ c y, m'.Has Y.X.t j c y ↔ m.Has Y.X.t j c y := by
  unfold Mem.claim Mem.Has
  rw [e]
  exact ⟨rfl, fun _ _ => Iff.rfl⟩
/-- If all rows hold, the wires of the inputs are the inner forms. -/
theorem wires_of_holds {η K : Type} [CommRing K] {x : Claim η K} {h : η} {v e} (k : x.Holds (x.wires (h, v) e)) :
    x.wires (h, v) e = (h, fun i => (x.inner[i]?.map (·.eval h)).getD 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases lt : i < x.inner.length
  · have mem : ((x.inner[i]).less i, i) ∈ x.all := List.mem_zipIdx_iff_getElem?.2 (by
      rw [List.getElem?_append_left (by simpa using lt)]
      simp [lt])
    have := k _ mem
    simp only [Quad.less, Quad.eval, List.map_map, Function.comp_def] at this
    rw [← add_sub_assoc, sub_eq_zero] at this
    dsimp only
    rw [List.getElem?_eq_getElem lt]
    exact this.symm
  · simp [Claim.wires, lt]
/-- If all rows of a ring are zero on a store, the items of this ring are those that the store gives. -/
theorem rows_true (has : ∀ y ∈ l c, m.Has Y.X.t j c y) {v e} (h : (m.claim Y.X.A Y.X.t j l c).Holds
    ((m.claim Y.X.A Y.X.t j l c).wires (w.held j, v) e)) : ∀ y ∈ l c, ∀ z, (m.trail j)[y.1]? = some z → TrueAt w j z c y.2 := by
  intro y hy z hz
  have ew := wires_of_holds h
  have mem : (y.1, z, y.2) ∈ Acc.items m j l c := List.mem_filterMap.2 ⟨y, hy, by rw [hz]; rfl⟩
  have row (q) (hq : q ∈ (m.claim Y.X.A Y.X.t j l c).rows) :
      q.eval (w.held j, fun i => ((m.claim Y.X.A Y.X.t j l c).inner[i]?.map (·.eval (w.held j))).getD 0) = 0 := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (List.mem_append_right ((m.claim Y.X.A Y.X.t j l c).inner.mapIdx fun i q => q.less i) hq)
    exact ew ▸ h (q, n) (List.mem_zipIdx_iff_getElem?.2 hn)
  have := row _ (Acc.claim_rows m j l c ▸ List.mem_map_of_mem mem)
  have k := fun z p => Acc.wireAt_eq (z := z) mem p (w.held j)
  obtain ⟨z', hz', a⟩ := has y hy
  obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hz)
  obtain ⟨n, _ | el⟩ := y
  · intro x hx en he
    obtain ⟨-, x', hx', us⟩ := a
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    simp only [Option.elim, hx, Option.map_some, Option.getD_some, he] at this
    rw [Acc.entryRow_eval Y.X.A Y.X.t Prod.fst _ z'.u _ j hx en us k] at this
    exact (sub_eq_zero.1 this).symm
  · have := (Acc.row_eval Y.X.A Y.X.t Prod.fst _ z'.u _ j z'.msg el a k).symm.trans this
    exact (sub_eq_zero.1 (elem_inj el (this.trans (map_zero _).symm))).symm
/-- The summary reads fixed addresses only, and the holders admit it. -/
theorem summary_admits (P : J.Paused m u w) (has : ∀ c, ∀ y ∈ l c, m.Has Y.X.t j c y) :
    Acc.Firm w.m (summary j st (m.claim Y.X.A Y.X.t j l) t) ∧ w.m.Admits (summary j st (m.claim Y.X.A Y.X.t j l) t) := by
  have firm : Acc.Firm w.m (summary j st (m.claim Y.X.A Y.X.t j l) t) := fun h h' k c v =>
    (Acc.claim_agree (fun z hz => let ⟨a, b, _⟩ := P.noted.views j z hz; ⟨a.grown, k.agree b⟩) has c _).delta t
  refine ⟨firm, fun c => ?_⟩
  obtain ⟨a, ha, f, e⟩ := RobustTools.Proof.Form.delta_affine (t := t) (c := c) (Acc.fine Y.X).1
    (Acc.claim_straight (fun z hz => (P.noted.views j z hz).1.grown) has)
  exact ⟨_, forms_fixed w.m ha, f.comp (masksMap j st _ c), fun h v => (firm h _ (match_fixed w.m h) c v).trans (e _ _)⟩
end ExactSeeds.Robust.Proof.Progress
