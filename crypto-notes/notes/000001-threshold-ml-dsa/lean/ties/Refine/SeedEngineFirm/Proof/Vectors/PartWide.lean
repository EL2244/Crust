import Refine.SeedEngineFirm.Proof.Vectors.Loads
import Refine.SeedEngine.Proof.Terms.Lanes
/-! # Forms modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Words Refine.SeedEngine.Batch.Words.Rings Refine.SeedEngine.Batch.Words.Rings.Forms Refine.SeedEngine.Batch.Proof.Bridge
variable {P : Plan} {s : store.Store} {x : Mem} {t : Step} {m c : ℕ} {n : Usize}

/-- The star that was kept last on the wires of the place is that of the points. -/
def Kept (x : Mem) (t : Step) : Prop := ∀ a ∈ t.form.bind (·.star), ∀ e ∈ (x.stars.filter (·.1 = (a.1.val, a.2.val))).getLast?,
  e.2 = starred t.ring t.count.val (x.points a.1.val) (x.points a.2.val)

/-- The words l are m planes of c points y of the check ring. -/
def Lz (m n c : ℕ) (y : ℕ → Lam n) (l : List U64) : Prop := l.length = m * c ∧ pointsZ m n m c l = (List.range c).map y
theorem lz_iff {n : ℕ} (hm : Degree m) (h1 : 1 ≤ n) {y l} :
    Lz m n c y l ↔ l.length = m * c ∧ ∀ i < c, embedL hm h1 (laneG m n c l i) = y i := by
  simp only [Lz, pointsZ, List.map_inj_left, List.mem_range, laneG, embedL_along]
theorem embed_at {n : ℕ} (hm : Degree m) (h1 : 1 ≤ n) {l w} (h : HasWords l w (m * c)) (i : ℕ) :
    embedL hm h1 (laneG m n c (words l w) i) = zAt m n l w i := by
  rw [← ringAt_eq (by have := hm.bounds; omega) h]; exact embedL_along hm h1 _
theorem wire_on (hm : Degree (deg P)) (hs : Stands P s x) {w} (hw : IsWire P w (.Z n) c) (t : (x.points w).There) :
    HasWords s.points.val w (deg P * c) ∧ AtZ n.val c (x.points w) (zAt (deg P) n.val s.points.val w) := by
  have lt : w < s.points.val.length := hs.points.1 ▸ hw.1
  obtain ⟨a, k, e1, e2, ⟨h1, h2, -⟩, l, -⟩ := (hw.2.1 ▸ hw.2.2 ▸ hs.points.2 w lt).z t
  have ew : words s.points.val w = a.val := by rw [← words_eq lt, e1]; rfl
  refine ⟨⟨lt, ew ▸ l⟩, k, _, e2, h2, ?_⟩
  rw [map_pointsZ hm h1 h2, pointsZ]
  refine List.map_congr_left fun i _ => ?_
  rw [zAt, ew, l, Nat.mul_div_cancel_left _ (by have := hm.bounds; omega)]
theorem star_on (hm : Degree (deg P)) (hs : Stands P s x) {a : Wire × Wire} (ok : StarOk P (.Z n) c a.1.val a.2.val)
    (t1 : (x.points a.1.val).There) (t2 : (x.points a.2.val).There) : (256 ∣ c ∧ ∃ p, (node P a.2.val).count.val = 256 * p ∧
      polys (deg P) s.points.val a = p ∧ HasWords s.points.val a.2.val (deg P * (256 * p)) ∧ HasWords s.points.val a.1.val (deg P * (p * c))) ∧
    starred (.Z n) c (x.points a.1.val) (x.points a.2.val) = .two n.val ((List.range c).map fun i => starAt (polys (deg P) s.points.val a)
      (zAt (deg P) n.val s.points.val a.1.val) (zAt (deg P) n.val s.points.val a.2.val) (i / 256) (i % 256)) := by
  obtain ⟨p, w2, ⟨-, ⟨g, rfl⟩, w1⟩ | ⟨e, -⟩⟩ := ok
  swap; · rcases e with e | e <;> cases e
  obtain ⟨a1, b1⟩ := wire_on hm hs w1 t1
  obtain ⟨a2, b2⟩ := wire_on hm hs w2 t2
  have ep : polys (deg P) s.points.val a = p := by
    rw [polys, a2.2, Nat.mul_div_cancel_left _ (by have := hm.bounds; omega), Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨⟨⟨g, rfl⟩, p, w2.2.2, ep, a2, a1⟩, ?_⟩
  rw [starred, b1.ls, b2.ls, ep, starOf_range _ _ fun i hi => ?_]
  have := Nat.mul_le_mul_left p (show i / 256 + 1 ≤ g by omega)
  rw [Nat.mul_succ] at this
  rw [show p * (256 * g) = 256 * (p * g) by ring]; omega

/-- The words of the entry o, or none. -/
def StarIs (m : ℕ) (o : Option ((ℕ × ℕ) × Vec)) (r : List U64) : Prop :=
  o.elim (r = []) fun e => ∃ n count, r.length = m * count ∧ e.2 = .two n (pointsZ m n m count r)
theorem last_star {y} (h : List.Forall₂ (IsStar m) s.stars.val y) (a : Wire × Wire) :
    store.Store.star s a ⦃ r => StarIs m (y.filter (·.1 = (a.1.val, a.2.val))).getLast? r.val ⦄ := by
  obtain ⟨ly, hy⟩ := List.forall₂_iff_get.1 h
  unfold store.Store.star store.Store.star_loop
  refine spec_bind (empty_spec _) fun o ho => ?_
  refine index_loop _ (fun k (r : Slice U64) => StarIs m ((y.take k).filter (·.1 = (a.1.val, a.2.val))).getLast? r.val) _ _ _ _ (by simp) ho ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < s.stars.val.length := by simpa using hj
    obtain ⟨e1, l, k, count, e2, e3, e4⟩ := hy j.val hj (ly ▸ hj)
    simp only [List.get_eq_getElem] at e1 e2 e4
    simp only [store.Store.star_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    rw [List.take_succ_eq_append_getElem (ly ▸ hj), List.filter_append, List.filter_singleton, ← e1]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ j hj) ?_
    rintro ⟨p, d⟩ hp
    rw [← hp] at e2 ⊢
    refine spec_bind (Pair.Insts.CoreCmpPartialEqPair.eq_spec _ _ p a _ _ rfl rfl) fun b hb => ?_
    have hb : b = decide ((p.1.val, p.2.val) = (a.1.val, a.2.val)) := by simp [hb, UScalar.eq_equiv]
    dsimp only at e2 ⊢
    rw [← hb]
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
    · refine spec_bind (alloc.vec.Vec.index_usize_spec _ j hj) ?_
      rintro ⟨p', d'⟩ hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hp'.trans hp.symm)
      refine spec_bind (wide_spec d') fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [cond_true, List.getLast?_append, List.getLast?_singleton, Option.some_or, hr, e2]
      exact ⟨k, count, e3, e4⟩
  · intro it it' v e hv
    simp only [store.Store.star_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ly])] at hv⟩

variable (W : Words64) {e : small.Small} (he : IsSmall e (deg P)) (hs : Stands P s x) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41)
include W he
theorem zeros_wide (c : Usize) (hc : c.val < cap) {β : Type} {f : alloc.vec.Vec U64 → Result β} {post : β → Prop}
    (hf : ∀ o : alloc.vec.Vec U64, o.val = List.replicate (deg P * c.val) 0#u64 → f o ⦃ post ⦄) :
    (do let i ← e.m * c; let o ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i; f o) ⦃ post ⦄ := by
  have M := umax W
  have big : deg P * c.val ≤ 8 * c.val := Nat.mul_le_mul_right _ he.1.bounds.2.1
  rw [cap_eq] at hc
  refine spec_bind (Usize.mul_spec (x := e.m) (y := c) (by rw [he.2.1]; omega)) fun i ei => ?_
  exact spec_bind (fromElem_spec _ _ rfl i) fun z ez => hf z (by rw [ez, ei, he.2.1])
include hs h1 h2
theorem star_spec (c : Usize) (hc : c.val < cap) (a : Wire × Wire) (ok : StarOk P (.Z n) c.val a.1.val a.2.val) (t1 : (x.points a.1.val).There)
    (t2 : (x.points a.2.val).There) (pos : 0 < (node P a.2.val).count.val) (kept : ∀ y ∈ (x.stars.filter (·.1 = (a.1.val, a.2.val))).getLast?,
      y.2 = starred (.Z n) c.val (x.points a.1.val) (x.points a.2.val)) :
    bundle.firm.star e s a c n ⦃ r => Lz (deg P) n.val c.val (fun i => starAt (polys (deg P) s.points.val a)
      (zAt (deg P) n.val s.points.val a.1.val) (zAt (deg P) n.val s.points.val a.2.val) (i / 256) (i % 256)) r.val ⦄ := by
  obtain ⟨⟨dv, p, cp, ep, a2, a1⟩, es⟩ := star_on he.1 hs ok t1 t2
  obtain ⟨u, v⟩ := a
  unfold bundle.firm.star
  refine spec_bind (last_star hs.stars (u, v)) fun o ho => ?_
  refine spec_bind (show _ ⦃ (b : Bool) => b = true ↔ o.val = [] ⦄ by simp [core.slice.Slice.is_empty]) fun b hb => ?_
  split <;> rename_i q
  · refine words_at s u a1.1 fun y ey => words_at s v a2.1 fun z ez => ?_
    refine spec_mono (Polys.star_spec W e he n y z (by omega) dv (ez ▸ a2.2) (ey ▸ a1.2)) fun r ⟨l, _, k⟩ => (lz_iff he.1 h1).2 ⟨l, fun i hi => ?_⟩
    rw [k _ (le_wordBits (by omega)) i hi, starAt_map, ep, ey, ez]
    simp only [embed_at he.1 h1 a1, embed_at he.1 h1 a2]
  · refine zeros_wide W he c hc fun z ez => ?_
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (last_star hs.stars (u, v)) fun o' ho' => ?_
    cases g : (x.stars.filter (·.1 = (u.val, v.val))).getLast? with
    | none => rw [g] at ho; exact (q (hb.2 ho)).elim
    | some y =>
      rw [g] at ho'
      obtain ⟨k, count, l, ey⟩ := ho'
      have := (ey.symm.trans (kept y g)).trans es
      obtain ⟨rfl, this⟩ := Sigma.mk.inj (Vec.sized.inj this)
      have this := eq_of_heq this
      obtain rfl : count = c.val := by simpa using congrArg List.length this
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by show z.val.length = o'.val.length; rw [ez, l]; simp)) fun r er => ?_
      exact (spec_ok _).2 (by rw [er]; exact ⟨l, this⟩)

theorem wide_form_spec (c : Usize) (hc : c.val < cap) (f : Form) (ok : FormOk P f (.Z n) c.val) (t1 : ∀ w ∈ reads f, (x.points w).There)
    (pos : ∀ a ∈ f.star, 0 < (node P a.2.val).count.val) (kept : ∀ a ∈ f.star, ∀ y ∈ (x.stars.filter (·.1 = (a.1.val, a.2.val))).getLast?,
      y.2 = starred (.Z n) c.val (x.points a.1.val) (x.points a.2.val)) :
    bundle.firm.wide_form e s f c n ⦃ r => Lz (deg P) n.val c.val (formAt (zAt (deg P) n.val s.points.val) (polys (deg P) s.points.val) f) r.val ⦄ := by
  have hw : ∀ w ∈ formWires f, HasWords s.points.val w (deg P * c.val) := fun w hw =>
    (wire_on he.1 hs (ok.2.2 w hw) (t1 w (List.mem_append_left _ hw))).1
  let X := zAt (deg P) n.val s.points.val
  let S (i : ℕ) := f.star.elim 0 fun a => starAt (polys (deg P) s.points.val a) (X a.1.val) (X a.2.val) (i / 256) (i % 256)
  unfold bundle.firm.wide_form
  refine spec_bind (Pₘ := fun r : small.Small × alloc.vec.Vec U64 => r.1 = e ∧ Lz (deg P) n.val c.val S r.2.val) ?_ ?_
  · cases q : f.star with
    | none =>
      refine zeros_wide W he c hc fun z ez => (spec_ok _).2 ⟨rfl, (lz_iff he.1 h1).2 ⟨(ls_zero (n := n.val) ez).1, fun i hi => ?_⟩⟩
      rw [(ls_zero ez).2 i hi, map_zero]; simp [S, q]
    | some a =>
      refine spec_bind (star_spec W he hs h1 h2 c hc a (ok.1 a q) (t1 _ (List.mem_append_right _ (by simp [starWires, q])))
        (t1 _ (List.mem_append_right _ (by simp [starWires, q]))) (pos a q) (kept a q)) fun r hr => (spec_ok _).2 ⟨rfl, ?_⟩
      simpa only [S, q, Option.elim_some] using hr
  rintro ⟨_, out⟩ ⟨rfl, h0⟩
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U64 => Lz (deg P) n.val c.val (fun i => S i +
    (f.products.val.map fun a => X a.1.val i * X a.2.val i).sum) o.val) ?_ fun o ho => ?_
  · unfold bundle.firm.wide_form_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec U64) => Lz (deg P) n.val c.val (fun i => S i +
      ((f.products.val.take k).map fun a => X a.1.val i * X a.2.val i).sum) o.val) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
    · intro j it it' o hj k ho
      have hj : j.val < f.products.val.length := by simpa using hj
      obtain ⟨m1, m2⟩ := product_wires hj
      simp only [bundle.firm.wide_form_loop0.body, k, bind_tc_ok, alloc.vec.Vec.index_slice_index, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (alloc.vec.Vec.index_usize_spec _ j hj) ?_
      rintro ⟨a, b⟩ ea
      rw [← ea] at m1 m2
      refine words_at s a (hw _ m1).1 fun y ey => spec_bind (alloc.vec.Vec.index_usize_spec _ j hj) ?_
      rintro ⟨a', b'⟩ ea'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ea'.trans ea.symm)
      refine words_at s b' (hw _ m2).1 fun z ez => ?_
      refine spec_bind (Polys.add_product_spec W _ he n o.slice y z ho.1 (ey ▸ (hw _ m1).2) (ez ▸ (hw _ m2).2)) fun o' ho' => ?_
      refine (spec_ok _).2 ⟨_, rfl, (lz_iff he.1 h1).2 ⟨ho'.1, fun i hi => ?_⟩⟩
      have := congrArg (embedL he.1 h1) (ho'.2 _ (le_wordBits (by omega)) i hi)
      rw [map_add, map_mul, ey, ez, embed_at he.1 h1 (hw _ m1), embed_at he.1 h1 (hw _ m2)] at this
      refine this.trans ((congrArg (· + _) (((lz_iff he.1 h1).1 ho).2 i hi)).trans ?_)
      simp only [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, add_assoc, ← ea, X]
    · intro it it' o k ho
      simp only [bundle.firm.wide_form_loop0.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
  have lz := (lz_iff he.1 h1).1 ho
  cases q : f.linear with
  | none => exact (spec_ok _).2 ((lz_iff he.1 h1).2 ⟨lz.1, fun i hi => by rw [lz.2 i hi, formAt, q]; simp [S, X]⟩)
  | some a =>
    have ha := hw _ (linear_wire q)
    refine words_at s a ha.1 fun y ey => ?_
    have ly : y.val.length = o.val.length := by rw [ey, ha.2, lz.1]
    unfold bundle.firm.wide_form_loop1
    refine spec_mono (word_loop (·.val) _ (fun j u => ((u.val : ℕ) : GR (deg P) n.val) = (o.val[j]!).val + 1 * (y.val[j]!).val) o.len o
      (fun i it it' z hi k hl eo => ?_) (fun it it' z k => ?_) (by simp)) fun r k => (lz_iff he.1 h1).2 ⟨k.1.trans lz.1, fun i hi => ?_⟩
    · have hi : i.val < o.val.length := by simpa using hi
      simp only [bundle.firm.wide_form_loop1.body, k, bind_tc_ok, lift]
      refine spec_bind (cell_spec z i (hl ▸ hi)) fun u eu => spec_bind (Residue.slice_at_spec y i (ly ▸ hi)) fun v ev => ?_
      refine put_word (f := fun y => Result.ok (ControlFlow.cont (it', y))) z i (core.num.U64.wrapping_add u v) (hl ▸ hi) fun z' ez =>
        (spec_ok _).2 ⟨_, z', ?_, rfl, ez⟩
      rw [cast_add (by omega), eu, ev, eo]
    · simp only [bundle.firm.wide_form_loop1.body, k, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rw [lane_move 1 (fun j hj => k.2.1 j (by simpa [lz.1] using hj)) hi, one_mul, map_add, lz.2 i hi, ey, embed_at he.1 h1 ha, formAt, q]
      rfl

omit W he hs h1 h2 in
theorem wide_part_spec (W : Words64) (e : small.Small) (he : IsSmall e (deg P)) (hs : Stands P s x) (h : Terms.Rules P t) (n : Usize)
    (hr : t.ring = .Z n) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41) (hm : t.mask = none) (send : Sendable x.points t .none) (kept : Kept x t) :
    bundle.firm.wide_part e s t n ⦃ r => IsPoints (deg P) (.Z n) t.count.val (.Wide r) (narrowed (.Z n) (masked x.points t .none)) ⦄ := by
  have t2 := send.2
  unfold bundle.firm.wide_part
  cases q : t.form with
  | none => rw [q] at t2; exact (t2 rfl).elim
  | some f =>
    rw [q] at t2
    replace t2 := fun a ha => t2 a (List.mem_append_left _ ha)
    have ok := hr ▸ h.form f q
    have st : ∀ a ∈ f.star, (x.points a.1.val).There ∧ (x.points a.2.val).There ∧ a.2.val ∈ starWires f := fun a ha =>
      ⟨t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha])),
        t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha])), by simp [starWires, Option.mem_def.1 ha]⟩
    refine spec_mono (wide_form_spec W he hs h1 h2 t.count h.count f ok t2 (fun a ha =>
      (h.sides f q _ (List.mem_append_left _ (st a ha).2.2) (ok.1 a ha).choose_spec.1.1).1) fun a ha => hr ▸ kept a (by simpa [q] using ha))
      fun r hr' => ⟨r, rfl, hr'.1, ?_⟩
    have := (readsZ n _).masked (p := polys (deg P) s.points.val) q (h.no_dot (by simp [hr]) (by simp [hr])) hr rfl .none
      (fun w hw => (wire_on he.1 hs (ok.2.2 w hw) (t2 w (List.mem_append_left _ hw))).2) (by simp [hm])
      fun a ha => (star_on he.1 hs (ok.1 a ha) (st a ha).1 (st a ha).2.1).2 ▸ atZ_self _
    rw [narrowed, this.ls, hr'.2]
    exact congrArg _ (List.map_congr_left fun i _ => by simp [maskedAt, q, hm])

end Refine.SeedEngineFirm.Proof.Vectors
