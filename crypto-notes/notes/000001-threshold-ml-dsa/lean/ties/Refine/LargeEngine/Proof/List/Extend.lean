import Refine.LargeEngine.Proof.List.Send
import Refine.LargeEngine.Proof.Calls.Points
import Refine.LargeEngine.Proof.Calls.Matrices
/-! # From the points that are handed out to the slots and to all points, for one part -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem number_lt {t : Terms} (h : Valid t) {i j : ℕ} (hi : i < j) (hj : j < t.n.val) : numberAt t i < numberAt t j := by
  induction hi with
  | refl => exact h.rising _ hj
  | step _ ih => exact (ih (by omega)).trans (h.rising _ hj)
theorem point_room {t : Terms} (h : Valid t) {j : ℕ} (hj : j < t.n.val) : t.base.val + numberAt t j < 256 := by
  have := h.apart.1
  rcases Nat.lt_or_ge j (t.n.val - 1) with c | c
  · have := number_lt h c (by omega); omega
  · rwa [show j = t.n.val - 1 by omega]
theorem gridOf_shape {ρ : Ring} {bits planes count : ℕ} {b : Bytes} {g : Grid} (h : gridOf ρ bits planes count b = some g) :
    g.planes = planes ∧ g.count = count := by
  simp only [gridOf] at h
  split at h
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by simpa [Grid.ofLists] using (mapM_some hl).length_eq.symm, rfl⟩
  · cases h
theorem lane_low {ρ : Ring} {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : ℕ → ℤ} (h : Plane ρ n l f) (bits : ℕ) {i : ℕ} (hi : i < n) :
    lane ρ l i % 2 ^ bits = low ρ bits (f i) := by
  have e := h.inside i hi
  rw [see, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by exact_mod_cast h.reduced i)] at e
  rw [low, ← e, Int.toNat_natCast]
theorem interp_shape (ρ : Ring) (x y : List (Pt ρ)) (h : 1 ≤ x.length) :
    (interp ρ x y).rows = y.length * coords ρ ∧ (interp ρ x y).cols = x.length * coords ρ := by
  refine ⟨?_, rfl⟩
  simp only [interp, expand, weightTable]
  rw [flat_length (n := x.length) fun _ _ => by simp, Nat.mul_div_cancel_left _ h]
theorem holds_tail {ρ : Ring} {ty : UScalarTy} {Self : Type} {x y : Planes Self (UScalar ty)} {g : Grid} (H : Holds ρ x g) {a n : ℕ}
    (h : a + n = g.planes) (p : y.planes.val = n) (c : y.count.val = g.count) (e : y.data.val = x.data.val.drop (a * wordsFor ρ g.count)) :
    Holds ρ y (g.rows a n) := by
  have := H.caps
  refine ⟨p, c, ⟨by show n < _; omega, this.2⟩, ?_, fun k hk => ?_⟩
  · rw [e, List.length_drop, H.length, ← h, Nat.add_mul, Nat.add_sub_cancel_left]; rfl
  · have := H.plane (a + k) (by have : k < n := hk; omega)
    rw [e, List.drop_drop]
    rwa [Nat.add_mul] at this

section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [L : HeldLaws H ρ]
include L
theorem nodes_spec (t : Terms) (e : Usize) (a b : alloc.vec.Vec Element) (ht : Valid t) (he : e.val ≤ t.n.val) (ha : a.val = []) (hb : b.val = []) :
    list.extend_loop0 H ⟨0#usize, t.n⟩ t.n t.f t.slots t.base t.numbers e a b ⦃ x y =>
      AreElems ρ x.val ((List.range e.val).map (pointAt t ρ)) ∧ AreElems ρ y.val ((List.range' e.val (t.n.val - e.val)).map (pointAt t ρ)) ⦄ := by
  have := usize_big; have := ht.small
  unfold list.extend_loop0
  refine index_loop _ (fun j (z : alloc.vec.Vec Element × alloc.vec.Vec Element) =>
    AreElems ρ z.1.val ((List.range (min j e.val)).map (pointAt t ρ)) ∧ AreElems ρ z.2.val ((List.range' e.val (j - e.val)).map (pointAt t ρ)))
    _ _ _ _ (by simp) ⟨by simp [ha, AreElems], by simp [hb, AreElems]⟩ ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e' ⟨h1, h2⟩
    have l1 : x.val.length ≤ j.val := by have := h1.length_eq; simp at this; omega
    have l2 : y.val.length ≤ j.val := by have := h2.length_eq; simp at this; omega
    simp only [list.extend_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    split <;> rename_i c
    · have c : j.val < e.val := c
      step with Calls.Terms.point_spec H.BaseInst t j (point_room ht hj) as ⟨p, hp⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_, by rwa [show j.val + 1 - e.val = j.val - e.val by omega]⟩
      rw [min_eq_left c.le] at h1
      rw [hz, min_eq_left c, List.range_succ, List.map_append]
      exact List.rel_append h1 (.cons hp .nil)
    · have c : e.val ≤ j.val := not_lt.1 c
      step with Calls.Terms.point_spec H.BaseInst t j (point_room ht hj) as ⟨p, hp⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by rw [min_eq_right c] at h1; rwa [min_eq_right (by omega)], ?_⟩
      rw [hz, show j.val + 1 - e.val = j.val - e.val + 1 by omega, List.range'_1_concat, List.map_append, show e.val + (j.val - e.val) = j.val by omega]
      exact List.rel_append h2 (.cons hp .nil)
  · rintro it it' ⟨x, y⟩ e' ⟨h1, h2⟩
    simp only [list.extend_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [min_eq_right he] at h1, h2⟩
theorem targets_spec (t : Terms) (b : alloc.vec.Vec Element) (y : List (Pt ρ)) (ht : Valid t) (hb : AreElems ρ b.val y) (hy : y.length ≤ 256) :
    list.extend_loop1 H ⟨0#usize, t.slots⟩ t.n t.f t.slots t.base t.numbers b ⦃ x =>
      AreElems ρ x.val (y ++ (List.range t.slots.val).map (slotAt ρ)) ⦄ := by
  have := usize_big; have := ht.small
  unfold list.extend_loop1
  refine index_loop _ (fun j (z : alloc.vec.Vec Element) => AreElems ρ z.val (y ++ (List.range j).map (slotAt ρ))) _ _ _ _ (by simp)
    (by simpa using hb) ?_ ?_
  · intro j it it' x hj e h
    have l : x.val.length ≤ 256 + j.val := by have := h.length_eq; simp at this; omega
    simp only [list.extend_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Calls.Terms.slot_spec H.BaseInst t j (by omega) as ⟨p, hp⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, List.range_succ, List.map_append, ← List.append_assoc]
    exact List.rel_append h (.cons hp .nil)
  · intro it it' x e h
    simp only [list.extend_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
variable (count w e bits : Usize) (known rest : Planes Self (UScalar ty)) (K R : Grid) (n : ℕ) (hk : Holds ρ known K) (hr : Holds ρ rest R)
  (hw : w.val = coords ρ) (hb : bits.val = bitsOf ρ) (hc : count.val < 2 ^ 35) (ck : K.count = count.val) (cr : R.count = count.val)
  (pk : K.planes = e.val * coords ρ) (pr : (n - e.val) * coords ρ ≤ R.planes)
include hk hr hw hb hc ck cr pk pr
theorem holder_spec (all : Slice (alloc.vec.Vec U8)) (j : Usize) (hj : j.val < n) (la : all.val.length = n)
    (small : all.val[j.val]!.val.length < 2 ^ 59) : list.extend_loop2_loop0 H ⟨0#usize, w⟩ count all w e bits known rest j ⦃ r =>
      r.val.length = n ∧ (∀ u, u ≠ j.val → r.val[u]! = all.val[u]!) ∧ bytes r.val[j.val]!.val = bytes all.val[j.val]!.val ++
        (if j.val < e.val then K.rows (j.val * coords ρ) (coords ρ) else R.rows ((j.val - e.val) * coords ρ) (coords ρ)).bytes ρ (bitsOf ρ) ⦄ := by
  have := umax; have := bits_le ρ; have := hk.caps; have := hr.caps
  obtain ⟨G, hG⟩ : ∃ G, G = if j.val < e.val then K.rows (j.val * coords ρ) (coords ρ) else R.rows ((j.val - e.val) * coords ρ) (coords ρ) := ⟨_, rfl⟩
  have gp : G.planes = coords ρ := by rw [hG]; split <;> rfl
  have gc : G.count = count.val := by rw [hG]; split <;> assumption
  rw [← hG]
  unfold list.extend_loop2_loop0
  refine index_loop _ (fun c (x : Slice (alloc.vec.Vec U8)) => x.val.length = n ∧ (∀ u, u ≠ j.val → x.val[u]! = all.val[u]!) ∧
    x.val[j.val]!.val.length ≤ all.val[j.val]!.val.length + 2 ^ 40 * c ∧ bytes x.val[j.val]!.val = bytes all.val[j.val]!.val ++
      (List.range c).flatMap fun c => pack (bitsOf ρ) (G.shown ρ (bitsOf ρ) c)) _ _ _ _ (by simp) ⟨la, fun _ _ => rfl, by simp, by simp⟩ ?_ ?_
  · rintro c it it' x hc' e' ⟨h1, h2, h3, h4⟩
    simp only [list.extend_loop2_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    have P : (if j < e then do
          let i1 ← j * w
          let i2 ← i1 + c
          base.Planes.plane H.BaseInst known i2
        else do
          let i1 ← j - e
          let i2 ← i1 * w
          let i3 ← i2 + c
          base.Planes.plane H.BaseInst rest i3) ⦃ s => Plane ρ count.val s.val (G.val c.val) ⦄ := by
      split <;> rename_i c'
      · have c' : j.val < e.val := c'
        have : (j.val + 1) * coords ρ ≤ e.val * coords ρ := Nat.mul_le_mul_right _ c'
        rw [Nat.succ_mul] at this
        step with Usize.mul_spec (x := j) (y := w) (by rw [hw]; scalar_tac) as ⟨a, ha⟩
        rw [hw] at ha
        step as ⟨b, hb'⟩
        refine spec_mono (Calls.Planes.plane_spec H.BaseInst known K hk b (by omega)) fun s hs => ?_
        rw [hG, if_pos c', ← ck]; rwa [hb', ha] at hs
      · have c' : ¬ j.val < e.val := c'
        have : (j.val - e.val + 1) * coords ρ ≤ (n - e.val) * coords ρ := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        step as ⟨d, hd⟩
        step with Usize.mul_spec (x := d) (y := w) (by rw [hw, hd]; scalar_tac) as ⟨a, ha⟩
        rw [hw, hd] at ha
        step as ⟨b, hb'⟩
        refine spec_mono (Calls.Planes.plane_spec H.BaseInst rest R hr b (by omega)) fun s hs => ?_
        rw [hG, if_neg c', ← cr]; rwa [hb', ha] at hs
    step with P as ⟨s, hs⟩
    step as ⟨v, back, hv, hback⟩
    rw [← getElem!_pos x.val j.val (by omega)] at hv
    step with Calls.Base.encode_spec H.BaseInst v s count bits (hb ▸ width_bits H.BaseInst) (by omega) (by rw [hv]; omega)
      (hs.length ▸ words_room ρ _) hs.reduced as ⟨z, hz⟩
    have ez : (back z).val[j.val]! = z := by rw [hback, Slice.set_val_eq, getElem!_pos _ j.val (by simp; omega)]; simp
    have lz := congrArg List.length hz
    have := Nat.mul_le_mul_left count.val (show bits.val ≤ 104 by omega)
    simp only [bytes_length, List.length_append, pack, le_length, List.length_map, List.length_range, hv] at lz
    refine ⟨_, rfl, by simp [hback, h1], fun u hu => ?_, by rw [ez]; omega, ?_⟩
    · rw [← h2 u hu, hback, Slice.set_val_eq]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hu)]
    · rw [ez, hz, hv, h4, List.range_succ, List.flatMap_append, List.append_assoc, List.flatMap_singleton, Grid.shown, gc, hb]
      congr 3
      exact List.map_congr_left fun i hi => lane_low hs _ (List.mem_range.1 hi)
  · rintro it it' x e' ⟨h1, h2, -, h4⟩
    simp only [list.extend_loop2_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, by rw [h4, Grid.bytes, gp, hw]⟩
theorem holders_spec (all : Slice (alloc.vec.Vec U8)) (m : Usize) (hm : m.val = n) (la : all.val.length = n)
    (small : ∀ j < n, all.val[j]!.val.length < 2 ^ 59) : list.extend_loop2 H ⟨0#usize, m⟩ count all w e bits known rest ⦃ r =>
      r.val.length = n ∧ ∀ j < n, bytes r.val[j]!.val = bytes all.val[j]!.val ++
        (if j < e.val then K.rows (j * coords ρ) (coords ρ) else R.rows ((j - e.val) * coords ρ) (coords ρ)).bytes ρ (bitsOf ρ) ⦄ := by
  unfold list.extend_loop2
  refine index_loop _ (fun i (x : Slice (alloc.vec.Vec U8)) => x.val.length = n ∧ (∀ j, i ≤ j → x.val[j]! = all.val[j]!) ∧
    ∀ j < i, bytes x.val[j]!.val = bytes all.val[j]!.val ++
      (if j < e.val then K.rows (j * coords ρ) (coords ρ) else R.rows ((j - e.val) * coords ρ) (coords ρ)).bytes ρ (bitsOf ρ)) _ _ _ _
    (by simp) ⟨la, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro j it it' x hj e' ⟨h1, h2, h3⟩
    simp only [list.extend_loop2.body, e', bind_tc_ok, uncurry_apply_pair]
    step with holder_spec H count w e bits known rest K R n hk hr hw hb hc ck cr pk pr x j (by omega) h1
      (by rw [h2 _ le_rfl]; exact small _ (by omega)) as ⟨y, y1, y2, y3⟩
    refine ⟨_, rfl, y1, fun u hu => by rw [y2 u (by omega), h2 u (by omega)], fun u hu => ?_⟩
    by_cases c : u = j.val
    · rw [c, y3, h2 _ le_rfl]
    · rw [y2 u c, h3 u (by omega)]
  · rintro it it' x e' ⟨h1, -, h3⟩
    simp only [list.extend_loop2.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, hm ▸ h3⟩
end

/-- The slots d and the strings all' after a part. -/
def Opened (n : ℕ) (all all' : List (alloc.vec.Vec U8)) (d : base.Data) (x : Vector × (ℕ → Bytes)) : Prop :=
  IsData d x.1 ∧ ∀ j < n, bytes all'[j]!.val = bytes all[j]!.val ++ x.2 j
theorem extend_part {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [L : HeldLaws H ρ] (t : Terms) (p : Part)
    (given : Slice U8) (all : Slice (alloc.vec.Vec U8)) (ht : Valid t) (hp : p.ring = ρ) (hc : p.count.val < 2 ^ 35)
    (hd : p.degree.val + t.f.val < t.n.val) (la : all.val.length = t.n.val) (small : ∀ j < t.n.val, all.val[j]!.val.length < 2 ^ 59) :
    list.extend H t p given all ⦃ r all' => all'.val.length = t.n.val ∧
      Matches (Opened t.n.val all.val all'.val) r (openPart t p (bytes given.val)) ⦄ := by
  have := umax; have := ht.small; have := bits_le ρ
  subst hp
  unfold list.extend
  step as ⟨w, hw⟩
  step as ⟨e, he⟩
  step as ⟨bits, hb⟩
  step with Usize.mul_spec (x := e) (y := w) (by have := Nat.mul_le_mul (show e.val ≤ 256 by omega) (show w.val ≤ 8 by omega); scalar_tac) as ⟨i, hi⟩
  have : e.val * w.val ≤ 256 * 8 := Nat.mul_le_mul (by omega) (by omega)
  step with Calls.Planes.decode_spec H.BaseInst given i p.count bits (by omega) (by omega) (hb ▸ width_bits H.BaseInst) as ⟨r, hr⟩
  simp only [openPart]
  rw [if_neg (by omega), ← he]
  rw [hb, hi, hw] at hr
  rcases eK : gridOf p.ring (bitsOf p.ring) (e.val * coords p.ring) p.count.val (bytes given.val) with _ | K <;> rw [eK] at hr <;> cases r
  · exact hr.elim
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Matches, orElse, Except.map, la] using hr
  swap
  · exact hr.elim
  rename_i known
  have hk : Holds p.ring known K := hr
  obtain ⟨pk, ck⟩ := gridOf_shape eK
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, orElse, Except.map, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step as ⟨i1, h1⟩
  step with nodes_spec H t e (.with_capacity _ e) (.with_capacity _ i1) ht (by omega) rfl rfl as ⟨x, y, hx, hy⟩
  step with targets_spec H t y _ ht hy (by simp; omega) as ⟨z, hz⟩
  step with Calls.points.map_spec H.BaseInst x.deref z.deref _ _ (by rwa [deref_val]) (by rwa [deref_val]) (by simp; omega) (by simp; omega)
    (by simp; omega) as ⟨m, hm⟩
  obtain ⟨mr, mc⟩ := interp_shape p.ring ((List.range e.val).map (pointAt t p.ring))
    ((List.range' e.val (t.n.val - e.val)).map (pointAt t p.ring) ++ (List.range t.slots.val).map (slotAt p.ring)) (by simp; omega)
  simp only [List.length_append, List.length_map, List.length_range, List.length_range'] at mr mc
  step with Calls.Matrix.times_spec H.BaseInst m _ hm known K hk (pk.trans mc.symm) as ⟨rest, hr'⟩
  generalize eR : Mat.times _ K = R at hr' ⊢
  have pr : R.planes = (t.n.val - e.val) * coords p.ring + t.slots.val * coords p.ring := by rw [← eR, ← Nat.add_mul]; exact mr
  have cr : R.count = p.count.val := by rw [← eR]; exact ck
  have := hr'.caps
  step with holders_spec H p.count w e bits known rest K R t.n.val hk hr' hw hb hc ck cr pk (by omega) all t.n rfl la small as ⟨all', a1, a2⟩
  step with Usize.mul_spec (x := t.slots) (y := w) (by rw [hw]; scalar_tac) as ⟨i2, h2⟩
  rw [hw] at h2
  step with Calls.Planes.new_spec H.BaseInst i2 p.count (by omega) (by omega) as ⟨out, ho⟩
  step as ⟨i3, h3⟩
  step with Usize.mul_spec (x := i3) (y := w) (by rw [hw, h3]; scalar_tac) as ⟨i4, h4⟩
  rw [hw, h3] at h4
  step with Calls.Planes.words_spec H.BaseInst rest R hr' as ⟨i5, h5⟩
  have lr := hr'.length
  have := rest.data.property
  rw [pr, Nat.add_mul] at lr
  step with Usize.mul_spec (x := i4) (y := i5) (by rw [h4, h5]; scalar_tac) as ⟨i6, h6⟩
  rw [h4, h5] at h6
  simp only [alloc.vec.Vec.index]
  have : i6.val ≤ rest.data.slice.val.length := (show _ ≤ rest.data.val.length by omega)
  step as ⟨s, hs, ls⟩
  have lo : out.data.val.length = t.slots.val * coords p.ring * wordsFor p.ring R.count := by rw [ho.length, cr, ← h2]; rfl
  step with core.slice.Slice.copy_from_slice.step_spec _ out.data.slice s (lo.trans (by
    rw [Slice.length, hs, List.length_drop, show rest.data.slice.val = rest.data.val from rfl]; omega))
    as ⟨s', hs'⟩
  step with Calls.Held.hold_spec H as ⟨d, _, hd'⟩
  exact ⟨a1, (hd' _).2 (holds_tail hr' pr.symm (ho.planes.trans h2) (ho.count.trans cr.symm) (by rw [hs', ← h6]; exact hs)), a2⟩

end Refine.LargeEngine.Proof.Pairs
