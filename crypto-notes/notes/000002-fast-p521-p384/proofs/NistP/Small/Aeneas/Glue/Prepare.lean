import NistP.Small.Aeneas.Glue.Comb
import NistP.Small.Aeneas.Hex
/-! # prepare_key, prepare_peer and new -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

def finePrepare (D : Dump) : Bool := D.form.size ≤ 72 && Seam.words D 0 ≤ 28192 && Seam.words D 3 ≤ 10368 && (Seam.words D 0 + 7) / 8 * 8 + Seam.words D 1 ≤ 40880 &&
  ((D.comb 0).shape.count < 17 && (D.comb 0).shape.join == 0) && (D.comb 0).at'.getD ((D.comb 0).shape.count + 1) 0 == Seam.words D 0

theorem set_tail {α} (s t : List α) {i} (hi : i ≤ s.length) (h : t.length = s.length - i) : s.setSlice! i t = s.take i ++ t := by
  simp [List.setSlice!, h, List.take_of_length_le h.le, show i + (s.length - i) = s.length by omega]

theorem index_from {α} (s : Slice α) (i : Usize) (h : i.val ≤ s.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := i } ⦃ y => y.1.val = s.val.drop i.val ∧
      ∀ t : Slice α, t.length = s.length - i.val → (y.2 t).val = s.val.take i.val ++ t.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := i } s h) fun _ ⟨a, _, b⟩ => ⟨a, fun t e => (b t).trans (set_tail _ _ h e)⟩

/-- The tables of a peer lie below its seed. -/
theorem Tabled.below (f : Fine K) {n a b t} (hn : Seam.words K.D 3 ≤ n) (h0 : 0 < n) (e : b.take n = a.take n) (l : n ≤ b.length) (h : Tabled C K.D K.X K.split 3 a t) : Tabled C K.D K.X K.split 3 b t := by
  have fb := f.base
  simp only [fineBase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at fb
  have w (m) (hm : m < (K.D.comb 3).at'.length - 1) (x) (h) (hh : h ∈ [0, 1]) : Seam.entry K.D K.split 3 (wl b) (m, x, h) = Seam.entry K.D K.split 3 (wl a) (m, x, h) := by
    have g (i) : (K.D.form.half ((K.D.comb 3).at'.getD m 0) (Seam.size K.D 3 m) h).toArray.getD i 0 < n := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      cases e : (K.D.form.half ((K.D.comb 3).at'.getD m 0) (Seam.size K.D 3 m) h)[i]? with
      | none => exact h0
      | some c => exact (((fb.2 3 (by simp)).2 m hm).2.resolve_left (by decide) h hh c (List.mem_of_getElem? e)).trans_le hn
    have : words (wl b) (Seam.cells K.D K.split 3 (m, x, h)) = words (wl a) (Seam.cells K.D K.split 3 (m, x, h)) := List.map_congr_left fun c hc => by
      have lt : c < n := by
        simp only [Seam.cells, show (3 : ℕ) ≠ 0 by decide, if_false] at hc
        split at hc <;> simp only [List.mem_flatMap, List.mem_map] at hc
        · obtain ⟨_, -, _, -, rfl⟩ := hc; exact g _
        · obtain ⟨_, -, rfl⟩ := hc; exact g _
      have := congrArg (·[c]?) e
      simp only [List.getElem?_take, lt, if_true] at this
      simp [wl, List.getD_eq_getElem?_getD, this]
    simp only [Seam.entry, this]
  exact ⟨hn.trans l, fun m hm x hx => by rw [w m hm x 0 (by simp), w m hm x 1 (by simp)]; exact h.2 m hm x hx⟩

theorem keep_spec (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {m} (h : Constant K.D m K.free) (w : Slice U64) (hw : 4 ≤ w.length) seed blind :
    curve.Curve.keep c m w seed blind ⦃ y => if blind then ∃ l : List U64, l.length = 4 ∧ num l = beNat (bl seed.val) ∧ y.2.val = l ++ w.val.drop 4 else y.2 = w ⦄ := by
  unfold curve.Curve.keep
  cases blind
  · simp
  obtain ⟨l, l4, ln, ls⟩ := seed_words seed
  simp only [if_true]
  refine spec_bind (four_words_spec _ w seed l l4 hw ls) fun u hu => ?_
  have := m.property
  step as ⟨i, hi⟩; step as ⟨s, back, e, ls, hb⟩
  refine spec_bind (Pₘ := fun _ => True) (by unfold system.wipe arch.escape; step*) fun z _ => ?_
  refine spec_bind (clear_spec g r (h.of f.constants fun c hc => ?_)) fun _ _ => ?_
  · rw [hb, List.setSlice!, List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
  exact (spec_ok _).2 ⟨l, l4, ln, hu⟩

variable (g : K.Good) (f : Fine K) (fc : fineComb K.D) (fp : finePrepare K.D)
include g f fc fp

theorem prepare_spec {c : curve.Curve L} (r : Ready K c) {T} mu re w (words : T) s point seed (h : Lends mu re words s) {i} (hi : i = 0 ∨ i = 3) {enough shape : Usize}
    (he : enough.val = if i = 3 then 10379 else 28199) (hs : shape.val = if i = 3 then 1 else i) :
    curve.Curve.prepare mu c w words enough shape point seed (i == 3) ⦃ y => match y.1 with
    | .Ok x => enough.val ≤ s.length ∧ ∃ P t, Names C (half point 0) (half point 1) P ∧ Begun (if i = 3 then (factorFor true (bl seed.val) : C.F) else 1) (K.D.comb i).shape P t ∧
        Combed K re x enough.val i t fun w => i = 3 → num ((w.drop 10368).take 4) = beNat (bl seed.val)
    | .Err _ => s.length < enough.val ∨ ¬ ∃ P, Names C (half point 0) (half point 1) P ⦄ := by
  obtain ⟨back, e, lend⟩ := h
  simp only [finePrepare, Bool.and_eq_true, decide_eq_true_eq] at fp
  obtain ⟨⟨⟨⟨⟨size, w0⟩, w3⟩, -⟩, -⟩, -⟩ := fp
  have hL : L.val ≤ 72 := by rw [r.size, ← (g.ok.of false).size]; exact size
  have big : 10379 ≤ enough.val ∧ Seam.words K.D i + 7 ≤ enough.val := by rcases hi with rfl | rfl <;> simp at he <;> omega
  unfold curve.Curve.prepare
  rw [e, bind_tc_ok]
  refine spec_bind (aligned_spec s enough) fun a ha => ?_
  split at ha; swap
  · subst ha; simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact .inl (by scalar_tac)
  obtain ⟨v, rfl, v8⟩ := ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (index_from s v (by omega)) ?_
  rintro ⟨s0, b0⟩ ⟨e0, k0⟩
  have l0 : s0.length = s.length - v.val := by simp only [Slice.length] at *; rw [e0]; simp
  refine spec_bind (point_words point hL) fun pt ⟨x, y, ep, ex, ey⟩ => ?_
  refine spec_bind (comb_of_spec g f fc r (i := i) (by omega) w.p hs s0 (by omega) pt ep seed (fun _ => rfl) (by omega)) ?_
  rintro ⟨made, p, s1⟩ ⟨cm, l1, -, res⟩
  simp only [ex, ey] at cm l1 res k0 ⊢
  have e1 := k0 s1 (l1.trans l0)
  have l2 : (b0 s1).length = s.length := by simp only [Slice.length] at *; rw [e1]; simp; omega
  unfold curve.SEED_AT
  step as ⟨j, hj⟩
  refine spec_bind (index_from (b0 s1) j (by omega)) ?_
  rintro ⟨s2, b1⟩ ⟨e2, k1⟩
  have l3 : s2.length = s.length - j.val := by simp only [Slice.length] at *; rw [e2]; simp [l2]
  cases made with
  | Err _ =>
    simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_bind (keep_spec g f r cm s2 (by omega) _ _) ?_
    rintro ⟨_, _⟩ -
    simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Names] using .inr (by simpa using res)
  | Ok _ =>
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
    refine spec_bind (keep_spec g f r cm s2 (by omega) _ _) ?_
    rintro ⟨m, s3⟩ k
    obtain ⟨hx, hy, P, Z, t, hP, -, sc, tb, z⟩ := res
    rw [if_neg (by omega)] at z
    have l4 : s3.length = s2.length := by
      split at k
      · obtain ⟨l, l4, -, k⟩ := k; simp only [Slice.length] at *; rw [k]; simp; omega
      · exact congrArg _ k
    have e3 := k1 s3 (by omega)
    have d : (b1 s3).val.drop v.val = s1.val.take 10368 ++ s3.val := by
      simp only [Slice.length] at *
      rw [e3, e1, List.take_append, List.append_assoc, List.take_take, List.drop_left' (by simp; omega), List.length_take]; congr 2; omega
    have l5 : (b1 s3).length = s.length := by simp only [Slice.length] at *; rw [e3]; simp; omega
    have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    refine spec_bind (Pₘ := fun y => y.val = K.layout) (by have := r.params.method; step*; simp [*, Nat.shiftRight_eq_div_pow]; omega) fun _ hz => ?_
    refine (spec_ok _).2 ⟨by omega, P, t, ⟨hx, hy, hP⟩, z ▸ sc, ⟨congrArg (·.kind) r.params.field, hz⟩, v8, _, lend _ l5, by omega, ?_⟩
    simp only [d]
    have lt : (s1.val.take 10368).length = 10368 := by simp only [Slice.length] at *; simp; omega
    rcases hi with rfl | rfl
    · obtain rfl : s3 = s2 := k
      have : s3.val = s1.val.drop 10368 := by
        simp only [Slice.length] at *
        rw [e2, e1, List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append, List.length_take]; congr 1; omega
      rw [this, List.take_append_drop]; exact ⟨tb, nofun⟩
    · obtain ⟨l, l4, ln, k⟩ := k
      exact ⟨tb.below f w3 (by decide) (by rw [List.take_left' lt]) (by simp [lt]), fun _ => by rw [List.drop_left' lt, k, List.take_left' l4, ln]⟩

theorem prepare_key_spec {c : curve.Curve L} (r : Ready K c) {T} mu re w (words : T) s point (h : Lends mu re words s) : curve.Curve.prepare_key mu c w words point ⦃ y => match y.1 with
    | .Ok key => 28199 ≤ s.length ∧ Keyed K re key (half point 0) (half point 1)
    | .Err _ => s.length < 28199 ∨ ¬ ∃ P, Names C (half point 0) (half point 1) P ⦄ := by
  unfold curve.Curve.prepare_key
  step as ⟨n, hn⟩
  refine spec_bind (prepare_spec g f fc fp r mu re w words s point _ h (i := 0) (.inl rfl) hn (by unfold comb.PUBLIC; rfl)) ?_
  rintro ⟨_ | _, w1⟩ k <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, hn, bind_tc_ok, Std.uncurry] at k ⊢
  · obtain ⟨n, P, t, a, b, c, d, u, e, l, tb, -⟩ := k
    exact (spec_ok _).2 ⟨n, show Keyed K re (_, point) _ _ from ⟨rfl, rfl, P, t, a, b, c, d, u, e, l, tb, trivial⟩⟩
  · simpa using k

theorem prepare_peer_spec {c : curve.Curve L} (r : Ready K c) {T} mu re w (words : T) s point seed (h : Lends mu re words s) : curve.Curve.prepare_peer mu c w words point seed ⦃ y => match y.1 with
    | .Ok peer => 10379 ≤ s.length ∧ Peered K re (L := L) peer (half point 0) (half point 1) (bl seed.val)
    | .Err _ => s.length < 10379 ∨ ¬ ∃ P, Names C (half point 0) (half point 1) P ⦄ := by
  unfold curve.Curve.prepare_peer
  step as ⟨n, hn⟩
  step as ⟨j, hj⟩
  refine spec_bind (prepare_spec g f fc fp r mu re w words s point seed h (i := 3) (.inr rfl) hn hj) ?_
  rintro ⟨_ | _, w1⟩ k <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, hn, bind_tc_ok, Std.uncurry] at k ⊢
  · obtain ⟨n, P, t, a, b, c, d, u, e, l, tb, z⟩ := k
    exact (spec_ok _).2 ⟨n, show Peered K re (L := L) _ _ _ _ from ⟨P, t, a, b, c, d, u, e, l, tb, z trivial⟩⟩
  · simpa using k

/-- A comb of G. -/
theorem base_spec {c : curve.Curve L} (r : Ready K c) {i} (hi : i < 2) (p : comb.Program) {shape : Usize} (hs : shape.val = i) (tb : Slice U64) (ht : Seam.words K.D i ≤ tb.length)
    {x y : Nine} (hx : num x.val = C.gx) (hy : num y.val = C.gy) seed : curve.Curve.comb_of c p shape tb (.make 2#usize [x, y]) seed false ⦃ z =>
      z.1 = .Ok () ∧ ∃ t, Begun 1 (K.D.comb i).shape C.G t ∧ Tabled C K.D K.X K.split i z.2.2.val t ⦄ := by
  refine spec_mono (comb_of_spec g f fc r (i := i) (by omega) p (by rw [if_neg (by omega)]; exact hs) tb ht _ (x := x) (y := y) (by simp) seed fun _ => by simp; omega) ?_
  rintro ⟨_ | _, p, s⟩ ⟨-, -, -, k⟩ <;> simp only [hx, hy] at k
  · obtain ⟨-, -, P, Z, t, hP, -, sc, tb, z⟩ := k
    rw [if_neg (by omega), if_neg (by omega)] at z
    obtain rfl : P = C.G := hP.point_eq C.G_isAff
    subst z; exact ⟨rfl, t, sc, tb⟩
  · exact absurd ⟨C.gx_lt, C.gy_lt, _, C.G_isAff⟩ k

theorem with_spec {cpu} {bits : Usize} (hL : L.val = 48 ∧ bits.val = 384 ∧ C = P384 ∨ L.val = 66 ∧ bits.val = 521 ∧ C = P521)
    (small : K.D.method ≤ 10 ∧ K.layout ≤ 5) (p : ∀ m : Usize, m.val = K.D.method + 256 * K.layout → curve.Parameters.new bits cpu m ⦃ c => Params K c ⦄) : MakesWith K L cpu := by
  intro words w way hway
  replace p := p way hway
  have fq := fp
  simp only [finePrepare, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fq
  obtain ⟨⟨⟨-, sum⟩, few, jn⟩, last⟩ := fq
  have size : L.val = C.bytes := by rcases hL with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact a
  unfold curve.Curve.with
  refine spec_bind (Pₘ := fun i => i.val ≤ 10) (by simp only [lift, spec_ok, UScalar.val_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans_le (by omega)) fun i0 z0 => ?_
  step as ⟨ch, _⟩
  have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  refine spec_bind (Pₘ := (· = true)) (by rw [if_pos (by scalar_tac)]; unfold curve.COMB_FOURS; step*; simp [*, Nat.shiftRight_eq_div_pow]; omega) ?_
  rintro _ rfl
  simp only [curve.check, if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [massert, if_pos (by rcases hL with ⟨a, -⟩ | ⟨a, -⟩ <;> simp <;> scalar_tac), bind_tc_ok]
  refine spec_bind (Pₘ := (· = bits)) ?_ ?_
  · rcases hL with ⟨a, b, -⟩ | ⟨a, b, -⟩
    · rw [if_pos (by scalar_tac), spec_ok]; scalar_tac
    · rw [if_neg (by scalar_tac), spec_ok]; scalar_tac
  rintro _ rfl
  refine spec_bind p fun c hc => ?_
  step as ⟨n, hn⟩
  refine spec_bind (aligned_spec words n) fun a ha => ?_
  split at ha; swap
  · subst ha; simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    scalar_tac
  obtain ⟨v, rfl, v8⟩ := ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, comb.Program.open]
  refine spec_bind (index_from words v (by omega)) ?_
  rintro ⟨s0, b0⟩ ⟨e0, -⟩
  have l0 : 40880 ≤ s0.length := by simp only [Slice.length] at *; rw [e0]; simp; omega
  refine spec_bind (g.programs _ c s0 hc.field rfl rfl rfl hc (by unfold Kit.room; omega)) ?_
  rintro ⟨⟨start, made, win⟩, p1, s1⟩ ⟨hm, hw, l1, room, pr⟩
  simp only [Kit.room] at hm hw l1 room pr ⊢
  obtain ⟨sa, sb, sc, sd, es, ha, -⟩ := hc.shapes
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e2 : start.val[21]! = i2 := by simp [h2, h1]
  rw [e2] at room pr
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have e5 : i5.val = (i2.val + 7) / 8 * 8 := by rw [← h3, ← and_not7, ← h4]; scalar_tac
  refine spec_bind (core.slice.Slice.split_at_mut.spec s1 i5 (by omega)) ?_
  rintro ⟨⟨programs, tables⟩, k1⟩ ⟨-, l2, e3, -⟩
  unfold comb.PUBLIC
  step as ⟨s, hs⟩
  obtain rfl : s = sa := by simp [hs, es]
  have cnt := ha.count
  step as ⟨j5, k5⟩
  step with Shaped.at_spec ha jn as ⟨j6, k6⟩
  rw [k5, cnt, last] at k6
  step as ⟨j7, k7⟩
  step as ⟨j8, k8⟩
  step as ⟨i6, h6⟩
  have e6 : i6.val = (Seam.words K.D 0 + 7) / 8 * 8 := by rw [← k6, ← k7, ← and_not7, ← k8]; exact h6
  refine spec_bind (core.slice.Slice.split_at_mut.spec tables i6 (by simp only at l2; omega)) ?_
  rintro ⟨⟨pub, sec⟩, k2⟩ ⟨l3, l4, -⟩
  simp only at l2 l3 l4 e3
  unfold curve.Curve.without_base
  simp only [bind_assoc]
  step as ⟨z, _⟩
  have more (n) : (nl (s1.val.take i2.val)).drop n <+: (nl programs.val).drop n := by
    simp only [e3, nl, List.map_take]; exact (List.take_prefix_take_left (by omega)).drop _
  have r : Ready K (L := L) { c, programs, start, made, windows := .repeat 2#usize 0#usize, «public» := z, secret := z } := ⟨size, hc, pr.imp (fun pr j hj => (pr j hj).trans (more _)) fun pr h => (pr h).imp_right (·.trans (more _)), hm⟩
  refine spec_bind PARAMETERS_spec fun a ea => ?_
  step as ⟨i7, h7⟩
  have : i7.val < 2 := by rcases hL with ⟨-, b, -⟩ | ⟨-, b, -⟩ <;> omega
  step as ⟨a2, e7⟩
  step as ⟨y, ey⟩
  step as ⟨x, ex⟩
  have row : a2.val.map (num ·.val) = [C.p, C.n, C.b, C.gx, C.gy] := by
    have := congrArg (·[i7.val]?) ea
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [a.property]; assumption), ← e7] at this
    rcases hL with ⟨-, b, rfl⟩ | ⟨-, b, rfl⟩ <;> rw [h7, b] at this <;> exact Option.some.inj this
  have hx : num x.val = C.gx := by have := congrArg (·[3]?) row; rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [a2.property]; decide)] at this; exact ex ▸ Option.some.inj this
  have hy : num y.val = C.gy := by have := congrArg (·[4]?) row; rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [a2.property]; decide)] at this; exact ey ▸ Option.some.inj this
  refine spec_bind (base_spec g f fc fp r (i := 0) (by decide) p1 rfl pub (by omega) hx hy _) ?_
  rintro ⟨_, p2, t0⟩ ⟨rfl, u0⟩
  simp only [bind_tc_ok, Std.uncurry]
  step as ⟨i8, h8⟩
  refine spec_bind (base_spec g f fc fp r (i := 1) (by decide) p2 h8 sec (by omega) hx hy _) ?_
  rintro ⟨_, p3, t1⟩ ⟨rfl, u1⟩
  simp only [bind_tc_ok, Std.uncurry]
  refine (spec_ok _).2 ⟨by omega, size, hc, r.programs, hm, ?_, u0, u1⟩
  rw [e2] at hw
  unfold Tabling at hw ⊢; split at hw <;> rename_i q
  · rwa [if_pos q]
  · obtain ⟨a, x, y⟩ := hw
    rw [if_neg q]; exact ⟨a, x, y.trans (by simp only [e3, nl, List.map_take]; exact (List.take_prefix_take_left (by omega)).drop _)⟩

theorem new_spec {cpu} {bits : Usize} (hL : L.val = 48 ∧ bits.val = 384 ∧ C = P384 ∨ L.val = 66 ∧ bits.val = 521 ∧ C = P521)
    (z : K.D.method = 0 ∧ K.layout = 0) (p : curve.Parameters.new bits cpu 0#usize ⦃ c => Params K c ⦄) : Makes K L cpu := fun words w => by
  unfold curve.Curve.new curve.METHOD
  exact with_spec g f fc fp hL (by omega) (fun m q => UScalar.eq_of_val_eq (j := 0#usize) (q.trans (by simp [z])) ▸ p) words w _ (by simp [z])

end NistP.Small.Aeneas
