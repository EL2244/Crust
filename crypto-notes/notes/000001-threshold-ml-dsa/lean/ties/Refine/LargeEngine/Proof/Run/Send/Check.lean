import Refine.LargeEngine.Proof.Run.Send.Places
/-! Pads on the terms of the check, the opening of Y and the last list. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof
namespace Sends
variable {r : run.Run} {s : Party} [W : Fact Words64]

/-! ## Terms under pads -/
def padTurn (s : Party) (x : Party.Sending) (y : Vector) : Option Party.Sending := match y with
  | some (ρ, g) => (fun z => (x.1 ++ z.1, z.2)) <$> s.padded ρ (bitsOf ρ) g x.2
  | none => some x
def Small (v : Vector) : Prop := v.grid.count < 2 ^ 40 ∧ v.grid.planes * v.grid.count < 2 ^ 44
omit W in
theorem forall₂_set {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) (i : ℕ) {x y} (e : R x y) :
    List.Forall₂ R (a.set i x) (b.set i y) := by
  induction h generalizing i with
  | nil => simp
  | cons h t ih => cases i <;> simp [*]
theorem pad_spec (me : Usize) (hm : me.val = s.me) (pads : Slice mldsa.keccak.Stream) (d : base.Data) (v : Vector) (hd : IsData d v)
    (x z : Party.Sending) (hS : AreFrom pads.val x.2) (hv : Small v) (hz : padTurn s x v = some z) :
    run.pad me pads d ⦃ pads' d' => AreFrom pads'.val z.2 ∧ ∃ v', IsData d' v' ∧ z.1 = x.1 ++ v'.text ∧ Small v' ⦄ := by
  rcases Pairs.isData_cases hd with ⟨rfl, rfl⟩ | ⟨u, g, rfl, rfl, hu⟩ | ⟨u, g, rfl, rfl, hu⟩ | ⟨u, g, rfl, rfl, hu⟩ | ⟨u, g, rfl, rfl, hu⟩ |
    ⟨u, g, rfl, rfl, hu⟩
  · obtain rfl : x = z := Option.some.inj hz
    exact (spec_ok _).2 ⟨hS, none, hd, by simp [Vector.text], hv⟩
  all_goals
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨b, hb, p, c, rfl⟩ := padded_some ha
    simp only [run.pad]
    refine spec_bind (Calls.macs.add_pads_spec _ me pads _ hS u g hu b (hm ▸ hb) hv.2) ?_
    rintro ⟨pads', u'⟩ ⟨h1, h2⟩
    refine (spec_ok _).2 ⟨h1, some (_, b.1), ?_, rfl, by simpa only [Small, Vector.grid, Option.map_some, Option.getD_some, p, c] using hv⟩
    exact h2
theorem padded_spec (k : Keys) (hk : Fit k) (hm : r.me.val = s.me) (hr : r.round.val = s.round) (hv : bytes r.view.val = s.view)
    (x : alloc.vec.Vec base.Data) (v : List Vector) (hx : AreData x.val v) (hl : v.length ≤ 64) (hs : ∀ u ∈ v, Small u) (t : Text)
    (ht : Wrote t []) (b : Bytes) (hb : s.sums k v = some b) :
    run.Run.padded r k x t ⦃ t' => ∃ l, Wrote t' l ∧ l.length < 2 ^ 60 ∧ textBytes l = b ⦄ := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hb
  replace hy : v.foldlM (padTurn s) ([], padsOf k s.round s.view) = some y := hy
  have len := hx.length_eq
  unfold run.Run.padded
  step as ⟨p, hp⟩
  rw [hr, hv] at hp
  refine spec_bind (Pₘ := fun x' => ∃ u, AreData x'.val u ∧ Light u ∧ y.1 = u.flatMap Vector.text) ?_ ?_
  · unfold run.Run.padded_loop
    refine index_loop _ (fun i (a : alloc.vec.Vec base.Data × alloc.vec.Vec mldsa.keccak.Stream) => ∃ z u,
      (v.take i).foldlM (padTurn s) ([], padsOf k s.round s.view) = some z ∧ AreFrom a.2.val z.2 ∧ AreData a.1.val u ∧
      u.length = v.length ∧ u.drop i = v.drop i ∧ z.1 = (u.take i).flatMap Vector.text ∧ ∀ a ∈ u, Small a) _ _ _ _ (by simp)
      ⟨_, v, rfl, hp, hx, rfl, rfl, rfl, hs⟩ ?_ ?_
    · rintro i it it' ⟨a, p⟩ hi en ⟨z, u, h1, h2, h3, h4, h5, h6, h7⟩
      have hi : i.val < v.length := by simpa [len] using hi
      have hi' : i.val < a.val.length := by rw [h3.length_eq]; omega
      have e : u.getD i.val none = v[i.val] := by simpa [hi] using congrArg (·.getD 0 none) h5
      have := Pairs.umax
      obtain ⟨z', hz⟩ := foldlM_some hi h1 hy
      simp only [run.Run.padded_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, Build.idxMut _ _ hi']
      step with pad_spec r.me hm p.slice _ _ (e ▸ forall₂_getD h3 hi' none) z z' h2 (hs _ (List.getElem_mem hi)) hz as ⟨p', d', g1, v', g2, g3, g4⟩
      refine ⟨_, rfl, z', u.set i.val v', (foldlM_next hi h1).trans hz, g1, ?_, by simpa using h4, ?_, ?_, fun b hb => ?_⟩
      · dsimp only
        rw [Build.vec_val (by have := a.property; simp; omega)]
        exact forall₂_set h3 _ g2
      · rw [List.drop_set_of_lt (by omega), ← List.drop_drop, h5, List.drop_drop]
      · rw [Pairs.flat_take _ _ (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self, g3, h6]
      · rcases List.mem_or_eq_of_mem_set hb with c | rfl
        exacts [h7 b c, g4]
    · rintro it it' ⟨a, p⟩ en ⟨z, u, h1, -, h3, h4, -, h6, h7⟩
      simp only [run.Run.padded_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      rw [List.take_of_length_le (by simp [len])] at h1
      rw [List.take_of_length_le (by simp [len, h4])] at h6
      obtain rfl : z = y := Option.some.inj (h1.symm.trans hy)
      exact (spec_ok _).2 ⟨_, rfl, u, h3, ⟨by omega, fun a ha => ⟨(h7 a ha).1, by have := (h7 a ha).2; omega⟩⟩, h6⟩
  · rintro x' ⟨u, h1, h2, h3⟩
    refine spec_mono (Calls.macs.put_spec t [] ht _ u (by rw [deref_val]; exact h1) (by simp) h2) fun t' h => ⟨_, h3 ▸ h, ?_, rfl⟩
    have := Pairs.sum_le (f := fun a : Vector => a.text.length) fun a ha => Pairs.light_text h2 ha
    have := h2.1
    rw [h3, List.length_flatMap]
    omega

/-! ## Tests with rows -/
omit W in
theorem width_bits (ρ : Ring) : Width ρ (bitsOf ρ) := by cases ρ <;> simp [Width, bitsOf]
omit W in
theorem degree_le (ρ : Ring) : degreeOf ρ ≤ 256 := by cases ρ <;> simp [degreeOf]
omit W in
theorem filterMap_next {α β : Type} {f : α → Option β} {l : List α} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).filterMap f = (l.take i).filterMap f ++ (f l[i]).toList ∧
      ∀ y, f l[i] = some y → (l.filterMap f)[((l.take i).filterMap f).length]? = some y := by
  refine ⟨by rw [List.take_succ_eq_append_getElem hi, List.filterMap_append]; cases e : f l[i] <;> simp [e], fun y e => ?_⟩
  have : l.filterMap f = (l.take i).filterMap f ++ y :: (l.drop (i + 1)).filterMap f := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi, List.filterMap_append, List.filterMap_cons_some e]
  simp [this]
omit W in
/-- The mask of the last list and the cover of a ring with rows. -/
theorem row_ok {P : Plan} (h : Formed P) {x : Ring × program.Rows} (hx : x ∈ rowsIn P) : x.1 ≠ .Huge ∧
    Has P x.2.last x.1 (degreeOf x.1 / coords x.1) .OneWhole ∧ Lies P x.2.cover (.Zero x.1 true) (degreeOf x.1) := by
  obtain ⟨T, hT, e⟩ := List.mem_filterMap.1 hx
  obtain ⟨R, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have := (h.tests T hT).2
  simp only [e'] at this
  exact ⟨this.1, this.2.2.2.2.2.2.2.1.1, this.2.2.2.2.2.2.2.2.1⟩
theorem open_any_spec (h : Seen r s) {ρ : Ring} (e : ρ ≠ .Huge) (d : base.Data) (g : Grid) (hd : IsData d (some (ρ, g))) (p : g.planes = coords ρ)
    (c : g.count = degreeOf ρ) (w : Words) (hw : Lies s.plan w (.Zero ρ true) (degreeOf ρ)) (t : Text) (l : Bits) (ht : Wrote t l)
    (hl : l.length < 2 ^ 60) : run.Run.open_any r ρ d w t ⦃ t' =>
      Wrote t' (l ++ (g.addScaled (wordsIn s.drafts w 0 (degreeOf ρ)) (-1)).text ρ (bitsOf ρ)) ⦄ := by
  have one {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) [HeldLaws H ρ] : (do
      let x ← base.seen H d
      let i ← base.Ring.degree ρ
      let x' ← run.Run.draft H r w 0#usize i
      let m ← H.BaseInst.neg 1#u64
      let y ← Planes.add_scaled H.BaseInst x x' m
      let b ← base.Ring.bits ρ
      Text.put_all H.BaseInst t y b) ⦃ t' => Wrote t' (l ++ (g.addScaled (wordsIn s.drafts w 0 (degreeOf ρ)) (-1)).text ρ (bitsOf ρ)) ⦄ := by
    step with Calls.seen_spec H d g hd as ⟨x, hx, _⟩
    step as ⟨i, hi⟩
    step with draft_of H h hw 0#usize i rfl hi as ⟨x', hx', p'⟩
    step with Calls.Base.minus_spec H.BaseInst as ⟨m, hm⟩
    step with Calls.Planes.add_scaled_spec H.BaseInst x _ hx x' _ hx' m _ hm c.symm (p.trans p'.symm).le as ⟨y, hy⟩
    step as ⟨b, hb⟩
    exact hb ▸ Calls.Text.put_all_spec H.BaseInst t l ht y _ hy b hl (hb ▸ Pairs.width_bits H.BaseInst) (by
      simp only [addScaled_planes, addScaled_count, p, c]; cases ρ <;> simp [coords, degreeOf])
  cases ρ <;> simp only [run.Run.open_any, Calls.Planes.clone_eq _ _ core.clone.CloneU64 fun _ => rfl,
    Calls.Planes.clone_eq _ _ core.clone.CloneU32 fun _ => rfl, bind_tc_ok]
  exacts [one onBit, one onSmall, one onWide, one onQ, absurd rfl e]
theorem open_spec (h : Seen r s) (K : Proving) (hc : K.map (·.ring) = (rowsIn s.plan).map (·.1)) (tests : Slice Test)
    (e : tests.val = s.plan.tests.val) (y : Slice base.Data) (hy : AreData y.val K.opened) (t : Text) (ht : Wrote t []) :
    run.Run.open r tests y t ⦃ t' => Wrote t' (s.opening K) ∧ (s.opening K).length < 2 ^ 60 ⦄ := by
  have P := h.ready.plan.1
  have := tests_le P
  have := Pairs.umax
  have lc : K.length = (rowsIn s.plan).length := by simpa using congrArg List.length hc
  have lo : K.opened.length = K.length := List.length_map _
  obtain ⟨f, ef⟩ : ∃ f : (Ring × program.Rows) × Vector → Bits, f = fun x =>
    (x.2.grid.addScaled (wordsIn s.drafts x.1.2.cover 0 (degreeOf x.1.1)) (-1)).text x.1.1 (bitsOf x.1.1) := ⟨_, rfl⟩
  rw [Party.opening, ← ef]
  unfold run.Run.open run.Run.open_loop
  refine index_loop _ (fun i (u : Text × Usize) => u.2.val = ((s.plan.tests.val.take i).filterMap fun T => T.rows.map (T.ring, ·)).length ∧
    u.2.val ≤ i ∧ Wrote u.1 ((((rowsIn s.plan).zip K.opened).take u.2.val).flatMap f) ∧
    ((((rowsIn s.plan).zip K.opened).take u.2.val).flatMap f).length ≤ 2 ^ 30 * i) _ _ _ _ (by simp) ⟨rfl, by simp, ht, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, a⟩ hi en ⟨h1, h2, h3, h4⟩
    have hi : i.val < tests.val.length := by simpa using hi
    have hi' : i.val < s.plan.tests.val.length := e ▸ hi
    obtain ⟨n1, n2⟩ := filterMap_next (f := fun T : Test => T.rows.map (T.ring, ·)) hi'
    dsimp only at h1 h2 h3 h4
    simp only [run.Run.open_loop.body, en, bind_tc_ok, uncurry_apply_pair, Build.sidx _ _ hi, e]
    cases er : s.plan.tests.val[i.val].rows with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simp [n1, er, h1], by dsimp only; omega, h3, by dsimp only; omega⟩
    | some R =>
      obtain ⟨ha, ea⟩ := List.getElem?_eq_some_iff.1 (h1 ▸ n2 (_, R) (by rw [er]; rfl) : (rowsIn s.plan)[a.val]? = _)
      obtain ⟨o1, -, o2⟩ := row_ok P (ea ▸ List.getElem_mem ha)
      have ha' : a.val < y.val.length := by rw [hy.length_eq]; omega
      have ec : K[a.val].ring = s.plan.tests.val[i.val].ring := by simpa [ha, lc, ea] using congrArg (·[a.val]?) hc
      have eo : K.opened[a.val] = some (K[a.val].ring, K[a.val].state.opened) := List.getElem_map _
      have isd := (List.forall₂_iff_get.1 hy).2 a.val ha' (by omega)
      simp only [List.get_eq_getElem, eo] at isd
      dsimp only at o1 o2 ⊢
      rw [← ec] at o1 o2 ea ⊢
      rw [Build.sidx _ _ ha', bind_tc_ok]
      step with open_any_spec h o1 _ _ isd rfl rfl _ o2 u _ h3 (by omega) as ⟨u', hu⟩
      step as ⟨a', ea'⟩
      have next := Pairs.flat_take f ((rowsIn s.plan).zip K.opened) (i := a.val) (by simp; omega)
      rw [List.getElem_zip, ea, eo] at next
      have len : (f ((K[a.val].ring, R), some (K[a.val].ring, K[a.val].state.opened))).length ≤ 2 ^ 15 * 256 := by
        rw [ef]
        refine (text_le (width_le o1 (width_bits _)) ((coords_le _).trans (by omega))).trans ?_
        exact Nat.mul_le_mul_left _ (degree_le _)
      refine ⟨_, rfl, by simp [n1, er, ea', h1], by dsimp only; omega, ?_⟩
      rw [ea', next, List.length_append]
      exact ⟨ef ▸ hu, by omega⟩
  · rintro it it' ⟨u, a⟩ en ⟨h1, -, h3, h4⟩
    simp only [run.Run.open_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    have n : tests.len.val = s.plan.tests.val.length := by simp [e]
    rw [n] at h1 h4
    rw [List.take_length] at h1
    rw [List.take_of_length_le (by rw [List.length_zip, h1]; exact min_le_left ..)] at h3 h4
    exact (spec_ok _).2 ⟨_, rfl, h3, by omega⟩
theorem last_spec (h : Seen r s) : run.Run.prove_loop ⟨0#usize, r.plan.tests.len⟩ r.plan.tests r.points (alloc.vec.Vec.new _) ⦃ v =>
    AreData v.val ((rowsIn s.plan).map fun x => s.points.getD x.2.last.val none) ⦄ := by
  have P := h.ready.plan.1
  have := tests_le P
  have := Pairs.umax
  rw [h.plan]
  unfold run.Run.prove_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec base.Data) => v.val.length ≤ i ∧ AreData v.val
    (((s.plan.tests.val.take i).filterMap fun T => T.rows.map (T.ring, ·)).map fun x => s.points.getD x.2.last.val none)) _ _ _ _ (by simp)
    ⟨by simp, .nil⟩ ?_ ?_
  · rintro i it it' v hi en ⟨h1, h2⟩
    have hi : i.val < s.plan.tests.val.length := by simpa using hi
    obtain ⟨n1, n2⟩ := filterMap_next (f := fun T : Test => T.rows.map (T.ring, ·)) hi
    simp only [run.Run.prove_loop.body, en, bind_tc_ok, uncurry_apply_pair, Build.idx _ _ hi]
    cases er : s.plan.tests.val[i.val].rows with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa [n1, er] using h2⟩
    | some R =>
      have o := (row_ok P (List.mem_of_getElem? (n2 (_, R) (by rw [er]; rfl)))).2.1.1
      have o' : R.last.val < r.points.val.length := by rw [h.points.length_eq, h.ready.points.1]; exact o
      simp only [Build.idx _ _ o', Calls.Data.clone_eq, bind_tc_ok]
      step as ⟨v', hv⟩
      refine ⟨_, rfl, by simp [hv]; omega, ?_⟩
      rw [hv, n1, er, List.map_append]
      exact List.rel_append h2 (.cons (forall₂_getD h.points o' none) .nil)
  · rintro it it' v en ⟨-, h2⟩
    simp only [run.Run.prove_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h2⟩

end Sends
end Refine.LargeEngine
