import Refine.FrazilRobust.Proof.Story.Reread
/-! The parts of the reader of a case. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (index_eq index_eq' push_eq slice_index_eq)
open Refine.SeedEngineFirm (birthBytes)
open frazil_robust.story (Story)
open frazil_robust.letter (Reader)
open frazil.key (Group)
open seed_engine (Abort)
open Common (Bytes)

/-- take cuts the next bytes off. -/
theorem take_cut (r : Reader) (b : Slice U8) (n : Usize) (h : r.val ≤ b.val.length) : ∃ x r', Reader.take r b n = ok (x, r') ∧
    match cutOff n.val ((bytes b.val).drop r.val) with
    | .ok y => ∃ v, x = .Ok v ∧ bytes v.val = y.1 ∧ v.val.length = n.val ∧ r'.val ≤ b.val.length ∧ (bytes b.val).drop r'.val = y.2
    | .error e => x = .Err e := by
  unfold cutOff
  by_cases c : r.val + n.val ≤ b.val.length
  · obtain ⟨y, r', e, hy, hr⟩ := take_ok r b n c
    rw [if_pos (by simp; omega)]
    exact ⟨_, _, e, y, rfl, by rw [hy, bytes_take, bytes_drop], by simp [hy]; omega, by omega, by rw [hr, List.drop_drop]⟩
  · rw [if_neg (by simp; omega)]
    exact ⟨_, _, take_err r b n (by omega), rfl⟩
theorem among_iff (S a : U32) : (S &&& ~~~a) = 0#u32 ↔ S.val &&& a.val = S.val := by
  have : S.bv &&& ~~~a.bv = 0 ↔ S.bv &&& a.bv = S.bv := by
    simp only [BitVec.eq_of_getElem_eq_iff, BitVec.getElem_and, BitVec.getElem_not]
    exact forall₂_congr fun i _ => by cases S.bv[i] <;> cases a.bv[i] <;> simp
  exact ⟨fun h => congrArg BitVec.toNat (this.1 (congrArg UScalar.bv h)), fun h => Scalar.ueq (this.2 (BitVec.eq_of_toNat_eq h))⟩

theorem take_source (W : Words64) (g : Group) (hp : Robust g.profile) (s : Story) (b : Slice U8) (r : Reader) (h : r.val ≤ b.val.length)
    (hs : s.sources.val.length < 2 ^ 32) : Story.take_source s g b r ⦃ x s' r' =>
      match (do let u ← cutOff 171 ((bytes b.val).drop r.val); let y ← sourceIn g u.1; pure (y, u.2) : Except Abort _) with
      | .ok y => ∃ a v, x = .Ok a ∧ (a = true ↔ s.signers.val &&& crew y.1 = s.signers.val) ∧ s' = { s with sources := v } ∧ v.val = s.sources.val ++ [y.1] ∧
          r'.val ≤ b.val.length ∧ (bytes b.val).drop r'.val = y.2
      | .error e => x = .Err e ⦄ := by
  have := size_max W
  obtain ⟨x, r', e, hx⟩ := take_cut r b 171#usize h
  have eb : items.Source.BYTES = ok 171#usize := by
    obtain ⟨x, e, h⟩ := spec_imp_exists (sources W).1
    exact e.trans (congrArg ok (UScalar.eq_of_val_eq h))
  simp only [Story.take_source, eb, e, bind_tc_ok, uncurry_apply_pair]
  change match cutOff 171 _ with | .ok y => _ | .error e => _ at hx
  rcases ec : cutOff 171 ((bytes b.val).drop r.val) with k | y <;> rw [ec] at hx
  · simp [hx, error_bind]
  obtain ⟨v, rfl, h1, h2, h3, h4⟩ := hx
  simp only [branch_ok, bind_tc_ok, ok_bind]
  refine spec_bind ((SeedEngineFirm.Proof.births_holds W).2.2 g.kid g.setup v) fun z hz => ?_
  rcases z with z | z
  swap; · exact absurd hz.2 (by simp at h2; omega)
  obtain ⟨z1, z2, z3⟩ := hz
  have lz := congrArg List.length z3
  rw [birth_length, bytes_length] at lz
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (source_new W g hp z (by simp at h2; omega)) fun w hw => ?_
  rw [← sourceIn_birth z1 z2, z3, h1] at hw
  rcases es : sourceIn g y.1 with k | u <;> rw [es] at hw <;> rcases w with w | w <;> try exact hw.elim
  · simpa [error_bind, Matches] using hw
  obtain rfl : w = u := hw
  obtain ⟨q, eq, hq⟩ := push_eq s.sources w (by omega)
  simp only [branch_ok, bind_tc_ok, items.Source.preparers, lift, eq, spec_ok, ok_bind]
  exact ⟨_, q, rfl, by rw [decide_eq_true_eq, among_iff]; rfl, rfl, hq, h3, h4⟩
theorem sourcesIn_succ (g : Group) (n : ℕ) (b : Bytes) : sourcesIn g (n + 1) b =
    (do let u ← cutOff 171 b; let y ← sourceIn g u.1; pure (y, u.2) : Except Abort _) >>= fun y => (fun r => (y.1 :: r.1, r.2)) <$> sourcesIn g n y.2 := by
  simp [sourcesIn]
theorem take_sources (W : Words64) (g : Group) (hp : Robust g.profile) (s : Story) (b : Slice U8) (r : Reader) (n : Usize) (h : r.val ≤ b.val.length)
    (hs : s.sources.val = []) (hn : n.val < 256) : Story.take_sources s g b r n ⦃ x s' r' =>
      match sourcesIn g n.val ((bytes b.val).drop r.val) with
      | .ok y => ∃ a v, x = .Ok a ∧ (a = true ↔ ∀ z ∈ y.1, s.signers.val &&& crew z = s.signers.val) ∧ s' = { s with sources := v } ∧ v.val = y.1 ∧
          r'.val ≤ b.val.length ∧ (bytes b.val).drop r'.val = y.2
      | .error e => x = .Err e ⦄ := by
  unfold Story.take_sources Story.take_sources_loop
  let I (k : ℕ) (x : Story × Reader × Bool × Option Abort) : Prop := match x.2.2.2 with
    | some e => sourcesIn g n.val ((bytes b.val).drop r.val) = .error e
    | none => ∃ v, x.1 = { s with sources := v } ∧ v.val.length = k ∧ x.2.1.val ≤ b.val.length ∧
      (x.2.2.1 = true ↔ ∀ z ∈ v.val, s.signers.val &&& crew z = s.signers.val) ∧
      sourcesIn g n.val ((bytes b.val).drop r.val) = (fun y => (v.val ++ y.1, y.2)) <$> sourcesIn g (n.val - k) ((bytes b.val).drop x.2.1.val)
  refine spec_bind (index_loop _ I (I n.val) _ _ _ (by simp) ⟨s.sources, rfl, by simp [hs], h, by simp [hs], by simp [hs]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s1, r1, good, _ | f⟩ hi e hI
    · obtain ⟨v, rfl, h1, h2, h3, h4⟩ := hI
      obtain ⟨⟨x, s2, r2⟩, e2, hx⟩ := spec_imp_exists (take_source W g hp { s with sources := v } b r1 h2 (by dsimp only; omega))
      rw [show n.val - i.val = n.val - (i.val + 1) + 1 by omega, sourcesIn_succ] at h4
      simp only [uncurry'_pair] at hx h4
      simp only [Story.take_sources_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, if_true, e2]
      split at hx <;> rename_i y ey <;> rw [ey] at h4
      · obtain ⟨a, w, rfl, k1, rfl, k2, k3, k4⟩ := hx
        refine (spec_ok _).2 ⟨_, rfl, w, rfl, by simp [k2, h1], k3, by simp [k2, k1, h3, or_imp, forall_and], ?_⟩
        rw [h4, ok_bind, k4, k2]; simp
      · subst hx
        exact (spec_ok _).2 ⟨_, rfl, h4⟩
    · simp only [Story.take_sources_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_some]
      exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro it it' ⟨s1, r1, good, f⟩ e hI
    simp only [Story.take_sources_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hI⟩
  · rintro ⟨s1, r1, good, _ | f⟩ hI
    · obtain ⟨v, rfl, -, h2, h3, h4⟩ := hI
      rw [h4, Nat.sub_self]
      exact (spec_ok _).2 ⟨good, v, rfl, by simpa using h3, rfl, (List.append_nil _).symm, h2, rfl⟩
    · rw [show sourcesIn _ _ _ = _ from hI]
      exact (spec_ok _).2 rfl

theorem cast_byte (b : Slice U8) (i : Usize) (h : i.val < b.val.length) :
    ∃ x, Slice.index_usize b i = ok x ∧ (UScalar.cast .Usize x).val = ((bytes b.val).getD i.val 0).val ∧ (UScalar.cast .Usize x).val < 256 :=
  ⟨_, slice_index_eq b i h, by rw [bytes_getD h]; scalar_tac, by scalar_tac⟩
theorem zeros64 : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := zeros_eq _
theorem take_steps (W : Words64) (s : Story) (b : Slice U8) (n : ℕ) (hb : b.val.length = 2 * n) (hn : n < 256) (hs : s.steps.val = []) (y : Tale)
    (hy : y.steps = (chunks 2 n (bytes b.val)).map strideIn) : Story.take_steps s b ⦃ x s' => ∃ v, s' = { s with steps := v } ∧
      v.val.map strideOf = y.steps ∧ x.1.val = y.masked ∧ x.1.val < 2 ^ 16 ∧ x.2.1.val ≤ x.1.val ∧ (x.2.2 = true ↔ y.InTurn) ∧ (y.InTurn → x.2.1.val = y.released) ⦄ := by
  have := size_max W
  have ly : y.steps.length = n := by simp [hy, chunks]
  unfold Story.take_steps Story.take_steps_loop
  step as ⟨m, hm⟩
  have hm : m.val = n := by scalar_tac
  let I (k : ℕ) (x : Story × Usize × Usize × Bool) : Prop := ∃ v, x.1 = { s with steps := v } ∧ v.val.map strideOf = y.steps.take k ∧
    x.2.1.val = y.maskedIn k ∧ x.2.1.val ≤ 255 * k ∧ x.2.2.1.val ≤ x.2.1.val ∧ (x.2.2.2 = true → y.releasedIn k + x.2.2.1.val = x.2.1.val) ∧
    (x.2.2.2 = true ↔ ∀ j (h : j < y.steps.length), j < k → y.steps[j].released = y.maskedIn j - y.releasedIn j ∧ 0 < y.steps[j].masked + y.steps[j].released)
  refine spec_bind (index_loop _ I (I m.val) _ _ _ (by simp) ⟨s.steps, rfl, by simp [hs], rfl, by simp, by simp, fun _ => rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨_, all, waits, good⟩ hi e ⟨v, rfl, h1, h2, h3, h4, h5, h6⟩
    dsimp only at h2 h3 h4 h5 h6
    simp only [Story.take_steps_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨j, hj⟩
    obtain ⟨a, ea, ha, la⟩ := cast_byte b j (by omega)
    simp only [ea, bind_tc_ok]
    step as ⟨j', hj'⟩
    step as ⟨k, hk⟩
    obtain ⟨c, ec, hc, lc⟩ := cast_byte b k (by omega)
    simp only [ec, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨t, ht⟩
    obtain ⟨w, ew, hw⟩ := push_eq v ⟨Array.repeat 64#usize 0#u8, UScalar.cast .Usize a, UScalar.cast .Usize c⟩
      (by have := congrArg List.length h1; simp at this; omega)
    have li : i.val < y.steps.length := by omega
    have gi : y.steps[i.val] = ⟨zeros 64, (UScalar.cast .Usize a).val, (UScalar.cast .Usize c).val⟩ := by
      simp only [hy, ← strides_eq, List.getElem_map, List.getElem_range, ha, hc, hj, hk, hj']
    have m1 := Tale.maskedIn_succ y li
    have m2 := Tale.releasedIn_succ y li
    rw [gi] at m1 m2
    dsimp only at m1 m2
    simp only [ew, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, w, rfl, by rw [hw, List.map_append, h1, List.take_succ_eq_append_getElem li, gi, ← zeros64]; rfl, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, fun x => ?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv] at x ⊢
      have := h5 x.1; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]
      refine ⟨fun x j h l => ?_, fun x => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
        · exact h6.1 x.1 j h l
        · have := h5 x.1; rw [gi]; dsimp only; omega
      · have g := h6.2 fun j h l => x j h (by omega)
        have := h5 g
        have := x _ li (by omega)
        rw [gi] at this
        dsimp only at this
        exact ⟨g, by omega, by omega⟩
  · rintro it it' ⟨_, all, waits, good⟩ e hI
    simp only [Story.take_steps_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hI⟩
  · rintro ⟨_, all, waits, good⟩ ⟨v, rfl, h1, h2, h3, h4, h5, h6⟩
    dsimp only at h2 h3 h4 h5 h6
    rw [hm, ← ly] at h1 h2 h3 h5 h6
    have k : good = true ↔ y.InTurn := h6.trans ((inTurn_iff y).trans (forall₂_congr fun _ h => by simp [h])).symm
    simp only [uncurry_apply_pair]
    step as ⟨d, hd⟩
    exact ⟨v, rfl, by simpa using h1, h2, by omega, by omega, k, fun x => by have := h5 (k.2 x); unfold Tale.released; omega⟩

theorem has_iff (y : Tale) (s : Story) (h : y.sources = s.sources.val) (k a c : ℕ) : y.Has k (a, c) ↔ ∃ h : a < s.sources.val.length,
    c < [s.sources.val[a].order.attempts.val, s.sources.val[a].order.kits.val, s.sources.val[a].order.coins.val][k]! := by
  simp only [Tale.Has, h, Option.mem_def, List.getElem?_eq_some_iff]
  exact ⟨fun ⟨_, ⟨l, e⟩, x⟩ => ⟨l, e ▸ x⟩, fun ⟨l, x⟩ => ⟨_, ⟨l, rfl⟩, x⟩⟩
theorem has_coin {g : Group} (y : Tale) (s : Story) (h : y.sources = s.sources.val) (hg : ∀ z ∈ y.sources, IsSource g z) :
    Story.has_coin s ⦃ r => (r = true ↔ y.Has 2 (pairIn s.coin)) ⦄ := by
  unfold Story.has_coin pairIn
  rw [has_iff y s h]
  rcases s.coin with ⟨a, c⟩
  simp only [uncurry_apply_pair]
  split <;> rename_i k
  · have k : a.val < s.sources.val.length := by scalar_tac
    have := (hg _ (by rw [h]; exact List.getElem_mem k)).body.1.2.2.1
    simp only [index_eq _ _ k, bind_tc_ok, show Array.index_usize frazil.items.MOST 2#usize = ok 128#usize by simp [Array.index_usize, Proof.MOST_val]]
    step as ⟨m, hm⟩
    simp [k]; scalar_tac
  · simp [show ¬ a.val < s.sources.val.length by scalar_tac]
theorem take_position (W : Words64) (y : Tale) (s : Story) (h : y.sources = s.sources.val) (b : Slice U8) (hb : b.val.length = 53)
    (h1 : s.positions.val.length < 2 ^ 32) (h2 : s.hashes.val.length < 2 ^ 32) : Story.take_position s b ⦃ x s' => ∃ u v,
      s' = { s with positions := u, hashes := v } ∧ u.val.map seatOf = s.positions.val.map seatOf ++ [seatIn (bytes b.val)] ∧
      v.val.map (bytes ·.val) = s.hashes.val.map (bytes ·.val) ++ [(bytes b.val).drop 5] ∧
      (x = true ↔ y.Has 0 (seatIn (bytes b.val)).attempt ∧ y.Has 1 (seatIn (bytes b.val)).kit) ⦄ := by
  have := size_max W
  obtain ⟨x0, e0, k0, l0⟩ := cast_byte b 0#usize (by simp [hb])
  obtain ⟨x1, e1, k1, l1⟩ := cast_byte b 1#usize (by simp [hb])
  obtain ⟨x2, e2, k2, l2⟩ := cast_byte b 2#usize (by simp [hb])
  obtain ⟨x3, e3, k3, l3⟩ := cast_byte b 3#usize (by simp [hb])
  obtain ⟨x4, e4, k4, l4⟩ := cast_byte b 4#usize (by simp [hb])
  simp only [Story.take_position, e0, e1, e2, e3, e4, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  generalize UScalar.cast .Usize x0 = a0, UScalar.cast .Usize x1 = a1, UScalar.cast .Usize x2 = a2, UScalar.cast .Usize x3 = a3,
    UScalar.cast .Usize x4 = a4 at *
  step as ⟨t, ht⟩
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  have lz : z.val.length = 48 := by simp [hz, hb]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ z (by simp [Slice.length, lz])) fun z' hz' => ?_
  subst hz'
  have es : seatIn (bytes b.val) = ⟨(a0.val, a1.val), (a2.val, n.val), [], (0, 0)⟩ := by
    have : number (((bytes b.val).drop 3).take 2) = ((bytes b.val).getD 3 0).val + 256 * ((bytes b.val).getD 4 0).val := by
      rw [List.drop_eq_getElem_cons (by simp [hb]), List.take_succ_cons, number_cons, number_byte, List.getD_eq_getElem _ _ (show 3 < _ by simp [hb])]
    rw [seatIn, this, hn, ht, k0, k1, k2, k3, k4]; rfl
  rw [es, has_iff y s h, has_iff y s h]
  refine spec_bind (Pₘ := fun x => x.1 = (Array.repeat 48#usize 0#u8).from_slice z' ∧
    (x.2 = true ↔ ∃ h : a0.val < s.sources.val.length, a1.val < s.sources.val[a0.val].order.attempts.val)) ?_ ?_
  · split <;> rename_i k
    · have k : a0.val < s.sources.val.length := by scalar_tac
      simp [index_eq' _ _ k, k]
    · simp [show ¬ a0.val < s.sources.val.length by scalar_tac]
  rintro ⟨_, f1⟩ ⟨rfl, g1⟩
  refine spec_bind (Pₘ := fun x => (x = true ↔ ∃ h : a2.val < s.sources.val.length, n.val < s.sources.val[a2.val].order.kits.val)) ?_ fun f2 g2 => ?_
  · split <;> rename_i k
    · have k : a2.val < s.sources.val.length := by scalar_tac
      simp [index_eq' _ _ k, k]
    · simp [show ¬ a2.val < s.sources.val.length by scalar_tac]
  simp only [items.Told.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  refine ⟨u, v, rfl, by rw [hu, List.map_append]; rfl, ?_, by rw [Bool.and_eq_true, g2]; exact and_congr_left' g1⟩
  rw [hv, List.map_append, List.map_singleton, Array.from_slice_val _ _ (by simpa using lz), hz, bytes_drop]
theorem take_positions (W : Words64) (y : Tale) (s : Story) (h : y.sources = s.sources.val) (b : Slice U8) (m : ℕ) (hb : b.val.length = 53 * m) (hm : m < 2 ^ 16)
    (h1 : s.positions.val = []) (h2 : s.hashes.val = []) : Story.take_positions s b ⦃ x s' => ∃ u v, s' = { s with positions := u, hashes := v } ∧
      u.val.map seatOf = (chunks 53 m (bytes b.val)).map seatIn ∧ v.val.map (bytes ·.val) = (chunks 53 m (bytes b.val)).map (·.drop 5) ∧
      (x = true ↔ ∀ z ∈ (chunks 53 m (bytes b.val)).map seatIn, y.Has 0 z.attempt ∧ y.Has 1 z.kit) ⦄ := by
  have := size_max W
  have ep : story.POSITION.val = 53 := by simp [story.POSITION]
  unfold Story.take_positions Story.take_positions_loop
  step as ⟨n, hn⟩
  have hn : n.val = m := by rw [hn, ep, Slice.len_val, Slice.length, hb]; simp
  refine index_loop _ (fun k (x : Story × Bool) => ∃ u v, x.1 = { s with positions := u, hashes := v } ∧
      u.val.map seatOf = (chunks 53 k (bytes b.val)).map seatIn ∧ v.val.map (bytes ·.val) = (chunks 53 k (bytes b.val)).map (·.drop 5) ∧
      (x.2 = true ↔ ∀ z ∈ (chunks 53 k (bytes b.val)).map seatIn, y.Has 0 z.attempt ∧ y.Has 1 z.kit)) _ _ _ _ (by simp)
    ⟨s.positions, s.hashes, rfl, by simp [h1, chunks], by simp [h2, chunks], by simp [chunks]⟩ ?_ ?_
  · rintro i it it' ⟨_, good⟩ hi e ⟨u, v, rfl, k1, k2, k3⟩
    simp only [Story.take_positions_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    rw [ep] at ha hc
    step as ⟨z, hz, lz⟩
    have ez : bytes z.val = ((bytes b.val).drop (53 * i.val)).take 53 := by
      rw [hz, List.slice, bytes_take, bytes_drop, ha, show c.val - 53 * i.val = 53 by omega]
    have l1 := congrArg List.length k1
    have l2 := congrArg List.length k2
    simp only [chunks, List.length_map, List.length_range] at l1 l2
    refine spec_bind (take_position W y { s with positions := u, hashes := v } h z (by simp only [Slice.length] at lz; omega) (by dsimp only; omega)
      (by dsimp only; omega)) ?_
    rintro ⟨f, _⟩ ⟨u', v', rfl, g1, g2, g3⟩
    have ch : chunks 53 (i.val + 1) (bytes b.val) = chunks 53 i.val (bytes b.val) ++ [bytes z.val] := by simp [chunks, List.range_succ, ez]
    refine (spec_ok _).2 ⟨_, rfl, u', v', rfl, by rw [ch, g1, k1]; simp, by rw [ch, g2, k2]; simp, ?_⟩
    rw [ch, List.map_append, List.forall_mem_append, Bool.and_eq_true, ← k3, g3]; simp
  · rintro it it' ⟨_, good⟩ e k
    simp only [Story.take_positions_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hn ▸ k⟩

end Refine.FrazilRobust.Proof
