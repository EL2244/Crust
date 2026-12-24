import Refine.RimeWider.Proof.Session.Tools
/-! # The parts of Flag: picks, their hashes, pads and the share mod q -/
noncomputable section
namespace Refine.RimeWider.Session
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index fill_list slice_range vec_range vec_range_mut range_get drop_get splice_get replicate_get word_lt)
open AllLive.Tie.Steer (vec_put vec_put' rows_spec copy_spec)

theorem coin_len_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) : party.coin_len x ⦃ n => n.val = ρ.coins ⦄ := by
  have t := h.test
  unfold party.coin_len Row.coins
  cases c : x.test <;> cases d : ρ.test <;> rw [c, d] at t <;> first | exact t.elim | simp
theorem coins_le (ρ : Row) : ρ.coins ≤ 512 := by unfold Row.coins; split <;> omega
theorem hashes_eq [rime_wider.Ext] (picks : Slice (Option all_live.steer.Pick)) : party.hashes picks = all_live.party.hashes picks := by
  unfold party.hashes all_live.party.hashes party.hashes_loop all_live.party.hashes_loop party.hashes_loop.body
    all_live.party.hashes_loop.body params.HASH all_live.params.HASH
  rfl
theorem hashes_spec [rime_wider.Ext] (picks : Slice (Option all_live.steer.Pick)) {K : ℕ} (hK : K ≤ 805) (hl : picks.val.length = K)
    {P : ℕ → Option Picked} (h : ∀ k < K, Option.Rel IsPick picks.val[k]! (P k)) : party.hashes picks
      ⦃ v => bytes v.val = (List.range K).flatMap fun k => (P k).elim (List.replicate 49 0) fun p => 1 :: p.ct ⦄ := by
  rw [hashes_eq]
  refine spec_mono (AllLive.Tie.hashes_spec picks hK hl (cts := fun k => (P k.val).map (·.ct)) fun k => ?_) fun v hv => ?_
  · have := h k.val k.isLt
    generalize picks.val[k.val]! = o, P k.val = z at this
    cases this with
    | none => rfl
    | some h => exact congrArg some h.hash
  · rw [hv, AllLive.Tie.hashesBytes, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    exact List.flatMap_congr fun k _ => by cases P k.val <;> rfl
theorem value_spec (v : Slice SignedPoly) (p : Usize) (h : p.val < 256 * v.val.length) : party.value v p ⦃ x => x.val = co v.val p.val ⦄ := by
  unfold party.value
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  refine spec_bind (slice_index v i (by omega)) fun a ha => spec_mono (Refine.Mldsa.read_spec a j (by simp; omega)) fun x hx => ?_
  rw [hx, ha, ei, ej, co]
theorem pad_of_spec (pads : Slice SignedPoly) (k : Usize) (hk : k.val < 2 ^ 16) (h : 4 * k.val + 4 ≤ 256 * pads.val.length)
    (hs : ∀ d < 4, |co pads.val (4 * k.val + d)| < 2 ^ 20) : party.pad_of pads k ⦃ v => v.val = co pads.val (4 * k.val) +
      2 ^ 14 * co pads.val (4 * k.val + 1) + 2 ^ 28 * co pads.val (4 * k.val + 2) + 2 ^ 42 * co pads.val (4 * k.val + 3) ⦄ := by
  have four : accept.PAD_DRAWS = 4#usize := by unfold accept.PAD_DRAWS; rfl
  unfold party.pad_of party.pad_of_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (fill_list (fun a : Array I32 4#usize => a.val) _ (fun d (z : I32) => z.val = co pads.val (4 * k.val + d)) _ _ _
    (by simp) (by simp [four]) ?_ ?_) fun a ⟨_, a2, _⟩ => ?_
  · intro d it it' s _ hd e _ _ _
    have hd : d.val < 4 := by rwa [four] at hd
    unfold party.pad_of_loop.body
    simp only [e, bind_tc_ok, four]
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    refine spec_bind (value_spec pads j (by omega)) fun z hz => ?_
    step as ⟨b, hb⟩
    exact ⟨_, z, by rw [hz, ej, ei], by rw [hb]; simp, rfl⟩
  · intro it it' s e
    simp [party.pad_of_loop.body, e]
  · have a3 (d : ℕ) (hd : d < 4) : (a.to_slice.val[d]!).val = co pads.val (4 * k.val + d) := by
      rw [to_slice_val]; exact a2 d (Nat.zero_le _) (by rwa [four])
    refine spec_mono (pad_spec a.to_slice (by simp) fun d hd => a3 d hd ▸ hs d hd) fun v hv => ?_
    rw [hv, a3 0 (by omega), a3 1 (by omega), a3 2 (by omega), a3 3 (by omega), add_zero]; rfl
/-- One draw for pads: its first part, within the sampler's range. -/
theorem pad_draw {s : gauss.Shape} (h : IsShape s (2 ^ 31, 1) (1, 1) 5 6) (bl : Slice Refine.Gauss.Block) (o : Stream)
    (hb : bl.val.map (bytes ·.val) = blocks o 320) (one two : Slice SignedPoly) (h1 : one.val.length = 5) (h2 : two.val.length = 6) :
    gauss.Shape.sample s bl one two ⦃ good one' two' => one'.val.length = 5 ∧ two'.val.length = 6 ∧
      sample ((2 ^ 31, 1), (1, 1)) o = (if good then some (flat 5 one'.val, flat 6 two'.val) else none) ∧
      ∀ p < 1280, |co one'.val p| < 2 ^ 20 ⦄ := by
  have hl : bl.val.length = 320 := by
    have k := congrArg List.length hb
    rwa [blocks, List.length_map, List.length_map, List.length_range] at k
  obtain ⟨r, e, d⟩ := spec_imp_exists (Refine.Gauss.sample_spec h bl one two hl h1 h2)
  obtain ⟨r', e', d'⟩ := spec_imp_exists (AllLive.Tie.sample_stream h bl o hb one two h1 h2)
  obtain rfl : r = r' := by rw [e] at e'; simpa using e'
  obtain ⟨good, one', two'⟩ := r
  rw [e]
  refine (spec_ok _).2 ⟨d'.1, d'.2.1, d'.2.2.1, fun p hp => ?_⟩
  exact (d.one_le.2 _ (by omega) _ (by omega)).trans_lt ((le_max_left _ _).trans_lt reach_pad)
variable [rime_wider.Ext] {φ : Fns}
theorem first_part_spec {x : group.Group} {ρ : Row} (h : IsRow x.row ρ) (v : alloc.vec.Vec Long) {y : Pair} (hv : IsVec v.val y)
    (hy : Small (2 ^ 44) y) : party.first_part_mod_q x v
      ⦃ w => w.val.length = 5 ∧ AllRed w.val 5 ∧ fqs 5 w.val = (ρ.D : Fq)⁻¹ • modq y.1 ⦄ := by
  have ⟨_, l2, _⟩ := (tame h.listed).L
  have hD : ρ.D ≤ 2 ^ 10 * 2520 := by
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ?_) l2
    rcases (tame h.listed).grid with c | c <;> omega
  have eQ : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
  unfold party.first_part_mod_q
  simp only [lift, bind_tc_ok, L_val, alloc.vec.Vec.deref_mut]
  refine spec_bind (scale_spec h) fun d ed => ?_
  have ec : (IScalar.hcast .U32 d).val = ρ.D := by
    rw [IScalar.hcast_val_eq, ed]; show ((ρ.D : ℤ) % 2 ^ 32).toNat = _; omega
  generalize IScalar.hcast UScalarTy.U32 d = d' at ec
  refine spec_bind (U32.sub_spec (by rw [eQ]; decide)) fun e ⟨ee, _⟩ => spec_bind (power_spec d' e (by rw [ec]; unfold q; omega))
    fun u ⟨u1, u2⟩ => ?_
  rw [ec, ee, eQ, show (2#u32 : U32).val = 2 from rfl, pow_inv] at u2
  have := hv.1
  step as ⟨s, es⟩
  have es : s.val = v.val.take 5 := by simpa [List.slice] using es
  refine spec_bind (copy_spec _ (fun _ => rfl) s) fun f ef => spec_bind (wiped_new_spec _ _) fun f' ef' => ?_
  subst ef'
  have lf : f'.val.length = 5 := by rw [ef, es, List.length_take, hv.1]; rfl
  have cf (p : ℕ) (hp : p < 1280) : co f'.val p = coef y p := by
    rw [← hv.2 p (by omega), co, co, ef, es, ← List.drop_zero (l := v.val), range_get _ _ _ _ (by omega), zero_add, List.drop_zero]
  refine spec_bind (reduce_spec f' (by omega) fun p hp => ?_) fun w ⟨w1, w2, w3⟩ => ?_
  · rw [cf p (by omega)]; exact (hy p).trans_lt (by norm_num)
  rw [lf] at w1 w2 w3
  refine spec_bind (scale_by_spec w.slice u (by show AllRed w.val w.val.length; rwa [w1]) u1) fun z ⟨z1, z2, z3⟩ => ?_
  replace z1 : z.val.length = 5 := z1.trans w1
  refine (spec_ok _).2 ⟨z1, w1 ▸ z2, funext fun p => ?_⟩
  have hp := p.isLt
  show (word z.val p.val : Fq) = _
  rw [z3 p.val (by show _ < 256 * w.val.length; omega), u2, Pi.smul_apply, smul_eq_mul, modq, ← coef_fst, ← cf _ hp, ← w3 _ (by omega)]
  rfl
variable (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g)
include hX hg
theorem picks_of_spec (mu : Array U8 64#usize) (w : Slice Poly) (hw : AllRed w.val (6 * g.ρ.K)) : party.picks_of x mu w ⦃ v =>
    v.val.length = g.ρ.K ∧ ∀ k < g.ρ.K, Option.Rel IsPick v.val[k]! (g.steer φ (bytes mu.val) (fqs 6 (w.val.drop (6 * k)))) ⦄ := by
  have ⟨_, _, _, _, _, _, hK⟩ := (tame hg.row.listed).session
  have eK := hg.row.session.2.2.2.1
  have := hw.1
  unfold party.picks_of party.picks_of_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec (Option all_live.steer.Pick)) => v.val.length = m ∧ ∀ k < m,
    Option.Rel IsPick v.val[k]! (g.steer φ (bytes mu.val) (fqs 6 (w.val.drop (6 * k))))) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro k it it' v hk e ⟨I1, I2⟩
    unfold party.picks_of_loop.body
    simp only [e, bind_tc_ok, K_val]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (slice_range w i1 i3 (by omega) (by omega)) fun s hs => ?_
    rw [show i3.val - i1.val = 6 by omega, e1] at hs
    have ls : s.val.length = 6 := by rw [hs, List.length_take, List.length_drop]; omega
    have ef : fqs 6 s.val = fqs 6 (w.val.drop (6 * k.val)) := funext fun p => by
      have := p.isLt
      rw [fqs, fqs, word, word, hs, range_get _ _ _ _ (by omega), drop_get]
    refine spec_bind (steer_spec hX hg mu s ls ⟨ls.ge, fun l hl => ?_⟩) fun o ho => ?_
    · rw [hs, range_get _ _ _ _ hl]; exact hw.2 _ (by omega)
    have := usize_big
    refine spec_bind (alloc.vec.Vec.push_spec v o (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, by simp [hv, I1], fun j hj => ?_⟩
    rw [hv, List.getElem!_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | a
    · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact I2 j a
    · rw [a, ← I1, List.getElem?_concat_length, I1, ← ef]; exact ho
  · rintro it it' v e I
    unfold party.picks_of_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eK ▸ I⟩
omit hg in
theorem pads_spec (x : party.Signer) (hg : IsGroup φ x.g g) (token label : Array U8 64#usize) {n : ℕ} (hn : n = (4 * g.ρ.K + 1279) / 1280)
    {G : ℕ → Option Pair} (hG : G = fun d => sample ((2 ^ 31, 1), (1, 1)) (φ.flow "score-pad" [bytes token.val, bytes label.val, le 2 d])) :
    party.Signer.pads x token label ⦃ out good => out.val.length = 5 * n ∧ (good = true ↔ ∀ d < n, (G d).isSome) ∧
      ∀ d < n, ∀ p : Fin (5 * 256), |co out.val (1280 * d + p.val)| < 2 ^ 20 ∧ ∀ y, G d = some y → co out.val (1280 * d + p.val) = y.1 p ⦄ := by
  have ⟨_, _, _, _, _, _, hK⟩ := (tame hg.row.listed).session
  have eK := hg.row.session.2.2.2.1
  have four : accept.PAD_DRAWS = 4#usize := by unfold accept.PAD_DRAWS; rfl
  unfold party.Signer.pads
  rw [L_val, K_val, four]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨d, ed⟩
  have ed' : d.val = n := by rw [ed, ei, e1, eK, hn]; omega
  step as ⟨i2, e2⟩
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v lv => spec_bind (wiped_new_spec _ _) fun out eo =>
    spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v1 l1 => spec_bind (wiped_new_spec _ _) fun spare es => ?_
  unfold party.Signer.pads_loop
  refine index_loop _ (fun t (s : alloc.vec.Vec SignedPoly × alloc.vec.Vec SignedPoly × Bool) => s.1.val.length = 5 * n ∧
    s.2.1.val.length = 6 ∧ (s.2.2 = true ↔ ∀ m < t, (G m).isSome) ∧ ∀ m < t, ∀ p : Fin (5 * 256),
      |co s.1.val (1280 * m + p.val)| < 2 ^ 20 ∧ ∀ y, G m = some y → co s.1.val (1280 * m + p.val) = y.1 p)
    _ _ _ (out, spare, true) (by simp) ⟨by rw [eo, lv]; omega, by rw [es, l1]; rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro m it it' ⟨o, sp, good⟩ hm e ⟨I1, I2, I3, I4⟩
    dsimp only at I1 I2 I3 I4
    unfold party.Signer.pads_loop.body
    simp only [e, bind_tc_ok, lift, L_val, alloc.vec.Vec.deref_mut]
    refine spec_bind (Refine.Gauss.blocks_spec hg.pad) fun c ec => spec_bind (hX.pad token label _ c (by omega)) fun bl hb => ?_
    have c1 : (UScalar.cast .U16 m).val = m.val := by scalar_tac
    rw [c1, show c.val = 320 from ec] at hb
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    refine spec_bind (vec_range_mut o j2 j4 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨b1, b2⟩
    have ls : s.val.length = 5 := by rw [b1, List.length_take, List.length_drop]; omega
    refine spec_bind (pad_draw hg.pad bl.deref _ (by rw [deref_val]; exact hb) s sp.slice ls I2) ?_
    rintro ⟨b, one, two⟩ ⟨z1, z2, z3, z4⟩
    have eG : G m.val = if b then some (flat 5 one.val, flat 6 two.val) else none := by rw [hG]; exact z3
    have get (l : ℕ) : (back one).val[l]! = if j2.val ≤ l ∧ l < j4.val then one.val[l - j2.val]! else o.val[l]! := by
      rw [b2 one (by omega)]; exact splice_get _ _ (by omega) (by omega) l
    refine (spec_ok _).2 ⟨_, rfl, ?_, z2, ?_, fun t ht p => ?_⟩
    · show (back one).val.length = _
      rw [b2 one (by omega)]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    · show (good && b) = true ↔ _
      rw [Bool.and_eq_true, I3, Nat.forall_lt_succ_right, eG]
      cases b <;> simp
    · have hp := p.isLt
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with a | a
      · have : co (back one).val (1280 * t + p.val) = co o.val (1280 * t + p.val) := by rw [co, co, get, if_neg (by omega)]
        rw [this]; exact I4 t a p
      · have : co (back one).val (1280 * t + p.val) = co one.val p.val := by
          rw [co, co, get, if_pos (by omega), show (1280 * t + p.val) / 256 - j2.val = p.val / 256 by omega,
            show (1280 * t + p.val) % 256 = p.val % 256 by omega]
        rw [this, a, eG]
        refine ⟨z4 _ hp, fun y hy => ?_⟩
        cases b
        · cases hy
        · rw [← Option.some.inj hy]; rfl
  · rintro it it' ⟨o, sp, good⟩ e ⟨I1, -, I3, I4⟩
    unfold party.Signer.pads_loop.body
    simp only [e, bind_tc_ok]
    rw [ed'] at I3 I4
    exact (spec_ok _).2 ⟨_, rfl, I1, I3, I4⟩
end Refine.RimeWider.Session
