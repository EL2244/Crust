import Refine.RimeWider.Proof.Session.Tools
/-! # Commit -/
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

/-- The pads of all attempts, read at once, are the pads of each attempt. -/
theorem unpack_pads (F : ℕ → Stream) (w : ℕ) : ∀ (n a k p : ℕ), k < n → p < 1536 →
    unpackAt ((List.range' a n).flatMap fun j => first (F j) (192 * w)) 0 w (1536 * k + p) = (F (a + k)).unpack w p
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, a, 0, p, _, hp => by
    have l : (first (F a) (192 * w)).length = 192 * w := by rw [first, List.length_ofFn]
    have b : w * (p + 1) ≤ 8 * (192 * w) := by nlinarith
    rw [List.range'_succ, List.flatMap_cons, mul_zero, zero_add, add_zero, ← AllLive.Tie.unpackAt_take _ (192 * w) _ _ _ (by omega),
      List.take_left' l, AllLive.Tie.unpackAt_first _ _ _ _ b]
  | n + 1, a, k + 1, p, h, hp => by
    have l : (first (F a) (192 * w)).length = 192 * w := by rw [first, List.length_ofFn]
    rw [List.range'_succ, List.flatMap_cons, show 1536 * (k + 1) + p = 8 * 192 + (1536 * k + p) by ring, AllLive.Tie.unpackAt_add,
      zero_add, ← add_zero (w * 192), ← AllLive.Tie.unpackAt_drop, List.drop_left' (by rw [l]; ring),
      unpack_pads F w n (a + 1) k p (by omega) hp, show a + 1 + k = a + (k + 1) by ring]
theorem lift_spec {ρ : Row} (hρ : ρ ∈ rows) (y : alloc.vec.Vec SignedPoly) {z : Pair} (hy : IsVec y.val z) (hz : Small (reach ρ.nonce) z)
    (v : alloc.vec.Vec Poly) (hv : v.val.length = 11) : party.attempt_loop0 ⟨0#usize, 11#usize⟩ y v ⦃ y' w =>
      y' = y ∧ w.val.length = 11 ∧ AllRed w.val 11 ∧ ∀ p < 2816, (word w.val p : Fq) = 1 * coef z p ⦄ := by
  unfold party.attempt_loop0
  refine index_loop _ (fun t (s : alloc.vec.Vec SignedPoly × alloc.vec.Vec Poly) => s.1 = y ∧ s.2.val.length = 11 ∧
    ∀ l < t, Red s.2.val[l]! ∧ ∀ j < 256, (((s.2.val[l]!).val[j]!).val : Fq) = ((y.val[l]!).val[j]!).val) _ _ _ (y, v) (by simp)
    ⟨rfl, hv, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro l it it' ⟨y', w⟩ hl e ⟨rfl, I1, I2⟩
    have hl : l.val < 11 := hl
    dsimp only at I1 I2
    unfold party.attempt_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ l (by rw [hy.1]; exact hl)) fun a ha => spec_bind (lifted_words a (ha ▸ nonce_small hρ hy hz hl))
      fun b ⟨b1, b2⟩ => spec_bind (vec_put w l (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb, I1], fun m hm => ?_⟩
    show Red (back b).val[m]! ∧ ∀ j < 256, ((((back b).val[m]!).val[j]!).val : Fq) = _
    rw [hb, get_set _ _ _ _ (by omega)]
    split_ifs with c
    · exact ⟨b1, fun j hj => by rw [b2 j hj, ha, c]⟩
    · exact I2 m (by omega)
  · rintro it it' ⟨y', w⟩ e ⟨rfl, I1, I2⟩
    unfold party.attempt_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, I1, ⟨I1.ge, fun l hl => (I2 l hl).1⟩, fun p hp => ?_⟩
    rw [one_mul, word, (I2 _ (by show _ < 11; omega)).2 _ (by omega), ← hy.2 p hp, co]
theorem cells_spec (r : params.Row) (hb : 10 ≤ r.bits.val ∧ r.bits.val ≤ 11) (w : alloc.vec.Vec Poly) (hl : w.val.length = 6)
    (hw : AllRed w.val 6) : party.attempt_loop1 ⟨0#usize, 6#usize⟩ r w ⦃ r' v => r' = r ∧ v.val.length = 6 ∧
      ∀ p < 1536, word v.val p = (word w.val p + word w.val p / 2 ^ 10) / 2 ^ (23 - r.bits.val) ⦄ := by
  unfold party.attempt_loop1
  refine index_loop _ (fun t (s : alloc.vec.Vec Poly) => s.val.length = 6 ∧ (∀ l, t ≤ l → s.val[l]! = w.val[l]!) ∧
    ∀ l < t, ∀ j < 256, ((s.val[l]!).val[j]!).val =
      (((w.val[l]!).val[j]!).val + ((w.val[l]!).val[j]!).val / 2 ^ 10) / 2 ^ (23 - r.bits.val)) _ _ _ w (by simp)
    ⟨hl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro l it it' s hi e ⟨I1, I2, I3⟩
    have hi : l.val < 6 := hi
    unfold party.attempt_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_put s l (by omega)) ?_
    rintro ⟨a, back⟩ ⟨ha, hback⟩
    rw [← getElem!_pos s.val l.val, I2 _ le_rfl] at ha
    refine spec_bind (high_spec r.bits a hb (ha ▸ hw.2 _ hi)) fun z hz => (spec_ok _).2 ⟨_, rfl, by simp [hback, I1], fun m hm => ?_,
      fun m hm j hj => ?_⟩
    · rw [hback, get_set _ _ _ _ (by omega), if_neg (by omega), I2 m (by omega)]
    · rw [hback, get_set _ _ _ _ (by omega)]
      split_ifs with c
      · rw [hz j hj, ha, c]
      · exact I3 m (by omega) j hj
  · rintro it it' s e ⟨I1, -, I3⟩
    unfold party.attempt_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, I1, fun p hp => I3 _ (by show _ < 6; omega) _ (by omega)⟩
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g)
include hX hg
theorem attempt_spec (token : Array U8 64#usize) (k : Usize) (hk : k.val < 2 ^ 16) (cells : Slice Poly) (hc : cells.val.length = 6) :
    party.attempt x token k cells ⦃ y v => ∃ z, IsVec y.1.val z ∧ Small (reach g.ρ.nonce) z ∧
      sample g.ρ.nonce (φ.flow "nonce" [bytes token.val, le 2 k.val]) = (if y.2 then some z else none) ∧ v.val.length = 6 ∧
      AllUnder (2 ^ g.ρ.bits) v.val 6 ∧
      ∀ p < 1536, word v.val p = (word cells.val p + g.cell (entry (image (g.A φ) z) p)) % 2 ^ g.ρ.bits ⦄ := by
  have hρ := hg.row.listed
  have ⟨_, _, b10, b11, _⟩ := (tame hρ).session
  have eb := hg.row.session.2.1
  have c1 : (UScalar.cast .U16 k).val = k.val := by scalar_tac
  unfold party.attempt
  simp only [lift, bind_tc_ok, L_val, K_val]
  refine spec_bind (Refine.Gauss.blocks_spec hg.nonce) fun n en => spec_bind (hX.nonce token _ n (by omega)) fun bl hbl => ?_
  rw [c1, show n.val = 320 from en] at hbl
  refine spec_bind (draw_spec hg.nonce bl.deref _ (by rw [deref_val]; exact hbl)) ?_
  rintro ⟨y, fine⟩ ⟨z, z1, z2, z3⟩
  step as ⟨i2, e2⟩
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v lv => spec_bind (wiped_new_spec _ _) fun u eu => ?_
  step as ⟨i3, e3⟩
  obtain rfl : i3 = 11#usize := UScalar.eq_of_val_eq (by rw [e3]; rfl)
  refine spec_bind (lift_spec hρ y z1 z2 u (by rw [eu, lv, e2])) ?_
  rintro ⟨y', w⟩ ⟨rfl, w1, w2, w3⟩
  refine spec_bind (image_spec hg.mat w.deref (by rw [deref_val]; exact w1) (by rw [deref_val]; exact w2)) fun m ⟨m1, m2, m3⟩ =>
    spec_bind (cells_spec x.row (by omega) m m1 m2) ?_
  rintro ⟨r, c⟩ ⟨rfl, c2, c3⟩
  rw [deref_val, image_of w3, one_smul] at m3
  refine spec_bind (padded_add_spec c.deref _ cells (by omega) (by rw [deref_val, c2, hc])) fun s ⟨s1, s2, s3⟩ => ?_
  rw [hc, eb] at s2 s3
  refine (spec_ok _).2 ⟨z, z1, z2, z3, s1.trans hc, s2, fun p hp => ?_⟩
  rw [s3 p hp, deref_val, c3 p hp, eb, ← m3, entry_fqs m2 hp]
  rfl
theorem commit_loop_spec (token : Array U8 64#usize) (cells : alloc.vec.Vec Poly) (hc : cells.val.length = 6 * g.ρ.K) {Y : ℕ → Option Pair}
    (hY : Y = fun k => sample g.ρ.nonce (φ.flow "nonce" [bytes token.val, le 2 k])) :
    party.Signer.commit_loop ⟨0#usize, x.row.attempts⟩ x.row x.gid x.pk x.key x.fraction x.salt x.head x.origin x.digests x.holders x.low
      x.steer x.nonce x.pad x.trials token cells (alloc.vec.Vec.new _) true ⦃ v nonces good =>
        v.val.length = 6 * g.ρ.K ∧ AllUnder (2 ^ g.ρ.bits) v.val (6 * g.ρ.K) ∧ (good = true ↔ ∀ k < g.ρ.K, (Y k).isSome) ∧
        nonces.val.length = g.ρ.K ∧ ∀ k < g.ρ.K, ∃ y, IsVec (nonces.val[k]!).val y ∧ Small (reach g.ρ.nonce) y ∧
          (∀ z, Y k = some z → z = y) ∧ ∀ p < 1536, word v.val (1536 * k + p) =
            (word cells.val (1536 * k + p) + g.cell (entry (image (g.A φ) y) p)) % 2 ^ g.ρ.bits ⦄ := by
  have ⟨_, _, _, _, _, _, hK⟩ := (tame hg.row.listed).session
  have eK := hg.row.session.2.2.2.1
  unfold party.Signer.commit_loop
  refine index_loop _ (fun t (s : alloc.vec.Vec Poly × alloc.vec.Vec (alloc.vec.Vec SignedPoly) × Bool) =>
    s.1.val.length = 6 * g.ρ.K ∧ (∀ l < 6 * t, Under (2 ^ g.ρ.bits) s.1.val[l]!) ∧ (∀ l, 6 * t ≤ l → s.1.val[l]! = cells.val[l]!) ∧
    (s.2.2 = true ↔ ∀ k < t, (Y k).isSome) ∧ s.2.1.val.length = t ∧ ∀ k < t, ∃ y, IsVec (s.2.1.val[k]!).val y ∧
      Small (reach g.ρ.nonce) y ∧ (∀ z, Y k = some z → z = y) ∧ ∀ p < 1536, word s.1.val (1536 * k + p) =
        (word cells.val (1536 * k + p) + g.cell (entry (image (g.A φ) y) p)) % 2 ^ g.ρ.bits)
    _ _ _ (cells, alloc.vec.Vec.new _, true) (by simp)
    ⟨hc, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, by simp, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro k it it' ⟨c, ns, good⟩ hk e ⟨I1, I2, I3, I4, I5, I6⟩
    dsimp only at I1 I2 I3 I4 I5 I6
    unfold party.Signer.commit_loop.body
    simp only [e, bind_tc_ok, K_val]
    step as ⟨j2, e2⟩
    step as ⟨j3, e3⟩
    step as ⟨j4, e4⟩
    refine spec_bind (vec_range_mut c j2 j4 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨b1, b2⟩
    have ls : s.val.length = 6 := by rw [b1, List.length_take, List.length_drop]; omega
    refine spec_bind (attempt_spec hX hg token k (by omega) s ls) ?_
    rintro ⟨⟨y, fine⟩, z⟩ ⟨u, u1, u2, u3, u4, u5, u6⟩
    have eY : Y k.val = if fine then some u else none := by rw [hY]; exact u3
    have get (l : ℕ) : (back z).val[l]! = if j2.val ≤ l ∧ l < j4.val then z.val[l - j2.val]! else c.val[l]! := by
      rw [b2 z (by omega)]; exact splice_get _ _ (by omega) (by omega) l
    have := usize_big
    refine spec_bind (alloc.vec.Vec.push_spec ns y (by omega)) fun ns' hns => (spec_ok _).2 ⟨_, rfl, ?_, fun l hl => ?_, fun l hl => ?_,
      ?_, by simp [hns, I5], fun m hm => ?_⟩
    · show (back z).val.length = _
      rw [b2 z (by omega)]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    · show Under _ (back z).val[l]!
      rw [get]; split_ifs
      exacts [u5.2 _ (by omega), I2 l (by omega)]
    · show (back z).val[l]! = _
      rw [get, if_neg (by omega), I3 l (by omega)]
    · show (good && fine) = true ↔ _
      rw [Bool.and_eq_true, I4, Nat.forall_lt_succ_right, eY]
      cases fine <;> simp
    · dsimp only
      rw [hns, List.getElem!_eq_getElem?_getD]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with a | a
      · obtain ⟨y', p1, p2, p3, p4⟩ := I6 m a
        rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        exact ⟨y', p1, p2, p3, fun p hp => by rw [← p4 p hp, word, word, get, if_neg (by omega)]⟩
      · subst a
        rw [← I5, List.getElem?_concat_length, I5]
        refine ⟨u, u1, u2, fun z' ez => ?_, fun p hp => ?_⟩
        · rw [eY] at ez
          cases fine
          · cases ez
          · exact (Option.some.inj ez).symm
        · have f1 : word (back z).val (1536 * k.val + p) = word z.val p := by
            rw [AllLive.Tie.word_six, word, get, if_pos (by omega), show 6 * k.val + p / 256 - j2.val = p / 256 by omega]
          have f2 : word s.val p = word cells.val (1536 * k.val + p) := by
            rw [AllLive.Tie.word_six, word, b1, range_get _ _ _ _ (by omega), I3 _ (by omega), show j2.val = 6 * k.val by omega]
          rw [f1, u6 p hp, f2]
  · rintro it it' ⟨c, ns, good⟩ e ⟨I1, I2, -, I4, I5, I6⟩
    unfold party.Signer.commit_loop.body
    simp only [e, bind_tc_ok]
    rw [eK] at I2 I4 I5 I6
    exact (spec_ok _).2 ⟨_, rfl, I1, ⟨I1.ge, I2⟩, I4, I5, I6⟩
omit hg in
theorem commit_spec {x : party.Signer} {a : Signer} (h : IsKeyed φ x a) (fresh : Array U8 48#usize) :
    x.commit fresh ⦃ (Gives (Sends IsCommitted) · (a.commit φ (bytes fresh.val))) ⦄ := by
  have hg := h.group
  have hρ := hg.row.listed
  have ⟨_, _, b10, b11, _, _, hK⟩ := (tame hρ).session
  have eK := hg.row.session.2.2.2.1
  have eb := hg.row.session.2.1
  have big := usize_big
  unfold party.Signer.commit
  refine spec_bind (Pₘ := fun y => y = (x.g.row.test, false)) ?_ ?_
  · have t := hg.row.test
    cases c : x.g.row.test
    · exact (spec_ok _).2 rfl
    · exact (spec_ok _).2 rfl
    · rw [c] at t; exact t.elim
  rintro _ rfl
  simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, AllLive.Tie.array_full, bind_tc_ok, lift, K_val, alloc.vec.Vec.deref_mut]
  refine spec_bind (key_spec h x.i (h.party.1 ▸ h.party.2)) fun key ek => spec_bind (hX.token x.g.gid x.i key fresh) fun tk et =>
    spec_bind (hX.seed tk) fun sd es => spec_bind (padded_len_spec hg.row) fun len el =>
    spec_bind (hX.commitPad x.g.gid x.i _ 0#usize _ len (by rw [eK]; show 0 + _ ≤ _; omega) (by omega)) fun pads ep => ?_
  rw [ek, hg.gid, h.party.1] at et
  rw [Same, to_slice_val, hg.gid, h.party.1, eK, el] at ep
  step as ⟨n, en⟩
  have lp : pads.val.length = 192 * a.g.ρ.bits * a.g.ρ.K := by
    rw [← bytes_length, ep, List.length_flatMap]; simp [H_length, mul_comm]
  refine spec_bind (take_spec pads.deref _ n (by omega) (by omega) (by rw [deref_val, lp, en, eK, eb]; exact le_of_eq (by ring)))
    fun v ⟨v1, _, v3⟩ => spec_bind (wiped_new_spec _ _) fun cells ec =>
    spec_bind (commit_loop_spec hX hg tk cells (by rw [ec, v1, en, eK]) rfl) ?_
  rintro ⟨c, ns, good⟩ ⟨c1, c2, g1, n1, c3⟩
  unfold Signer.commit
  dsimp only
  simp only [uncurry_apply_pair]
  rw [← show bytes tk.val = φ.H _ _ from et, ← show bytes sd.val = φ.H _ _ 48 from es]
  generalize hY : (fun k => sample ((32 * a.g.ρ.V, 1), (a.g.ρ.V, 1)) (φ.flow "nonce" [bytes tk.val, le 2 k])) = Y
  replace g1 : good = true ↔ ∀ k ∈ List.range a.g.ρ.K, (Y k).isSome := by simp only [List.mem_range]; rw [← hY]; exact g1
  refine spec_bind (ct.open_spec _ good) fun b eb' => ?_
  subst eb'
  split
  swap
  · rename_i c0
    rw [every_none (mt g1.2 c0), must_none]
    exact refuses rfl
  rename_i c0
  rw [every_some (g1.1 c0), must_some]
  generalize hy : (fun m => if m ∈ List.range a.g.ρ.K then (Y m).getD 0 else 0) = y
  have c4 (k : ℕ) (hk : k < a.g.ρ.K) : IsVec (ns.val[k]!).val (y k) ∧ Small (reach a.g.ρ.nonce) (y k) ∧ ∀ p < 1536,
      word c.val (1536 * k + p) = (word cells.val (1536 * k + p) + a.g.cell (entry (image (a.g.A φ) (y k)) p)) % 2 ^ a.g.ρ.bits := by
    obtain ⟨z, z1, z2, z3, z4⟩ := c3 k hk
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 (g1.1 c0 k (List.mem_range.2 hk))
    have : y k = z := by
      rw [← hy]; dsimp only
      rw [if_pos (List.mem_range.2 hk), eu, Option.getD_some]; exact z3 u (by rw [← hY] at eu; exact eu)
    exact this ▸ ⟨z1, z2, z4⟩
  refine spec_bind (hX.commit x.g.gid x.i _) fun d ed => spec_bind (ct.open_spec _ d) fun d' e' =>
    spec_bind (padded_len_spec hg.row) fun len' el' => ?_
  subst e'
  rw [to_slice_val, hg.gid, h.party.1] at ed
  have m1 : x.g.row.attempts.val * len'.val ≤ 210 * 2112 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (Usize.mul_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by show 64 + _ ≤ _; omega)) fun i3 e3 =>
    spec_bind (alloc.vec.from_elem_spec _ 0#u8 i3 rfl) fun out ⟨o1, _⟩ => ?_
  replace e3 : i3.val = 64 + i2.val := e3
  have lo : out.val.length = 64 + 32 * a.g.ρ.bits * (6 * a.g.ρ.K) := by rw [o1, List.length_replicate, e3, e2, eK, el']; ring
  refine spec_bind (AllLive.Tie.vec_upto_mut out 64#usize (by rw [lo]; simp)) ?_
  rintro ⟨s2, back⟩ ⟨b1, b2⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s2 _ (by simp [b1])) fun s4 e4 => ?_
  have l4 : s4.val = d'.val := by rw [e4, to_slice_val]
  have lb : (back s4).val = d'.val ++ out.val.drop 64 := by rw [b2 s4 (by rw [l4]; simp), l4]; rfl
  have lb' : (back s4).val.length = out.val.length := by rw [lb, List.length_append, List.length_drop, lo]; simp
  refine spec_bind (put_spec c.deref _ (back s4).slice 64#usize (by omega) (by omega) (by rw [deref_val, c1, eb]; exact c2)
    (by rw [deref_val, c1, eb]; exact (lb'.trans lo).ge)) fun z hz => ?_
  rw [deref_val, c1, eb] at hz
  refine (spec_ok _).2 ⟨⟨⟨hg.gid, h.party.1, hρ⟩, rfl, ⟨n1, fun k hk => ⟨(c4 k hk).1, (c4 k hk).2.1⟩⟩, rfl, ed⟩, ?_⟩
  show bytes z.val = _
  have w64 : (bytes (back s4).val).take 64 = bytes d'.val := by rw [lb, bytes_append]; exact List.take_left' (by simp)
  rw [hz.1, List.drop_of_length_le, List.append_nil]
  · refine congrArg₂ (· ++ ·) (w64.trans ed) ?_
    rw [packed_eq]
    refine AllLive.Tie.packed_congr fun p hp => ?_
    have e := (c4 (p / 1536) (by omega)).2.2 (p % 1536) (by omega)
    have f := unpack_pads (fun k => φ.flow "commit-pad" [a.g.gid φ, le 2 a.i, bytes sd.val, le 2 k]) a.g.ρ.bits a.g.ρ.K 0 (p / 1536)
      (p % 1536) (by omega) (by omega)
    rw [Nat.div_add_mod] at e f
    rw [zero_add] at f
    have f' : word cells.val p = a.g.pad φ a.i (bytes sd.val) (p / 1536) (p % 1536) := by
      rw [ec, v3 p (by rw [en, eK]; exact hp), deref_val, ep, eb]; exact f
    rw [e, f', add_comm]
  · rw [bytes_length, packed_eq, AllLive.Tie.packed_length]; exact (lb'.trans lo).le
end Refine.RimeWider.Session
