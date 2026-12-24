import Refine.RimeWider.Proof.Session.Picks
/-! # Flag -/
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

variable {φ : Fns}
/-- Value p of the draws V for pads. -/
def drawn (V : ℕ → Pair) (p : ℕ) : ℤ := (V (p / 1280)).1 (.ofNat _ (p % 1280))
/-- Flag, once the seeds have opened their digests. -/
theorem flag_opened {a : Signer} {r : Revealed} {seeds : Bytes} (own : a.Owns φ r.c.owner) (len : seeds.length = 48 * a.g.ρ.T)
    (ef : (members r.S).find? (¬ a.g.Opens φ r.S r.digests seeds ·) = none) {P : ℕ → Option Picked} {lb : Bytes} {G : ℕ → Option Pair}
    (hP : P = fun k => a.g.steer φ r.mu (a.g.opened φ r.S r.sum seeds k))
    (hl : lb = φ.H "label" [r.ssid, (List.range a.g.ρ.K).flatMap fun k => (P k).elim (List.replicate 49 0) fun p => 1 :: p.ct])
    (hG : G = fun d => sample ((2 ^ 31, 1), (1, 1)) (φ.flow "score-pad" [r.c.tk, lb, le 2 d])) :
    ∃ B : (ℕ → Pair) → ℕ → Bool, (∀ V k, B V k = true ↔ ∃ p ∈ P k, Accepts a.g.ρ (r.c.y k) p.c (a.rest φ r.S)
      (drawn V (4 * k) + 2 ^ 14 * drawn V (4 * k + 1) + 2 ^ 28 * drawn V (4 * k + 2) + 2 ^ 42 * drawn V (4 * k + 3))
      (part (φ.H "coin" [r.c.tk, lb] (a.g.ρ.coins * a.g.ρ.K)) (a.g.ρ.coins * k) a.g.ρ.coins)) ∧
    a.flag φ r seeds = must .nobody (every (List.range ((4 * a.g.ρ.K + 1279) / 1280)) G) >>= fun V =>
      pure (⟨r.c.owner, lb, r.S, r.c.y, (a.g.ρ.D : Fq)⁻¹ • modq (a.share φ r.S).1, P, B V⟩, bitBytes a.g.ρ.K (B V)) := by
  subst hG hl hP
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · unfold Signer.flag
    dsimp only
    rw [need_pos own, need_pos len, need_pos (p := ∀ j ∈ members r.S, _) fun j hj => by simpa using List.find?_eq_none.1 ef j hj]
  · exact fun V k => decide_eq_true_iff
theorem bits_spec [rime_wider.Ext] (x : party.Signer) {g : Group} (hg : IsGroup φ x.g g) (nonces : Slice (alloc.vec.Vec SignedPoly)) {y : ℕ → Pair}
    (hy : Nonces g.ρ nonces.val y) (picks : Slice (Option all_live.steer.Pick)) {P : ℕ → Option Picked} (lp : picks.val.length = g.ρ.K)
    (hp : ∀ k < g.ρ.K, Option.Rel IsPick picks.val[k]! (P k)) (hP : ∀ k, ∀ p ∈ P k, (∃ o, p.c = sampleInBall o) ∧ Filter p.c)
    (rest : alloc.vec.Vec Long) {r : Pair} (hr : IsVec rest.val r) (hk : KeyCheck g.ρ r) (pads : Slice SignedPoly)
    (lg : 4 * g.ρ.K ≤ 256 * pads.val.length) (small : ∀ p < 4 * g.ρ.K, |co pads.val p| < 2 ^ 20) (coins : Slice U8)
    (lc : coins.val.length = g.ρ.coins * g.ρ.K) {B : ℕ → Bool} (hB : ∀ k < g.ρ.K, B k = true ↔ ∃ p ∈ P k, Accepts g.ρ (y k) p.c r
      (co pads.val (4 * k) + 2 ^ 14 * co pads.val (4 * k + 1) + 2 ^ 28 * co pads.val (4 * k + 2) + 2 ^ 42 * co pads.val (4 * k + 3))
      (part (bytes coins.val) (g.ρ.coins * k) g.ρ.coins)) : party.Signer.bits x nonces picks rest pads coins
      ⦃ v => v.val.length = g.ρ.K ∧ ∀ k < g.ρ.K, (v.val[k]!).val = (B k).toNat ⦄ := by
  have ⟨_, _, _, _, _, _, hK⟩ := (tame hg.row.listed).session
  have c512 := coins_le g.ρ
  have big := usize_big
  unfold party.Signer.bits party.Signer.bits_loop
  refine spec_bind (coin_len_spec hg.row) fun each ee => spec_bind (alloc.vec.from_elem_spec _ 0#u8 _ rfl) fun bits ⟨b1, _⟩ => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  have lK : (Slice.len picks).val = g.ρ.K := by simp [lp]
  refine index_loop _ (fun m (s : alloc.vec.Vec U8) => s.val.length = g.ρ.K ∧ ∀ k < g.ρ.K, (s.val[k]!).val =
    if k < m then (B k).toNat else 0) _ _ _ bits (by simp) ⟨by simp [b1, lp], fun k hk => by rw [b1, lK, replicate_get _ _ _ hk]; rfl⟩ ?_ ?_
  · rintro k it it' v hk' e ⟨I1, I2⟩
    rw [lK] at hk'
    unfold party.Signer.bits_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index picks k (by omega)) fun o ho => ?_
    have rel := hp k.val hk'
    have eB := hB k.val hk'
    rw [← ho] at rel
    generalize eP : P k.val = z at rel eB
    cases rel with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, I1, fun j hj => (I2 j hj).trans ?_⟩
      by_cases c : j = k.val
      · have : B k.val = false := by simpa using eB
        simp [c, this]
      · exact if_congr (by omega) rfl rfl
    | @some p p' rel =>
      obtain ⟨⟨out, eo⟩, fil⟩ := hP _ p' eP
      have m1 : g.ρ.coins * (k.val + 1) ≤ g.ρ.coins * g.ρ.K := Nat.mul_le_mul_left _ hk'
      have m2 : g.ρ.coins * g.ρ.K ≤ 512 * 210 := Nat.mul_le_mul c512 hK
      rw [mul_add, mul_one] at m1
      dsimp only
      refine spec_bind (Usize.mul_spec (by rw [ee]; omega)) fun j1 e1 => ?_
      step as ⟨j2, e2⟩
      refine spec_bind (Usize.mul_spec (by rw [ee, e2, mul_add]; omega)) fun j3 e3 => ?_
      rw [ee] at e1
      rw [ee, e2, mul_add, mul_one] at e3
      refine spec_bind (slice_range coins j1 j3 (by omega) (by omega)) fun s hs => spec_bind (slice_index nonces k (by rw [hy.1]; exact hk'))
        fun n en => spec_bind (pad_of_spec pads k (by omega) (by omega) fun d hd => small _ (by omega)) fun pad ep => ?_
      rw [show j3.val - j1.val = g.ρ.coins by omega, e1] at hs
      refine spec_bind (test_spec x hg n p.c rest pad s (en ▸ (hy.2 _ hk').1) (hy.2 _ hk').2 rel.c.1 (rel.c.2.trans eo) (rel.c.2 ▸ fil) hr hk
        (by rw [hs, List.length_take, List.length_drop]; omega)) fun b eb => spec_bind (vec_put' v k (by omega)) ?_
      rintro ⟨_, back⟩ ⟨-, hback⟩
      rw [rel.c.2, ep, hs, bytes_take, bytes_drop] at eb
      refine (spec_ok _).2 ⟨_, rfl, by simp [hback, I1], fun j hj => ?_⟩
      show ((back b).val[j]!).val = _
      rw [hback, get_set _ _ _ _ (by omega)]
      split_ifs with c c' c'
      · simp only [Option.mem_def, Option.some.injEq, exists_eq_left'] at eB
        rw [c, eb]
        split_ifs with d
        · rw [eB.2 d]; rfl
        · rw [Bool.eq_false_iff.2 (mt eB.1 d)]; rfl
      · omega
      · rw [I2 j hj, if_pos (by omega)]
      · rw [I2 j hj, if_neg (by omega)]
  · rintro it it' v e ⟨I1, I2⟩
    unfold party.Signer.bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, fun k hk => (I2 k hk).trans (if_pos (by rw [lK]; exact hk))⟩
/-- Flag, for a signer that serves the set of the state, has its share and its rest there, and has checked the rest. -/
theorem flag_spec [rime_wider.Ext] (hX : Computes φ) {x : party.Signer} {a : Signer} (h : IsKeyed φ x a) (u : party.Revealed) (r : Revealed)
    (b : Slice U8) (hu : IsRevealed u r) (hf : Fit φ a r.c.owner) (hs : x.serves u.set = ok true)
    (hr : a.g.ρ.Quorum r.S → a.i ∈ r.S → KeyCheck a.g.ρ (a.rest φ r.S) ∧
      x.share u.set ⦃ y => Both φ a.g.ρ a.piece a.noise a.i y (setOf u.set.val) ⦄) :
    x.flag u b ⦃ (Gives (Sends IsFlagged) · (a.flag φ r (bytes b.val))) ⦄ := by
  have hg := h.group
  have hρ := hg.row.listed
  have ⟨_, _, _, _, _, _, hK⟩ := (tame hρ).session
  have ⟨_, tn, n64, _⟩ := (tame hρ).sizes
  have eK := hg.row.session.2.2.2.1
  have big := usize_big
  unfold party.Signer.flag
  refine spec_bind (owns_spec h hu.c.owner) fun y hy => ?_
  by_cases own : a.Owns φ r.c.owner
  swap
  · rw [hy, if_neg own, Signer.flag, need_neg own]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  have eρ := hf own.1
  obtain ⟨es, ev, hq, hi⟩ := hu.set
  have hn := hu.c.nonces
  have ld := hu.digests.2
  have lsum := hu.sum.2
  rw [eρ] at hq hn ld lsum
  rw [own.2] at hi
  rw [hy, if_pos own]
  simp only [try_ok, bind_tc_ok, hs, if_true]
  have lv : u.signers.val.length = a.g.ρ.T := by rw [← nats_length, ev, members_length, hq.1]
  refine spec_bind (Usize.mul_spec (by rw [vec_len_val, lv]; show 48 * _ ≤ _; omega)) fun n en => ?_
  replace en : n.val = 48 * a.g.ρ.T := by rw [en, vec_len_val, lv]; rfl
  split
  · rename_i c
    rw [Signer.flag, need_pos own, bytes_length, need_neg fun e => by scalar_tac]; exact refuses rfl
  rename_i c
  have lb : b.val.length = 48 * a.g.ρ.T := by scalar_tac
  refine spec_bind (unopened_spec hX hg hq _ (by rw [deref_val]; exact ev) _ b (by rw [deref_val, ← bytes_length, hu.digests.1, ld]) lb)
    fun j ej => ?_
  rw [deref_val, hu.digests.1] at ej
  cases ef : (members r.S).find? (¬ a.g.Opens φ r.S r.digests (bytes b.val) ·) with
  | some l =>
    rw [ef] at ej
    replace ej : j.val = l := ej
    have l1 : 1 ≤ l := (Finset.mem_Icc.1 (hq.2 (mem_members.1 (List.mem_of_find?_eq_some ef)))).1
    rw [if_pos (by scalar_tac), Signer.flag, need_pos own, need_pos ((bytes_length _).trans lb), need_neg fun k =>
      (by simpa using List.find?_some ef : ¬ _) (k l (List.mem_of_find?_eq_some ef))]
    exact refuses rfl
  | none =>
  have ej : j.val = 0 := by rw [ef] at ej; exact ej
  rw [if_neg (by scalar_tac)]
  refine spec_bind (open_spec hX hg hq _ (by rw [deref_val]; exact ev) _ b 0#usize _
    (by rw [deref_val, ← bytes_length, hu.sum.1, lsum]; rfl) lb (by simp [eK])) fun w ⟨w1, w2, w3⟩ => ?_
  rw [eK] at w2 w3
  refine spec_bind (picks_of_spec hX hg u.mu w.deref (by rw [deref_val]; exact w2)) fun picks ⟨p1, p2⟩ => ?_
  obtain ⟨P, hP⟩ : ∃ P, P = fun k => a.g.steer φ r.mu (a.g.opened φ r.S r.sum (bytes b.val) k) := ⟨_, rfl⟩
  have p3 (k : ℕ) (hk : k < a.g.ρ.K) : Option.Rel IsPick picks.val[k]! (P k) := by
    have := p2 k hk
    rw [deref_val, w3 k hk, deref_val, hu.mu, hu.sum.1, show (0#usize : Usize).val + k = k from zero_add k] at this
    exact hP ▸ this
  have p4 (k : ℕ) (p : Picked) (hp : p ∈ P k) := steer_some (φ := φ) (p := p) (hP ▸ hp :)
  refine spec_bind (hashes_spec picks.deref (K := a.g.ρ.K) (by omega) (by rw [deref_val, p1]) (by rw [deref_val]; exact p3)) fun hs eh =>
    spec_bind (hX.label u.session _) fun lb' el => ?_
  rw [deref_val, eh, hu.session] at el
  obtain ⟨G, hG⟩ : ∃ G, G = fun d => sample ((2 ^ 31, 1), (1, 1)) (φ.flow "score-pad" [r.c.tk, bytes lb'.val, le 2 d]) := ⟨_, rfl⟩
  obtain ⟨B, hB, e⟩ := flag_opened own ((bytes_length _).trans lb) ef hP el hG
  rw [e]
  refine spec_bind (pads_spec hX x hg u.c.token lb' rfl (hu.c.token ▸ hG)) ?_
  rintro ⟨pads, good⟩ ⟨g1, g2, g3⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (ct.open_spec _ good) fun o eo => ?_
  subst eo
  split
  swap
  · rename_i c1
    rw [every_none (by simpa only [List.mem_range] using mt g2.2 c1)]; exact refuses rfl
  rename_i c1
  rw [every_some (by simpa only [List.mem_range] using g2.1 c1), must_some]
  generalize hV : (fun m => if m ∈ List.range ((4 * a.g.ρ.K + 1279) / 1280) then (G m).getD 0 else 0) = V
  have val (p : ℕ) (hp : p < 4 * a.g.ρ.K) : |co pads.val p| < 2 ^ 20 ∧ co pads.val p = drawn V p := by
    have d : p / 1280 < (4 * a.g.ρ.K + 1279) / 1280 := by omega
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (g2.1 c1 _ d)
    have k := g3 _ d (.ofNat _ (p % 1280))
    rw [show 1280 * (p / 1280) + (Fin.ofNat (5 * 256) (p % 1280)).val = p by rw [Fin.val_ofNat]; omega] at k
    rw [drawn, ← hV]
    dsimp only
    rw [if_pos (List.mem_range.2 d), ez]
    exact ⟨k.1, k.2 z ez⟩
  have c512 := coins_le a.g.ρ
  have m2 : a.g.ρ.coins * a.g.ρ.K ≤ 512 * 210 := Nat.mul_le_mul c512 hK
  refine spec_bind (coin_len_spec hg.row) fun each ee => spec_bind (Usize.mul_spec (by rw [ee, eK]; omega)) fun i4 e4 =>
    spec_bind (hX.coins u.c.token lb' i4 (by rw [e4, ee, eK]; omega)) fun coins ec =>
    spec_bind (hr hq hi).2 ?_
  rintro ⟨sh, rest⟩ ⟨s1, s2, s3, -⟩
  rw [Same, e4, ee, eK, hu.c.token] at ec
  rw [es] at s1 s2 s3
  simp only [uncurry_apply_pair]
  refine spec_bind (bits_spec x hg u.c.nonces.deref (by rw [deref_val]; exact hn) picks.deref (by rw [deref_val, p1])
    (by rw [deref_val]; exact p3) (fun k p hp => ⟨(p4 k p hp).1, (p4 k p hp).2.1⟩) rest s2 (hr hq hi).1 pads.deref
    (by rw [deref_val]; omega) (fun p hp => by rw [deref_val]; exact (val p hp).1) coins.deref
    (by rw [deref_val, ← bytes_length, ec, H_length]) (B := B V) fun k hk => ?_) fun bits ⟨b1, b2⟩ => ?_
  · rw [deref_val, deref_val, (val _ (by omega)).2, (val _ (by omega)).2, (val _ (by omega)).2, (val _ (by omega)).2, ec]
    exact hB V k
  refine spec_bind (put_bits_spec bits.deref (B V) (by rw [deref_val, b1]; exact b2)) fun out eo =>
    spec_bind (first_part_spec hg.row sh s1 s3) fun sq hsq => ?_
  rw [deref_val, b1] at eo
  refine (spec_ok _).2 ⟨⟨hu.c.owner, rfl, ⟨ev, eρ ▸ hq⟩, hu.c.nonces, hsq, ⟨eρ ▸ p1, fun k hk => ⟨p3 k (eρ ▸ hk), fun p hp j => ?_⟩⟩,
    eρ ▸ b1, fun k hk => ⟨b2 k (eρ ▸ hk), fun t => ?_⟩⟩, eo⟩
  · obtain ⟨o, e⟩ := (p4 k p hp).1
    rw [e]; exact Regularity.abs_sampleInBall_le o j
  · obtain ⟨p, hp, -⟩ := (hB V k).1 t
    exact Option.isSome_iff_exists.2 ⟨p, hp⟩
end Refine.RimeWider.Session
