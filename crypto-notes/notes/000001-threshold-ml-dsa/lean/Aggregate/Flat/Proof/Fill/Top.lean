import Aggregate.Flat.Proof.Fill.Circ
import Aggregate.Flat.Statement.Complete
import Digest.Proof.Pack
open Aggregate.Circuit Aggregate.Circuit.Ball Aggregate.Circuit.Ring Aggregate.Reader

/-! # A signature fills a slot -/

noncomputable section
set_option maxHeartbeats 800000
namespace Aggregate.Full
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Decode Aggregate.Built Aggregate.Built.Table Aggregate.Flat

theorem loop_none (x : ℕ → Fin 256) (hb : ℕ → Bool) : ∀ (l : List (Fin 256)) (m : ℕ), m ≤ 49 → ∀ c f,
    sibLoop hb (steps (256 - m) m) c l = none → (l.foldl (Fips204.ballStep 49 x) (f, 256 - m)).2 < 256
  | l, 0, _, _, _, h => by cases l <;> cases h
  | [], m + 1, _, _, _, _ => by simp only [List.foldl_nil]; omega
  | j :: l, m + 1, hm, c, f, h => by
    have hi : (idx (256 - (m + 1))).val = 256 - (m + 1) := idx_val (by omega)
    rw [steps_succ, sibLoop_cons_stream] at h
    rw [List.foldl_cons, Fips204.ballStep]
    by_cases cj : j ≤ idx (256 - (m + 1))
    · rw [if_pos cj, show 256 - (m + 1) + 1 = 256 - m by omega] at h
      rw [if_pos ⟨by simp only; omega, by rw [Fin.le_def, hi] at cj; exact cj⟩]
      simp only [show 256 - (m + 1) + 1 = 256 - m by omega]
      exact loop_none x hb l m (by omega) _ _ h
    · rw [if_neg cj, ← steps_succ] at h
      rw [if_neg fun a => cj (by rw [Fin.le_def, hi]; exact a.2)]
      exact loop_none x hb l (m + 1) hm _ _ h
theorem cap_of {b : Fips204.Bound} {B : ℕ} (h8 : 8 ≤ B) (hb : b.ball ≤ B) {ct : List Circuit.Octet} {a : Fips204.R}
    (h : Fips204.sampleInBall Fips204.ml65 Fips204.real b ct = some a) :
    sibCap Shake.shake256 B ct = some fun i => a[i] := by
  have h' := Fips204.sampleInBall_keeps ct b { b with ball := B } ⟨hb, le_rfl, le_rfl, le_rfl⟩ a h
  cases e : sibCap Shake.shake256 B ct with
  | some c =>
    have := Std.sampleInBall_eq (b := { b with ball := B }) (a := .ofFn c) rfl (e.trans (by simp))
    obtain rfl : a = .ofFn c := Option.some.inj (h'.symm.trans this)
    simp
  | none =>
    rw [sibCap, Hash.shake_eq, sampleInBall, Fips204.h_length, if_pos h8, Fips204.h_drop] at e
    have := loop_none (Fips204.real.H ct) _ _ 49 le_rfl _ (fun _ => 0) e
    have e2 := ((Fips204.sampleInBall_eq_some (by decide) ct a).1 h').1
    rw [Fips204.ballAfter] at e2
    exact absurd e2 this.ne

theorem bit_test (N k : ℕ) : bit (N.testBit k) = (N / 2 ^ k % 2 : ℕ) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ k) with h | h <;> simp [h, bit]
theorem bits_eq {L : ℕ → W} {π u N o : ℕ} : ∀ {n}, (∀ e < n, plane L (π + e) u = bit (N.testBit (o + e))) →
    bits L π n u = (N / 2 ^ o % 2 ^ n : ℕ)
  | 0, _ => by simp [bits, Nat.mod_one]
  | n + 1, h => by
    have ih := bits_eq fun e (he : e < n) => h e (by omega)
    rw [bits, sum_range_succ, ← bits, ih, h n (by omega), bit_test, Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← pow_add]
    push_cast; rfl

/-- The planes for codes `S` of the response, values `Y` of `32 w - 1` and hints `H`. -/
def high (Y : ℕ) : ℕ := if Y = 8380416 then 261887 else Y / 32
def low17 (Y : ℕ) : ℕ := if high Y < 2 ^ 17 then high Y else high Y - 130816
def planes (S Y : ℕ → ℕ → ℕ) (H : ℕ → ℕ → Bool) (π u : ℕ) : Bool :=
  if π < 100 then (S (π / 20) u).testBit (π % 20) else if 244 ≤ π then decide (2 ^ 17 ≤ high (Y (π - 244) u)) else
  let y := Y ((π - 100) / 24) u
  let i := (π - 100) % 24
  if i < 16 then (low17 y).testBit i else if i < 20 then y.testBit (i - 15) else if i = 20 then y.testBit 0
  else if i = 21 then decide (y = 8380416) else if i = 22 then H ((π - 100) / 24) u else (low17 y).testBit 16

theorem high_le {y : ℕ} (h : y < 8380417) : high y ≤ 261887 ∧
    ((y % 32 : ℕ) : ℤ) + 32 * (high y + bit (decide (y = 8380416))) = y := by
  unfold high bit
  split_ifs with a b b <;> simp only [decide_eq_true_eq] at b <;> omega
theorem low_split {y : ℕ} (h : high y ≤ 261887) : ((low17 y / 2 ^ 0 % 2 ^ 16 : ℕ) : ℤ) + 2 ^ 16 * (low17 y / 2 ^ 16 % 2 : ℕ) +
    130816 * bit (decide (2 ^ 17 ≤ high y)) = high y := by
  unfold low17 bit
  split_ifs with a b b <;> simp only [decide_eq_true_eq] at b <;> omega
theorem block {S Y : ℕ → ℕ → ℕ} {H : ℕ → ℕ → Bool} {z : ℕ → W}
    (pl : ∀ π < 250, ∀ u < 256, plane (blk z) π u = bit (planes S Y H π u)) (lt : ∀ k u, Y k u < 8380417) :
    (∀ m < 5, ∀ u < 256, ∀ e < 20, plane (blk z) (20 * m + e) u = bit ((S m u).testBit e)) ∧
    ∀ k < 6, ∀ u < 256, (kP z k u : ℤ) = (Y k u % 32 : ℕ) ∧ xB z k u = decide (Y k u = 8380416) ∧
      bits (blk z) (100 + 24 * k) 16 u + 2 ^ 16 * plane (blk z) (123 + 24 * k) u + 130816 * plane (blk z) (244 + k) u =
        high (Y k u) ∧ plane (blk z) (122 + 24 * k) u = bit (H k u) := by
  refine ⟨fun m hm u hu e he => by
    rw [pl _ (by omega) _ hu, planes, if_pos (by omega), show (20 * m + e) / 20 = m by omega,
      show (20 * m + e) % 20 = e by omega], fun k hk u hu => ?_⟩
  have yp : ∀ i < 24, plane (blk z) (100 + 24 * k + i) u = bit (if i < 16 then (low17 (Y k u)).testBit i
      else if i < 20 then (Y k u).testBit (i - 15) else if i = 20 then (Y k u).testBit 0 else if i = 21 then
      decide (Y k u = 8380416) else if i = 22 then H k u else (low17 (Y k u)).testBit 16) := fun i hi => by
    rw [pl _ (by omega) _ hu, planes, if_neg (by omega), if_neg (by omega), show (100 + 24 * k + i - 100) / 24 = k by omega,
      show (100 + 24 * k + i - 100) % 24 = i by omega]
  refine ⟨?_, bit_inj ?_, ?_, ?_⟩
  · rw [kP_eq z hu, show 120 + 24 * k = 100 + 24 * k + 20 by omega, yp 20 (by omega),
      bits_eq (N := Y k u) (o := 1) fun e he => by
        rw [show 116 + 24 * k + e = 100 + 24 * k + (16 + e) by omega, yp _ (by omega), if_neg (by omega),
          if_pos (by omega), show 16 + e - 15 = 1 + e by omega]]
    simp only [Nat.reduceLT, if_false, if_true, bit_test]
    omega
  · rw [← plane_x z hu, show 121 + 24 * k = 100 + 24 * k + 21 by omega, yp 21 (by omega)]; rfl
  · rw [bits_eq (N := low17 (Y k u)) (o := 0) fun e he => by rw [yp e (by omega), if_pos he, zero_add],
      show 123 + 24 * k = 100 + 24 * k + 23 by omega, yp 23 (by omega), pl (244 + k) (by omega) _ hu, planes,
      if_neg (show ¬ 244 + k < 100 by omega), if_pos (show 244 ≤ 244 + k by omega), Nat.add_sub_cancel_left]
    simp only [Nat.reduceLT, Nat.reduceEqDiff, if_false, bit_test]
    exact low_split (high_le (lt k u)).1
  · rw [show 122 + 24 * k = 100 + 24 * k + 22 by omega, yp 22 (by omega)]; rfl

theorem laid {ok : (ℕ → W) → Prop} (fill : ∀ z₀ : ℕ → W, ∃ z : ℕ → W,
      (∀ j, 7168 ≤ j → ∀ s < 64, isC j s = false → (z j).getLsbD s = (z₀ j).getLsbD s) ∧ ok z)
    (pl : ℕ → ℕ → Bool) (μ : ℕ → W) : ∃ z : ℕ → W, (∀ π < 250, ∀ u < 256, plane (blk z) π u = bit (pl π u)) ∧
    (∀ i < 8, z (8176 + i) = μ i) ∧ (∀ i, 8184 ≤ i → z i = 0) ∧ ok z := by
  obtain ⟨z, h, hd⟩ := fill fun j => if j < 8176 then
    ofBits fun s => pl (4 * ((j - 7168) / 16) + s % 4) (16 * ((j - 7168) % 16) + s / 4) else if j < 8184 then μ (j - 8176) else 0
  have far : ∀ j s, 8176 ≤ j → isC j s = false := fun j s hj => by
    simp only [isC, Bool.and_eq_false_iff]
    exact .inl (.inr (Bool.eq_false_iff.2 fun a => by rw [Nat.blt_eq] at a; omega))
  refine ⟨z, fun π hπ u hu => ?_, fun i hi => BitVec.eq_of_getLsbD_eq fun s hs => ?_,
    fun i hi => BitVec.eq_of_getLsbD_eq fun s hs => ?_, hd⟩
  · rw [plane_eq z rfl rfl, h _ (by omega) _ (by omega) (Bool.eq_false_iff.2 fun a => by
      simp only [isC, Bool.and_eq_true, Nat.blt_eq] at a; omega), if_pos (by omega), ofBits_bit, decide_eq_true (by omega),
      Bool.true_and]
    congr 2 <;> omega
  · rw [h _ (by omega) s hs (far _ _ (by omega)), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [h _ (by omega) s hs (far _ _ (by omega)), if_neg (by omega), if_neg (by omega)]

theorem ring_of {A : Fin 6 → Fin 5 → Ring.V} {t1 : Fin 6 → Circuit.Poly} {zz : Fin 5 → Circuit.Poly} {c : Circuit.Poly} {L : ℕ → W}
    (hz : ∀ (m : Fin 5) (u : Fin 256), Z L m u - 524091 = zz m u) (hc : ∀ u : Fin 256, plane L 250 u - plane L 251 u = c u)
    (hy : ∀ (k : Fin 6) (u : Fin 256), yv L k u + 1 ≡ 32 * line9 A zz c t1 k u [ZMOD 8380417]) (k : Fin 6) (i : Fin 256) :
    32 * (∑ m : Fin 5, A k m i * transform (fun u => Z L m u - 524091) i -
      ntt (red fun n => t1 k n * 2 ^ d) i * transform (fun u => plane L 250 u - plane L 251 u) i) =
      transform (fun u => yv L k u + 1) i := by
  set S : Ring.V := fun s => (∑ m, A k m s * ntt (red (zz m)) s) - ntt (red c) s * ntt (red fun n => t1 k n * 2 ^ d) s with hS
  have e : (red fun u : Fin 256 => yv L k u + 1) = fun u => 32 * intt S u := funext fun u => by
    have := (ZMod.intCast_eq_intCast_iff _ _ 8380417).2 (hy k u)
    rw [line9, rep, ← hS, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at this
    exact this
  have : ntt (fun u => 32 * intt S u) i = 32 * ntt (intt S) i := by simp only [ntt_eq_eval, evalNtt, mul_sum, mul_assoc]
  rw [transform_eq fun u => yv L k u + 1, e, this, ntt_intt, hS]
  simp only [transform_eq, hz, hc, mul_comm]

/-- Each choice of planes has a slot that hashes `μ` and meets `ok` once its glue, hints and SampleInBall are right. -/
def Lays (B : ℕ) (μ : List Circuit.Octet) (ok : (ℕ → W) → Prop) : Prop := ∀ pl : ℕ → ℕ → Bool, ∃ z : ℕ → W,
  (∀ π < 250, ∀ u < 256, plane (blk z) π u = bit (pl π u)) ∧ (∀ g < 96, (row1W g).Ok z) ∧
  Shake.shake256 (Circuit.bytesToBits (μ ++ w1B z)) 48 = ctB z ∧ ((∀ x ∈ glueAnds, x.Ok z) → hintCount z ≤ 55 →
    ∀ c, sibCap Shake.shake256 B (ctB z) = some c →
      ok z ∧ ∀ n : Fin 256, posBit z n = decide (c n = 1) ∧ negBit z n = decide (c n = -1))

theorem fill_of {B : ℕ} {pk M sig : List Circuit.Octet} {b : Fips204.Bound} {ok : (ℕ → W) → Prop} (h8 : 8 ≤ B) (hb : b.ball ≤ B)
    (lays : Lays B (Fips204.real.h (Fips204.real.h pk 64 ++ M) 64) ok)
    (hv : Fips204.verifyInternal Fips204.ml65 Fips204.real b pk M sig = some true) : ∃ z zz c, ok z ∧
    (∀ (m : Fin 5) (u : Fin 256), Z (blk z) m u - 524091 = zz m u) ∧
    (∀ u : Fin 256, plane (blk z) 250 u - plane (blk z) 251 u = c u) ∧
    (∀ (k : Fin 6) (u : Fin 256), yv (blk z) k u + 1 ≡
      32 * line9 (expand (Fips204.pkDecode Fips204.ml65 pk).1) zz c (pkDecode pk).2 k u [ZMOD 8380417]) ∧
    signatureOf Fips204.real pk M (.of fun c g => .of fun u => digit (blk z) (g + 6 * c) u) = sig := by
  obtain ⟨X, hX, -, hun⟩ := Digest.packing _ _ _ _ _ hv
  simp only [Fips204.verifyInternal, Fips204.verifyMu, bind, pure] at hv
  split_ifs at hv with hl
  · cases hv
  rcases hd : Fips204.sigDecode Fips204.ml65 sig with ⟨ct, Zv, _ | H⟩ <;> simp only [hd] at hv
  · cases hv
  simp only [Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at hv
  obtain ⟨A, hA, a, ha, hn, hct⟩ := hv
  have hz := Digest.coefficient_lt_of_norm hn
  have hw : (H.toList.map (·.count true)).sum ≤ 55 :=
    (Fips204.sigEncode_sigDecode (p := Fips204.ml65) (.inr (.inl rfl)) (by tauto) hd).2
  obtain rfl : X = Digest.digitsOf Zv H a := by
    simp only [Digest.pack, hd, bind, pure] at hX
    rw [if_neg (by tauto)] at hX
    simpa [ha] using hX.symm
  have ex : ∃ b, (Fips204.expandA Fips204.ml65 Fips204.real b (Fips204.pkDecode Fips204.ml65 pk).1).isSome := ⟨b, by rw [hA]; rfl⟩
  have hA' : Fips204.expandA Fips204.ml65 Fips204.real ex.choose (Fips204.pkDecode Fips204.ml65 pk).1 = some A :=
    (Option.some_get ex.choose_spec).symm.trans (congrArg some
      ((Fips204.expandA_keeps _).unique (Option.some_get ex.choose_spec).symm hA))
  set w := line9 (fun k m i => A[k][m][i]) (fun m i => Zv[m][i]) (fun i => a[i]) (pkDecode pk).2 with hw9
  obtain ⟨Y, lt, hY⟩ : ∃ Y : ℕ → ℕ → ℕ, (∀ k u, Y k u < 8380417) ∧
      ∀ (k : Fin 6) (u : Fin 256), (Y k u : ℤ) + 1 ≡ 32 * w k u [ZMOD 8380417] :=
    ⟨fun k u => ((32 * w (.ofNat _ k) (.ofNat _ u) - 1) % 8380417).toNat, fun k u => by
      beta_reduce; generalize w _ _ = x; omega, fun k u => by
      simp only [Fin.ofNat_val_eq_self, Int.ModEq]; generalize w _ _ = x; omega⟩
  obtain ⟨z, pl, one, hash, close⟩ := lays (planes (fun m u => Digest.shifted Zv (.ofNat _ m) (.ofNat _ u)) Y
    fun k u => H[Fin.ofNat 6 k][Fin.ofNat 256 u])
  obtain ⟨zp', parts⟩ := block pl lt
  clear pl
  have zp : ∀ (m : Fin 5) (u : Fin 256), ∀ e < 20, plane (blk z) (20 * m + e) u = bit ((Digest.shifted Zv m u).testBit e) :=
    fun m u e he => by simpa only [Fin.ofNat_val_eq_self] using zp' m m.2 u u.2 e he
  have hh : hB z = fun k n => H[k][n] := funext₂ fun k n => bit_inj (by
    rw [← plane_h, (parts k k.2 n n.2).2.2.2]; simp only [Fin.ofNat_val_eq_self])
  have yv' : ∀ (k : Fin 6) (u : Fin 256),
      (kP z k u : ℤ) + 32 * (high (Y k u) + bit (xB z k u)) + 1 ≡ 32 * w k u [ZMOD 8380417] := fun k u => by
    rw [(parts k k.2 u u.2).1, (parts k k.2 u u.2).2.1, (high_le (lt k u)).2]; exact hY k u
  have hg := glue_of one fun g hg e hx => by
    obtain ⟨p1, p2, -⟩ := parts (g / 16) (by omega) (16 * (g % 16) + e) (by omega)
    have e1 : 16 * (g / 16) + (16 * (g % 16) + e.val) / 16 = g := by omega
    have e2 : (⟨(16 * (g % 16) + e.val) % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) = e := Fin.ext (by simp only; omega)
    simp only [kP, xB, jN, mN, e1, e2] at p1 p2
    rw [hx, eq_comm, decide_eq_true_eq] at p2
    rw [p2] at p1
    exact_mod_cast p1
  have ect : ctB z = ct := by
    rw [← hash, w1B_eq z (glueAnds_ok z hg) w fun k n => ⟨high (Y k n), by omega,
      by have := (high_le (lt k n)).1; unfold γ2; omega, (yv' k n).symm⟩, hct, Hash.shake_eq, Std.w1Encode_eq, hh]
    congr 3
    funext k n
    have := Std.line9_eq A Zv a (Fips204.pkDecode Fips204.ml65 pk).2 k n
    rw [show (fun (k : Fin 6) (i : Fin 256) => (Fips204.pkDecode Fips204.ml65 pk).2[k][i]) = (pkDecode pk).2 from
      funext₂ (Std.pkDecode_snd _), ← hw9] at this
    rw [← this, ← Std.useHint_eq]
    simp only [Fin.getElem_fin, Vector.getElem_zipWith]
  obtain ⟨chk, sg⟩ := close hg (by rw [hintCount_eq, hh, ← Std.weight_eq]; exact hw) _ (ect ▸ cap_of h8 hb ha)
  have low (m : Fin 5) (u : Fin 256) (o n : ℕ) (h : o + n ≤ 20) :
      bits (blk z) (20 * m + o) n u = (Digest.shifted Zv m u / 2 ^ o % 2 ^ n : ℕ) :=
    bits_eq fun e he => by rw [add_assoc, zp m u _ (by omega)]
  refine ⟨z, fun m i => Zv[m][i], fun i => a[i], chk, fun m u => ?_, fun u => ?_, fun k u => ?_, ?_⟩
  · obtain ⟨s1, s2⟩ := Digest.shifted_spec hz m u
    beta_reduce
    rw [Z, show 20 * m.val = 20 * m + 0 from rfl, low m u 0 19 (by omega), add_zero, zp m u 19 (by omega), bit_test]
    unfold Digest.uncode at s2
    omega
  · have := Digest.ball_small ha u
    beta_reduce
    rw [plane_pos, plane_neg, (sg u).1, (sg u).2]
    simp only [bit, decide_eq_true_eq]
    split_ifs <;> omega
  · rw [show expand (Fips204.pkDecode Fips204.ml65 pk).1 = fun k m i => A[k][m][i] by
      funext k m i; simp only [expand, dif_pos ex, hA', Option.get_some], yv, ← kP_eq z u.2, (parts k k.2 u u.2).2.2.1,
      plane_x z u.2]
    exact yv' k u
  · have e : digits (digit (blk z)) = Digest.digitsOf Zv H a := by
      have lo' (m : Fin 5) (u : Fin 256) : digit (blk z) m u = Digest.digit (Digest.digitsOf Zv H a) m u := by
        have := (Digest.shifted_spec hz m u).1
        rw [Digest.digit_low, digit, if_pos m.2, loD, show 20 * m.val = 20 * m + 0 from rfl, low m u 0 10 (by omega), add_zero,
          zp m u 19 (by omega), bit_test]
        omega
      have hi' (m : Fin 5) (u : Fin 256) : digit (blk z) (5 + m) u = Digest.digit (Digest.digitsOf Zv H a) (5 + m) u := by
        have := (Digest.shifted_spec hz m u).1
        have := m.2
        rw [Digest.digit_high, digit, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hiD, low m u 10 9 (by omega),
          zp m u 19 (by omega), bit_test]
        omega
      have la (u : Fin 256) : digit (blk z) 10 u = Digest.digit (Digest.digitsOf Zv H a) 10 u := by
        have p (k : Fin 6) : plane (blk z) (122 + 24 * k) u = (H[k][u]).toNat := by rw [plane_h, hh, toNat_bit]
        rw [Digest.digit_last, digit, if_neg (by omega), if_neg (by omega), if_pos rfl, hc, plane_pos, plane_neg, (sg u).1,
          (sg u).2, Digest.hintBits, sum_range, sum_range]
        push_cast
        simp only [p, bit, decide_eq_true_eq, Fin.is_lt, dif_pos, mul_ite, mul_one, mul_zero, Fin.getElem_fin]
        simp only [mul_comm]
      ext c g u
      fin_cases c <;> fin_cases g
      exacts [lo' 0 u, lo' 1 u, lo' 2 u, lo' 3 u, lo' 4 u, hi' 0 u, hi' 1 u, hi' 2 u, hi' 3 u, hi' 4 u, la u, rfl]
    rw [← hun, signatureOf, reach, dif_pos ex, ← e]
    simp only [Digest.unpack, hA, hA']
    rfl

theorem ring_pub {y s key mu j} (hj : j < s) {z : ℕ → W} {zz : Fin 5 → Circuit.Poly} {c : Circuit.Poly}
    (hz : ∀ (m : Fin 5) (u : Fin 256), Z (blk z) m u - 524091 = zz m u)
    (hc : ∀ u : Fin 256, plane (blk z) 250 u - plane (blk z) 251 u = c u)
    (hy : ∀ (k : Fin 6) (u : Fin 256), yv (blk z) k u + 1 ≡
      32 * line9 (expand (Fips204.pkDecode Fips204.ml65 (key j)).1) zz c (pkDecode (key j)).2 k u [ZMOD 8380417]) :
    (Flat.pub y s key mu).Ring j z := fun k i => by
  simp only [Flat.pub, if_pos hj]
  rw [← ring_of hz hc hy k i, transform_eq fun u => if h : u < 256 then _ else 0]
  congr 5
  funext n
  simp only [dif_pos n.2]
  rw [mul_comm, ← Std.pkDecode_snd]
  rfl

theorem fills : Fills := by
  intro y s key mu j M sig b hj hb hv hmu
  obtain ⟨z, zz, c, ⟨chk, hM, h0⟩, hz, hc, hy, e⟩ := fill_of (ok := fun z => circuit.check z ∧ (∀ i : Fin 8, (z (8176 + i)).toNat =
      (wordsOf (Fips204.real.h (Fips204.real.h (key j) 64 ++ M) 64)).getD i 0) ∧ ∀ i, 8184 ≤ i → z i = 0)
    (by norm_num) hb (fun pl => by
      obtain ⟨z, pl, hm, h0, hu, hD⟩ := laid filled pl fun i =>
        .ofFin ((wordsOf (Fips204.real.h (Fips204.real.h (key j) 64 ++ M) 64)).getD i 0)
      have hM : ∀ i : Fin 8, (z (8176 + i)).toNat =
        (wordsOf (Fips204.real.h (Fips204.real.h (key j) 64 ++ M) 64)).getD i 0 := fun i => by rw [hm i i.2]; rfl
      refine ⟨z, pl, Defined.carries hD, by rw [← commitment hu, held (Fips204.h_length _ _) hM], fun hg hw c cap => ?_⟩
      have chk := Defined.meets hD hu hg hw (by rw [cap]; rfl)
      obtain ⟨c', hc1, hc2⟩ := challenge chk
      obtain rfl : c' = c := Option.some.inj (hc1.symm.trans cap)
      exact ⟨⟨chk, hM, h0⟩, decodeOk z _ (b3_split z (ands_split [] z (rows_of.1 chk.2)).2.2.2.2).1 hc2⟩) hv
  exact ⟨z, chk, fun i => by rw [hM i, Flat.pub]; simp only [if_pos hj, hmu i], ring_pub hj hz hc hy, h0, e⟩

end Aggregate.Full
