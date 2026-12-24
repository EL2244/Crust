import Nunatak.Engine.Proof.Delivers.Top
import Nunatak.Witness.Runs
/-! # Witnesses for a further attempt on a nonce, and for the rate

Under each named rule at step 3, one nonce has an attempt that closes and an attempt that signs (`closes_and_signs`). The key is
zero, the hash is the one whose every byte is 0, and each entry of the matrix is `-γ₂`. The second attempt puts the nonce `y` at
zero. The first moves one coefficient of `y` by one, which puts the low bits of `A y` at `γ₂`. So a first batch of one nonce and
two attempts meets the premise of `BatchSigns` with a close, for some function in place of the PRF (`signs_after_close`). Its
first attempt also meets the premise of `SessionKeeps` on a nonce that a close frees. With the same key and hash and some matrix, the bound of `SignsOften` is at least `12/100` (`rate_positive`). -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol Nunatak.Witness
open Finset hiding image
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

/-- If a named rule goes on at step 3, (T1) and (T2) hold on the true value. -/
theorem passes_of_opens {E : EarlyRule} (hE : E.Named) {t : Vec 6 Fq} {c : Fin 256 → ℤ} {w1 : Vec 6 (ZMod 16)} {own v : Vec 6 Fq}
    (h : E.opens t c w1 own (topBits v)) {psi : Vec 5 Fq} (h3 : ∀ i, 1696 ≤ (psi i).val ∧ (psi i).val < q - 1696) :
    Passes t c (w1, own + v, psi) := by
  rcases hE with rfl | rfl
  · have := h (lowBits7 v)
    rw [joinBits_topBits] at this
    exact ⟨this.1, this.2.1, h3⟩
  obtain ⟨-, h1, h2⟩ := h
  have val (k : Fin (6 * 256)) : ((own + v) k).val =
      (own k + ((128 * (topBits v k).val : ℕ) : Fq)).val + (v k).val % 128 := by
    have e : (own + v) k = own k + ((128 * (topBits v k).val : ℕ) : Fq) + (((v k).val % 128 : ℕ) : Fq) := by
      rw [topBits_val, add_assoc, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]; rfl
    have hm : (((v k).val % 128 : ℕ) : Fq).val = (v k).val % 128 := ZMod.val_cast_of_lt (by simp only [q]; omega)
    have := h1 k
    rw [e, ZMod.val_add_of_lt (by rw [hm]; simp only [q] at *; split_ifs at this <;> omega), hm]
  have top (k : Fin (6 * 256)) (e : (topBits v k).val = 65472) : (v k).val % 128 = 0 := by
    have hv : (v k).val < 8380417 := ZMod.val_lt _
    rw [topBits_val] at e; omega
  refine ⟨fun k => ?_, le_trans (card_le_card fun k hk => ?_) h2, h3⟩
  · have := val k; have := h1 k; have := top k
    simp only [q] at *; split_ifs at * <;> omega
  · rw [mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h2 := hk.2
    have := val k; have := top k
    simp only [G] at *
    split_ifs <;> omega

/-- The matrix whose every entry is `-γ₂`. -/
def edge : Mat := fun _ _ _ => -261888
theorem closes_and_signs {E : EarlyRule} (hE : E.Named) (rho : Rho) (piece : Party → ModPair) (roles : Roles) (msg : Bytes)
    (hsum : ∑ p, piece p = (modq (0 : Pair).1, modq (0 : Pair).2)) : ∃ X P P', ∀ (M : EtaMac) (t : Protocol.AttemptRec M)
      (n : Protocol.NonceRec), n.X = X → n.roles = roles →
      (t.P = P' → Closes E (fun _ _ => 0) (rho, edge) 0 piece msg t n) ∧
      (t.P = P → Signs E (fun _ _ => 0) (rho, edge) 0 piece msg t n) := by
  obtain ⟨x, hg, hS⟩ := exists_hidden 0 0 0 fun _ => piece0
  have hy := nonce_zero hg hS
  have short : Gyre.Online.Short (0 : Pair) := ⟨by simp [size], by simp [size]⟩
  have bd (mu w) : Gyre.Online.Bounds (cOf (fun _ _ => 0) mu w) 0 (image edge 0) := Gyre.Online.bounds _ short _
  have t3 (mu w) : ∀ i, 1696 ≤ (psiOf (update (0 : Piece → NoncePiece) 0 x) (cOf (fun _ _ => 0) mu w) 0 i).val ∧
      (psiOf (update (0 : Piece → NoncePiece) 0 x) (cOf (fun _ _ => 0) mu w) 0 i).val < q - 1696 :=
    (passes_zero (A := edge) hg hS (bd mu w)).2.2
  generalize update (0 : Piece → NoncePiece) 0 x = X at hy t3
  rw [update_eq_self (0 : Piece) fun _ => piece0] at hy
  refine ⟨X, fun _ => piece0, update (fun _ => piece0) 0 (Pi.single 0 1, fun _ => 0, fun _ => 0), ?_⟩
  rintro M t n rfl rfl
  refine ⟨fun e => ⟨fun h => ?_, fun h => ?_⟩, fun e => ⟨?_, Protocol.Witness.whole_zero _ _⟩⟩
  · have hs3 (c) := congrArg Prod.snd (sum_responses edge n.X t.P c (keyPieceAt piece n.roles) 0 (by rw [sum_keyPieceAt, hsum]))
    have ok := passes_of_opens hE h (t3 (fixedMu (fun _ _ => 0) (.of (rho, edge) (image edge 0)) msg) (highBitsOf edge n.X t.P))
    simp only [Fin.sum_univ_three, Prod.snd_add] at hs3
    dsimp only at ok
    rw [add_right_comm, hs3] at ok
    have small := (facts (bd _ _) ok).small
    have y : nonceOf n.X t.P = -Pi.single 0 1 := by
      rw [← zero_add (-Pi.single 0 1 : Vec 5 Fq), ← hy, e]
      funext i
      simp only [nonceOf, modq, Fin.sum_univ_three, maskOf, piece0, update_self, update_of_ne (show (1 : Piece) ≠ 0 by decide),
        update_of_ne (show (2 : Piece) ≠ 0 by decide), Pi.add_apply, Pi.neg_apply]
      by_cases hi : i = 0
      · subst hi
        simp only [Pi.single_eq_same, show ((1 : Fin 342) : ℕ) = 1 from rfl, show ((0 : Fin 342) : ℕ) = 0 from rfl]
        push_cast; ring
      · simp only [Pi.single_eq_of_ne hi]; push_cast; ring
    rw [y, app_neg, app_one, show modq (0 : Pair).2 = 0 from funext fun _ => Int.cast_zero, scale_zero, sub_zero] at small
    have := (size_lt_iff (by norm_num)).1 small 0
    revert this
    simp only [lowBits_form, edge, Pi.neg_apply, neg_neg]
    decide +kernel
  · rcases hE with rfl | rfl
    · exact h
    · obtain ⟨k, hk⟩ := h
      have top (y : Fq) (h : 65472 < y.val / 128) : False := by
        have hv : y.val < 8380417 := ZMod.val_lt _
        omega
      rw [topBits_val] at hk
      exact top _ hk
  · rw [← e] at hy
    refine (RateProof.passesBoth_of_roomy hE _ (rho, edge) 0 piece n.roles 0 n.X t.P msg hsum _ rfl ⟨fun k => ?_, ?_⟩
      (t3 _ _)).imp' (fun σ => σ) (fun _ h => h) |>.elim fun σ h => ⟨0, σ, h⟩
    · have b := bd (fixedMu (fun _ _ => 0) (.of (rho, edge) (image edge 0)) msg) (w1Of (commit edge n.X t.P))
      obtain ⟨-, h1⟩ := commit_zero (A := edge) hy b.two k
      have := mask'Sum_range t.P k
      have := dither'Sum_range t.P k
      have := abs_le.1 (b.two k)
      simp only [G, q] at *
      constructor <;> omega
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
      have b := bd (fixedMu (fun _ _ => 0) (.of (rho, edge) (image edge 0)) msg) (w1Of (commit edge n.X t.P))
      obtain ⟨h0, h1⟩ := commit_zero (A := edge) hy b.two k
      have := mask'Sum_range t.P k
      have := dither'Sum_range t.P k
      have := abs_le.1 (b.two k)
      have := abs_le.1 (b.low k)
      rw [h0]
      simp only [G] at *
      omega

/-- **A further attempt signs after a close.** With three pair keys that differ, some function in place of the PRF gives a first
batch of one nonce and two attempts in which the first attempt closes at step 3. On every path the session on both attempts
outputs a signature that the stock verifier accepts. -/
theorem signs_after_close [E : EarlyRule] (hE : E.Named) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) {key : Party → PairKey}
    (hk : Injective key) (p : Party) (rho : Rho) (piece : Party → ModPair) (roles : Roles) (msg : Bytes) (m₁ : Msg1 M)
    (m₂ : Msg2 M) (m₃ : Msg3) (hsum : ∑ p, piece p = (modq (0 : Pair).1, modq (0 : Pair).2)) :
    let W : World := .plain (fun _ _ => 0) expandA
    ∃ Fpr : PairKey → Sid → Seed F M, Leaves (fun r => ∃ rq sd, r.1.1 = some (rq, sd, true) ∧
        (∃ t n, (joined edge piece Fpr key rq sd (RState.init F M) ⟨[], [], [], []⟩).find 0 = some (t, n) ∧
          Closes E (fun _ _ => 0) (rho, edge) 0 piece msg t n) ∧
        ∃ σ, r.1.2 = some σ ∧ accepts W.hash 55 (.of (rho, edge) (image edge 0)) msg σ = pure True)
      (play W ⟨p, false⟩ (rho, edge) 0 piece Fpr key
        (do pure (← schedule askDealer ⟨roles, 1, [], [0, 0]⟩ 0, ← Net.signing (session W msg m₁ m₂ m₃ [0, 1])))
        (RState.init F M) ⟨[], [], [], []⟩) := by
  intro W
  obtain ⟨X, P, P', h⟩ := closes_and_signs hE rho piece roles msg hsum
  let v (q : Party) : Seed F M := { Classical.arbitrary (Seed F M) with
    nonce := fun _ => X (pieceLackedBy roles q), attempt := fun a => (if a = 0 then P' else P) (pieceLackedBy roles q) }
  let f : PairKey → Sid → Seed F M := fun k _ => v (invFun key k)
  have e (K sd) : seedOf F M f key roles K sd = v (roles (lacking K)) := by simp [seedOf, f, leftInverse_invFun hk _]
  have ok : (⟨roles, 1, [], [0, 0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces, cap]
  have short : size (0 : Pair).1 ≤ 4 ∧ size (0 : Pair).2 ≤ 4 := ⟨by simp [size], by simp [size]⟩
  refine ⟨f, leaves_mono (leaves_and (batchSigns_holds _ expandA F M f key p (rho, edge) 0 piece ⟨roles, 1, [], [0, 0]⟩ msg m₁ m₂ m₃
    [0, 1] (RState.init F M) ⟨[], [], [], []⟩ short.1 short.2 hsum ⟨by simp, by simp⟩ ok (by simp))
    (P' := fun r => ∀ x ∈ r.1.1, x.2.2 = true) ?_) ?_⟩
  pick_goal 2
  · rintro r ⟨⟨⟨plan, n₁, n₂⟩, sd, b, e1, rfl, hb⟩, e2⟩
    obtain rfl : b = true := e2 _ e1
    obtain ⟨t₀, t₁, n, a0, a1, a2, u0, u1, fr, x, ro, p0, p1⟩ : ∃ t₀ t₁ n,
        (joined edge piece f key ⟨⟨roles, 1, [], [0, 0]⟩, n₁, n₂⟩ sd (RState.init F M) ⟨[], [], [], []⟩).find 0 = some (t₀, n) ∧
        (joined edge piece f key ⟨⟨roles, 1, [], [0, 0]⟩, n₁, n₂⟩ sd (RState.init F M) ⟨[], [], [], []⟩).find 1 = some (t₁, n) ∧
        t₀.nonce = t₁.nonce ∧ Untouched t₀ ∧ Untouched t₁ ∧ Free n ∧ n.X = X ∧ n.roles = roles ∧ t₀.P = P' ∧ t₁.P = P := by
      refine ⟨_, _, _, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_, rfl, ?_, ?_⟩ <;> funext K
      · simp [noncePiece, Plan.oldAt, e, v, pieceLackedBy]
      · simp [newAttempt, e, v, pieceLackedBy, toCap]
      · simp [newAttempt, e, v, pieceLackedBy, toCap]
    refine ⟨_, sd, e1, ⟨t₀, n, a0, (h M t₀ n x ro).1 p0⟩, (hb (unused_init sd)).2
      ⟨by simp, [0], 1, [], t₁, n, rfl, a1, u1, fr, (h M t₁ n x ro).2 p1, fun i hi t' ht => ?_⟩⟩
    obtain rfl := List.mem_singleton.1 hi
    obtain rfl : t' = t₀ := Option.some.inj (ht.symm.trans (find_iff.1 a0).1)
    exact ⟨u0, fun _ => (h M t' n x ro).1 p0⟩
  · refine leaves_aside _ fun o => ?_
    rw [serve_seq]
    refine on_seq o (Ctx.on_honest (G := ⟨⟨p, false⟩, (rho, edge), 0, piece, f, key⟩) (z := RState.init F M) o W known
      (fun _ _ => (not_at _ _ _).1) ok (by simp)) ?_
    rintro ⟨x, u⟩ ⟨rq, sd, b, rfl, -, hd⟩
    rw [serve_seq]
    exact on_seq o (on_true o _) fun _ _ y hy => Option.some.inj hy ▸ (hd (unused_init sd)).1

/-- Under some matrix, the zero key and the hash whose every byte is 0, a first batch signs with chance at least `12/100`. -/
theorem rate_positive : ∃ A : Mat, ∀ [E : EarlyRule] (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (key : Party → PairKey)
    (p : Party) (rho : Rho) (piece : Party → ModPair) (roles : Roles) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3),
    E.Named → Injective key → ∑ p, piece p = (modq (0 : Pair).1, modq (0 : Pair).2) →
    12 / 100 ≤ firstSigns (fun _ _ => 0) expandA F M key p (rho, A) 0 piece roles msg m₁ m₂ m₃ := by
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le univ_nonempty coarseSmall.2
  refine ⟨A, fun expandA F M key p rho piece roles msg m₁ m₂ m₃ hE hk hs => ?_⟩
  have h := (signsOften_holds (fun _ _ => 0) expandA F M key p (rho, A) 0 piece roles msg m₁ m₂ m₃ hk (by simp [size])
    (by simp [size]) hs).2 hE
  have z : image A (0 : Pair) = 0 := by funext k; simp [image, Mat.app, modq, ringMul]
  dsimp only at h
  rw [z, Protocol.Witness.goodShare_zero] at h
  have : (1 : ℝ) / 2 ^ 188 ≤ 1 / 200 := by norm_num
  linarith
end Nunatak.Engine.Delivery
