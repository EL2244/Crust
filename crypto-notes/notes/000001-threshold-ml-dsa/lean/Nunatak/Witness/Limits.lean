import Nunatak.Witness.Runs
/-! # The exceptions and premises of the claims on honest runs are needed

An honest run ends in order under one hash, and can fail to under another. The good share is zero at some short key.
Under one hash some seeds sign and the others never do, so a positive mean rate over seeds cannot stand for `r` in `Repeats`.
That witness is for each seed, and says nothing of the mean good share `m` of `GameRepeats`. -/
noncomputable section
namespace Nunatak.Protocol.Witness
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_bind law_pure law_sample pr_eq_law)
open scoped ENNReal
variable {M : EtaMac}

/-- The chance that an honest run from `st` does not end in order. -/
def disorder (R : EarlyRule) (H : Bytes → Out) (expandA : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let (out, st') ← (honestRun W st.batches.length st.nonces.length st.attempts.length v msg).serve
      (@parties M R W ⟨p, false⟩ a s piece) st
    pure (¬ Orderly st out st')

theorem disorder_eq (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes) (hR : R.Named) (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) : disorder R H E p a s piece st v msg =
      (mean (unif _) fun x => mean (unif _) fun y => ind (StallsAt R H p a s piece v msg x y)).toReal := by
  refine (endsOrderly R H E M p a s piece st v msg hR h1 h2 hsum).trans ?_
  rw [pr_eq_law, ← mean_ind_true]
  simp only [law_bind, law_sample, law_pure, mean_bind, mean_pure]
  rfl

/-- Under each named rule and the hash whose every byte is 0, an honest run ends in order with chance one. Control: under the
hash whose every byte is 255, it fails to end in order with a positive chance. -/
theorem order (R : EarlyRule) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes) (hR : R.Named) (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    disorder R (fun _ _ => 0) expandA p a s piece st v msg = 0 ∧
      0 < disorder R (fun _ _ => 255) expandA p a s piece st v msg := by
  rw [disorder_eq R _ expandA p a s piece st v msg hR h1 h2 hsum, disorder_eq R _ expandA p a s piece st v msg hR h1 h2 hsum]
  constructor
  · have z (x : NoncePiece) (y : AttemptPiece) : ind (StallsAt R (fun _ _ => 0) p a s piece v msg x y) = 0 :=
      ind_neg fun h => h.2 (whole_zero _ _)
    simp only [z, mean_const, ENNReal.toReal_zero]
  · obtain ⟨x, y, σ, -, ha, hb⟩ := canComplete (fun _ _ => 255) a s piece v.roles (hidden p v) v.X v.P msg h1 h2 hsum
    have hm : StallsAt R (fun _ _ => 255) p a s piece v msg x y :=
      ⟨⟨σ, by rcases hR with rfl | rfl <;> assumption⟩, never_whole _ _⟩
    refine ENNReal.toReal_pos (fun h0 => ?_) (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _)
    rw [← mean_unif_prod (fun z : NoncePiece × AttemptPiece => ind (StallsAt R (fun _ _ => 255) p a s piece v msg z.1 z.2)),
      mean_ind_eq_zero] at h0
    exact h0 (x, y) (PMF.mem_support_uniformOfFintype _) hm

/-! ## A short key with the good share zero -/

/-- The challenge under the hash whose every byte is 0. -/
def zeroBall : Fin 256 → ℤ := fun k => if k.val = 0 ∨ 208 ≤ k.val then 1 else 0
theorem ball_zero : ∀ k : Fin 256, sampleInBall (fun _ => 0) k = zeroBall k := by decide +kernel
theorem zeroBall_coeff : ∀ k : Fin 256, k.val < 128 →
    (∑ e : Fin 256, (if e ≤ k then zeroBall (k - e) else -zeroBall (k - e)) * (4096 : ℤ)) = -192512 := by decide +kernel

theorem not_calm : ¬ CalmChallenge (fun _ => 4096) zeroBall := by
  have l : low (fun _ => 4096 : Vec 6 Fq) = fun _ => 4096 := by
    funext k
    rewrite [low_form]; show modpm ((4096 : Fq).val : ℤ) 8192 = 4096
    decide +kernel
  unfold CalmChallenge
  rw [l, not_le]
  have sub : ∑ k ∈ (univ : Finset (Fin (6 * 256))).filter (fun k => k.val < 128), |scale zeroBall (fun _ => (4096 : ℤ)) k| ≤
      ∑ k : Fin (6 * 256), |scale zeroBall (fun _ => (4096 : ℤ)) k| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  refine lt_of_lt_of_le ?_ sub
  have e : ∀ k ∈ (univ : Finset (Fin (6 * 256))).filter (fun k => k.val < 128),
      |scale zeroBall (fun _ => (4096 : ℤ)) k| = 192512 := by
    intro k hk
    have hk' : k.val < 128 := (mem_filter.1 hk).2
    have := zeroBall_coeff k.modNat (by rw [Fin.coe_modNat]; omega)
    unfold scale ringMul
    simp only [Int.cast_id]
    rw [this]; norm_num
  rw [sum_congr rfl e, sum_const]
  have : #((univ : Finset (Fin (6 * 256))).filter (fun k => k.val < 128)) = 128 := by decide +kernel
  rw [this]; norm_num

/-- Control: under the hash whose every byte is 0 every challenge is whole, and at some matrix and short key the good share is
zero. -/
theorem share_zero : ∃ (A : Mat) (s : Pair), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
    ∀ mu, (∀ w1, Whole (cOf (fun _ _ => 0) mu w1)) ∧ goodShare (fun _ _ => 0) (image A s) mu = 0 := by
  refine ⟨fun _ j _ => if j = 0 then 4096 else 0,
    (fun i => if i = finProdFinEquiv ((0 : Fin 5), (0 : Fin 256)) then 1 else 0, 0), ?_, by simp [size],
    fun mu => ⟨whole_zero mu, ?_⟩⟩
  · unfold size
    refine Finset.sup_le fun i _ => ?_
    dsimp only
    split_ifs <;> simp
  have e : image (fun _ j _ => if j = 0 then 4096 else 0)
      (fun i => if i = finProdFinEquiv ((0 : Fin 5), (0 : Fin 256)) then 1 else 0, 0) = fun _ => 4096 := by
    funext k
    simp only [image, Mat.app, ringMul, modq, Pi.add_apply, Pi.zero_apply, Int.cast_zero, add_zero,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Int.cast_ite, Int.cast_one]
    rw [Finset.sum_eq_single (0 : Fin 5) (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single (0 : Fin 256) (fun e _ he => by simp [he]) (by simp)]
    simp
  have c (w1 : Vec 6 (ZMod 16)) : cOf (fun _ _ => 0) mu w1 = zeroBall := funext ball_zero
  rw [e, goodShare_eq]
  simp only [c, ind_neg (fun h : Whole zeroBall ∧ CalmChallenge (fun _ => 4096) zeroBall => not_calm h.2), mean_const,
    ENNReal.toReal_zero]

/-! ## One hash under which some seeds sign and the others never do -/

/-- The hash whose bytes are all 0 if the input starts with the byte 0, and else all 255. -/
def firstByte (x : Bytes) : Out := fun _ => if x.head? = some 0 then 0 else 255

theorem head_take (m : ℕ) (b : Fin 256) (l : Bytes) : (take (m + 1) (fun _ => b) ++ l).head? = some b := by
  unfold take
  rw [List.ofFn_succ, List.take_succ_cons, List.cons_append, List.head?_cons]
theorem firstByte_of (x : Bytes) (b : Fin 256) (h : x.head? = some b) : firstByte x = fun _ => if b = 0 then 0 else 255 := by
  funext k; simp [firstByte, h]
theorem challenge_firstByte (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) :
    cOf firstByte (fixedMu firstByte (.of a t) msg) w1 = sampleInBall (fun _ => if a.1 0 = 0 then 0 else 255) := by
  have e0 : (PK.of a t).encode.head? = some (a.1 0) := by
    (rewrite [PK.encode_fun]; beta_reduce; unfold PK.of); rw [List.ofFn_succ]; simp
  have key (b : Fin 256) (l : Bytes) (m : ℕ) (hb : b = 0 ∨ b = 255) :
      firstByte (take (m + 1) (fun _ => b) ++ l) = fun _ => b := by
    rw [firstByte_of _ b (head_take m b l)]
    rcases hb with rfl | rfl <;> rfl
  have hb : (if a.1 0 = 0 then (0 : Fin 256) else 255) = 0 ∨ (if a.1 0 = 0 then (0 : Fin 256) else 255) = 255 := by
    split_ifs <;> simp
  unfold cOf ctOf fixedMu
  rw [firstByte_of _ _ e0, key _ _ 63 hb, key _ _ 63 hb]
  have := key _ [] 47 hb
  rw [List.append_nil] at this
  rw [this]

/-- Control: under one hash, a run at a seed whose first byte is 0 signs with a positive chance under each named rule, and
at every other seed `N` runs fail for every `N`. -/
theorem seeds_apart (R : EarlyRule) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : ℕ → Holdings M) (msg : Bytes) (hR : R.Named) (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    (a.1 0 = 0 → 0 < signsFrom R firstByte expandA p a s piece st (v 0) msg) ∧
    (a.1 0 ≠ 0 → ∀ N, (World.plain firstByte expandA).Pr (signed R (.plain firstByte expandA) p a s piece
      (honestRuns (.plain firstByte expandA) msg N st.batches.length st.nonces.length st.attempts.length v) st msg) = 0) := by
  refine ⟨fun h => maySign R firstByte expandA M p a s piece st (v 0) msg hR h1 h2 hsum ?_, fun h N => ?_⟩
  · rw [challenge_firstByte, if_pos h]
    exact (whole_iff _).2 ball_zero_count
  have no (v : Holdings M) (x : NoncePiece) (y : AttemptPiece) : ¬ MeetsAt R firstByte p a s piece v msg x y := fun hm => by
    have := hm.2
    rw [challenge_firstByte, if_neg h] at this
    exact ball_last_count ((whole_iff _).1 this)
  have all : ∀ N (v : ℕ → Holdings M) st, within R firstByte expandA p a s piece msg N v st = 0 := by
    intro N
    induction N with
    | zero =>
      intro v st
      have e : (honestRuns (.plain firstByte expandA) msg 0 st.batches.length st.nonces.length st.attempts.length v).serve
          (@parties M R (.plain firstByte expandA) ⟨p, false⟩ a s piece) st = pure (none, st) := rfl
      rw [within, e, fixedLaw_pure, mean_pure]
      unfold verdict
      rw [Option.elim_none, law_pure, mean_pure, ind_false]
    | succ N ih =>
      intro v st
      rw [within_succ]
      refine le_antisymm ((run_le R firstByte expandA p a s piece st (v 0) msg h1 h2 hsum _ ind fun m z hz => ?_).trans ?_)
        zero_le
      · obtain ⟨o, st'⟩ := z
        by_cases hm : m
        · have hv := verdict_ending firstByte a s hz
          obtain ⟨σ, e, -⟩ := hz.2.1 hm
          obtain rfl : o = some σ := e
          rw [afterFirst, Option.elim_some, hv]
        · obtain rfl : o = none := hz.2.2 hm
          rw [afterFirst_none R firstByte expandA p a s piece msg N v st st' hz.1, ih]
          exact zero_le
      · simp only [fun x y => ind_neg (no (v 0) x y), mean_const, le_refl]
  rw [signed_eq]
  exact (congrArg ENNReal.toReal (all N v st)).trans ENNReal.toReal_zero
end Nunatak.Protocol.Witness
