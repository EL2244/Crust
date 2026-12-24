import LowerBounds.Rounds.Statement.OneOracle
import LowerBounds.Rounds.Proof.Balance
import LowerBounds.Rounds.Proof.OneOracleTools
/-! # Ties between the standard's verifier on one oracle and the balanced format

On the table `O`, Algorithm 3 reads SHAKE256 at four kinds of input: the key's hash, the digest, the point
$\mu \Vert \mathbf{w}_1$ and the stream of $\tilde{c}$. The verifier of `Statement/Verifier` with the table of points and the
table of streams reads the same values, so the two accept the same signatures. `ballFmt` then agrees with both wherever
the stream of the signature's hash value suffices. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

variable {ℓ nb : ℕ}

/-- The table of streams: the answers at the 48-byte inputs. -/
def streamsOf (O : Input ℓ → Answer nb) (y : Str 48) : Fin nb → Fin 256 :=
  if h : 48 ≤ ℓ then O ⟨y.1, by rw [y.2]; exact h⟩ else fun _ => 0

theorem call_run (O : Input ℓ → Answer nb) (x : Bytes) (h : x.length ≤ ℓ) : (call x).run O = O ⟨x, h⟩ := by
  simp [call, h, Tree.run]

theorem shake_h (X₀ : Xof) (O : Input ℓ → Answer nb) (x : Bytes) (h : x.length ≤ ℓ) (n : ℕ) :
    (shake X₀ O).h x n = List.ofFn fun i : Fin n => stream (O ⟨x, h⟩) i := by
  simp [Xof.h, shake, h]

theorem shake_h_48 (X₀ : Xof) (O : Input ℓ → Answer nb) (hℓ : 48 ≤ ℓ) (y : Str 48) (n : ℕ) :
    (shake X₀ O).h y.1 n = (withStream X₀ (streamsOf O)).h y.1 n := by
  rw [shake_h X₀ O y.1 (by rw [y.2]; exact hℓ)]
  simp [Xof.h, withStream, y.2, streamsOf, hℓ]

theorem sib_shake (X₀ : Xof) (O : Input ℓ → Answer nb) (hℓ : 48 ≤ ℓ) (b : Bound) (y : Str 48) :
    sampleInBall ml65 (shake X₀ O) b y.1 = sampleInBall ml65 (withStream X₀ (streamsOf O)) b y.1 :=
  sib_congr b y.1 (shake_h_48 X₀ O hℓ y)

/-- The format on one oracle is the format on its table of streams. -/
theorem ballFmt_shake (X₀ : Xof) (O : Input ℓ → Answer nb) (hℓ : 48 ≤ ℓ) (b : Bound) (c₀ : Chal) (pk : Bytes) :
    ballFmt (shake X₀ O) b c₀ pk = ballFmt (withStream X₀ (streamsOf O)) b c₀ pk := by
  unfold ballFmt chalOf
  congr 1
  funext y
  rw [sib_shake X₀ O hℓ b y]

theorem points_val (O : Input ℓ → Answer nb) (hℓ : 832 ≤ ℓ) (μ : Str 64) (w : W1) :
    (points O μ w).1 = List.ofFn fun i : Fin 48 => stream (O ⟨μ.1 ++ w.1, by simp [μ.2, w.2, w1Len65]; omega⟩) i := by
  have hl : (μ.1 ++ w.1).length ≤ ℓ := by simp [μ.2, w.2, w1Len65]; omega
  simp only [points, call_run O _ hl, Answer.first]
  rfl

theorem commitmentOf_congr {X X' : Xof} (b : Bound) (hG : X.G = X'.G) (pk sig : Bytes)
    (hs : sampleInBall ml65 X b (sigDecode ml65 sig).1 = sampleInBall ml65 X' b (sigDecode ml65 sig).1) :
    commitmentOf ml65 X b pk sig = commitmentOf ml65 X' b pk sig := by
  have hA : ∀ rho, expandA ml65 X b rho = expandA ml65 X' b rho := fun rho => by
    simp only [expandA, rejNTTPoly, hG]
  unfold commitmentOf
  simp only [hA, hs]

theorem commitmentOf_length {X : Xof} (b : Bound) {pk sig w : Bytes} (h : commitmentOf ml65 X b pk sig = some w) :
    w.length = w1Len ml65 := by
  unfold commitmentOf at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl⟩ := h
  exact w1Encode_length ml65 _

theorem ct_len (sig : Bytes) (h : sig.length = ml65.sigLen) : (sigDecode ml65 sig).1.length = 48 := by
  rw [ct_eq]; simp [h, Params.sigLen]

/-- On one oracle, Algorithm 8 accepts exactly what it accepts on the table of points and the table of streams. -/
theorem verifyMu_shake (X₀ : Xof) (O : Input ℓ → Answer nb) (hℓ : 832 ≤ ℓ) (b : Bound) (pk : Bytes) (mu : Str 64)
    (sig : Bytes) : verifyMu ml65 (shake X₀ O) b pk mu.1 sig = some true ↔
      verifyMu ml65 (patch ml65 (withStream X₀ (streamsOf O)) (points O)) b pk mu.1 sig = some true := by
  rw [verifyMu_iff, verifyMu_iff]
  refine and_congr Iff.rfl (and_congr_right fun hsig => and_congr Iff.rfl ?_)
  have hc := ct_len sig hsig
  have hs : sampleInBall ml65 (shake X₀ O) b (sigDecode ml65 sig).1 =
      sampleInBall ml65 (patch ml65 (withStream X₀ (streamsOf O)) (points O)) b (sigDecode ml65 sig).1 := by
    rw [sib_shake X₀ O (by omega) b ⟨_, hc⟩]
    refine sib_congr b _ fun n => ?_
    simp only [Xof.h, patch, show ¬(sigDecode ml65 sig).1.length = 64 + w1Len ml65 by rw [hc, w1Len65]; decide,
      dif_neg, not_false_eq_true]
  rw [commitmentOf_congr (X := shake X₀ O) (X' := patch ml65 (withStream X₀ (streamsOf O)) (points O)) b rfl pk sig hs]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have hwl := commitmentOf_length b hw
  have e1 : (shake X₀ O).h (mu.1 ++ w) (ml65.lambda / 4) = (points O mu ⟨w, hwl⟩).1 := by
    rw [shake_h X₀ O _ (by simp [mu.2, hwl, w1Len65]; omega)]
    exact (points_val O hℓ mu ⟨w, hwl⟩).symm
  have e2 := patch_row ml65 (withStream X₀ (streamsOf O)) (points O) mu ⟨w, hwl⟩
  rw [e1]
  exact Iff.of_eq (congrArg _ e2.symm)


section Ties
variable (X₀ : Xof) (O : Input ℓ → Answer nb) (hℓ : 1952 ≤ ℓ) (b : Bound) (c₀ : Chal) (pk : Pk) (M : Str 64)
  (σ : Str 48 × Bytes)
include hℓ

theorem accepts_iff : Accepts (shake X₀ O) b pk M σ ↔ verifyMu ml65 (patch ml65 (withStream X₀ (streamsOf O)) (points O)) b
    pk.1 (digest (shake X₀ O) pk M).1 (σ.1.1 ++ σ.2) = some true := by
  unfold Accepts
  rw [verify_iff]
  simp only [List.length_nil, zero_le, true_and]
  exact verifyMu_shake X₀ O (by omega) b pk.1 (digest (shake X₀ O) pk M) _

/-- **Accepted, then valid.** A signature that Algorithm 3 accepts on `M` is valid in the balanced format on the row of
its digest. -/
theorem tie_valid (h : Accepts (shake X₀ O) b pk M σ) :
    (ballFmt (shake X₀ O) b c₀ pk.1).Valid (points O (digest (shake X₀ O) pk M)) (some σ) := by
  rw [ballFmt_shake X₀ O (by omega)]
  exact (ball_ties_proof X₀ b nb (streamsOf O) c₀ pk.1 σ.2 (points O) _ σ.1).1 ((accepts_iff X₀ O hℓ b pk M σ).1 h)

/-- **Valid, then accepted**, where the stream of the hash value suffices. -/
theorem accept_of_valid (h : (ballFmt (shake X₀ O) b c₀ pk.1).Valid (points O (digest (shake X₀ O) pk M)) (some σ))
    (hs : sampleInBall ml65 (shake X₀ O) b σ.1.1 ≠ none) : Accepts (shake X₀ O) b pk M σ := by
  rw [ballFmt_shake X₀ O (by omega)] at h
  rw [sib_shake X₀ O (by omega)] at hs
  exact (accepts_iff X₀ O hℓ b pk M σ).2 ((ball_ties_proof X₀ b nb (streamsOf O) c₀ pk.1 σ.2 (points O) _ σ.1).2 h hs)
end Ties

theorem sib_of_commitmentOf {X : Xof} (b : Bound) {pk sig w : Bytes} (h : commitmentOf ml65 X b pk sig = some w) :
    ∃ c, sampleInBall ml65 X b (sigDecode ml65 sig).1 = some c := by
  unfold commitmentOf at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, _, -, c, hc, -⟩ := h
  exact ⟨c, hc⟩

/-- **Accepted at a point, then lands there.** -/
theorem tie_lands (X₀ : Xof) (O : Input ℓ → Answer nb) (hℓ : 1952 ≤ ℓ) (b : Bound) (c₀ : Chal) (pk : Pk) (M : Str 64)
    (σ : Str 48 × Bytes) (w : W1) (h : Accepts (shake X₀ O) b pk M σ)
    (hw : commitmentOf ml65 (shake X₀ O) b pk.1 (σ.1.1 ++ σ.2) = some w.1) :
    (ballFmt (shake X₀ O) b c₀ pk.1).Lands (points O (digest (shake X₀ O) pk M)) (some σ) w := by
  obtain ⟨w', z, ho, hc⟩ := tie_valid X₀ O hℓ b c₀ pk M σ h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
  have hct : (sigDecode ml65 (σ.1.1 ++ σ.2)).1 = σ.1.1 := by rw [ct_eq]; exact List.take_left' σ.1.2
  obtain ⟨a, ha⟩ := sib_of_commitmentOf b hw
  rw [hct] at ha
  have hc' := (commit_eq (y := σ.1) (c₀ := c₀) (pk := pk.1) ha σ.2).symm.trans (h1 ▸ hc)
  simp only [stockFin, Option.bind_eq_some_iff] at hc'
  obtain ⟨w'', h2, h3⟩ := hc'
  have hw'' : w'' = w'.1 := by split_ifs at h3 with hh; exact congrArg Subtype.val (Option.some.inj h3)
  subst hw''
  obtain ⟨-, -, -, h4⟩ := (stock_commit ml65 (shake X₀ O) b pk.1 σ.1.1 σ.2 _ σ.1.2).1 h2
  have : w' = w := Subtype.ext (Option.some.inj (h4.symm.trans hw))
  subst this
  exact ⟨σ.2, ho, hc⟩

end LowerBounds.Rounds
