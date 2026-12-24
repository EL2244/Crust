import Nunatak.Band.Proof.FromStart.Run
import Nunatak.Band.Proof.FromStart.Means
/-! # From the preprocessing to the signature

The run from a state with no offsets yet at the new attempt's point draws the hidden nonce piece, the hidden dither, the
fresh opening, the tag keys and the offsets, and signs with the logged signature exactly when the attempt passes on these
values. The online game draws a uniform rounding, the hidden piece given it, the hidden dither and the offsets. The two
means agree: a uniform rounding and a piece drawn given it make a uniform piece, and the offsets are uniform in both.
From any state, each draw ends in order, and some draw passes whatever the offsets are. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Party Roles Signer lackedBy pieceOf roleOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal

namespace FromStartProof

/-- The attempt passes, with the hidden nonce piece `x`, the hidden dither `d` and the offsets `ζ`. -/
def outcome (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (p : Party) (roles : Roles)
    (X : Piece → NoncePiece) (u : Piece → Dither) (msg : Bytes) (x : NoncePiece) (d : Dither) (ζ : Offsets) : Prop :=
  (settleOut H a.2 s ⟨lackedBy ((⟨p, false⟩ : Corruption).role roles),
    gOf (update X (lackedBy ((⟨p, false⟩ : Corruption).role roles)) x), X, u, keyPieceAt piece roles, 0⟩ x d ζ
    (fixedMu H (.of a (image a.2 s)) msg)).2 ≠ none

theorem out_prepared {M : Mac} (H : Bytes → Out) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) (ζ : Offsets) (msg : Bytes) :
    (trueOut H a s piece ⟨p, false⟩ (prepared a ⟨p, false⟩ roles X u own keys tags x d fr ks) ζ msg ≠ none) =
      outcome H a s piece p roles X u msg x d ζ := by
  show ((settleOut H a.2 s (namedOf piece (prepared a ⟨p, false⟩ roles X u own keys tags x d fr ks)
      (lackedBy ((⟨p, false⟩ : Corruption).role roles)) ζ)
    (update X (lackedBy ((⟨p, false⟩ : Corruption).role roles)) x (lackedBy ((⟨p, false⟩ : Corruption).role roles)))
    (update u (lackedBy ((⟨p, false⟩ : Corruption).role roles)) d (lackedBy ((⟨p, false⟩ : Corruption).role roles))) ζ
    (fixedMu H (.of a (image a.2 s)) msg)).2 ≠ none) = _
  rw [update_self, update_self]
  exact congrArg (fun z : Shown × Option Sig => z.2 ≠ none) (settleOut_congr H a.2 s x d ζ _ rfl rfl rfl
    (show update (update X (lackedBy ((⟨p, false⟩ : Corruption).role roles)) x) (lackedBy ((⟨p, false⟩ : Corruption).role roles)) x =
      update X (lackedBy ((⟨p, false⟩ : Corruption).role roles)) x by rw [update_idem])
    (show update (update u (lackedBy ((⟨p, false⟩ : Corruption).role roles)) d) (lackedBy ((⟨p, false⟩ : Corruption).role roles)) d =
      update u (lackedBy ((⟨p, false⟩ : Corruption).role roles)) d by rw [update_idem]))

/-- **The chance of a signature, as a mean over the draws of the run**, from any state. -/
theorem signsFrom_eq {M : Mac} (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    signsFrom H E p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ =
      (mean (unif NoncePiece) fun x => mean (unif Dither) fun d => mean (unif (Eta × Omega)) fun fr =>
        mean (unif (Signer → M.F × M.F)) fun ks => mean (lawW H E (lookup st.table (st.attempts.length,
          fun k => ((prepared a ⟨p, false⟩ roles X u own keys tags x d fr ks).own k).2))) fun z =>
            ind (outcome H a s piece p roles X u msg x d z.1)).toReal := by
  show (lawW H E _ True).toReal = _
  congr 1
  refine (mean_ind_true _).symm.trans ((run_mean H E a s piece p roles X u own keys tags msg m₁ m₂ m₃ m₄ st h1 h2 hsum _
    (fun _ out => ind (out ≠ none)) fun _ out st' ho hacc _ => ?_).trans (by simp only [out_prepared]))
  obtain ⟨-, -, hlog, -⟩ := ho
  cases out with
  | none => simp [Option.elim, lawW_pure]
  | some σ =>
    have h : accepts (PW H E).hash 55 (.of a (image a.2 s)) msg σ = pure True := hacc σ rfl
    simp [Option.elim, h, lawW_pure, hlog]

theorem swap_draw (J : Piece) (q : PMF NoncePiece) (F : Offsets → NoncePiece → Dither → Offsets → ℝ≥0∞)
    (hF : ∀ ζ x d ζ', F ζ x d ζ' = F 0 x d ζ') :
    mean (unif Offsets) (fun ζ => mean q fun x => mean (unif Dither) fun d =>
      mean (if J = 2 then PMF.pure ζ else unif Offsets) (F ζ x d)) =
    mean q fun x => mean (unif Dither) fun d => mean (unif Offsets) (F 0 x d) := by
  rw [mean_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_comm]
  exact congrArg _ (funext fun d => mean_draw J (fun ζ ζ' => F ζ x d ζ') fun ζ ζ' => hF ζ x d ζ')

/-- **The online game's side, as a mean over a uniform hidden piece.** -/
theorem rhs_means (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (p : Party) (roles : Roles)
    (X : Piece → NoncePiece) (u : Piece → Dither) (msg : Bytes) :
    mean (law (do
      let g ← sample (unif (Vec 5 (ZMod 8))); let ζ ← sample (unif Offsets)
      let n : Named := ⟨lackedBy ((⟨p, false⟩ : Corruption).role roles), g, X, u, keyPieceAt piece roles, ζ⟩
      let r ← attempt (fixedHash H) a.2 s n (fixedMu H (.of a (image a.2 s)) msg)
      pure (r.2 ≠ none))) ind =
    mean (unif NoncePiece) fun x => mean (unif Dither) fun d => mean (unif Offsets) fun ζ =>
      ind (outcome H a s piece p roles X u msg x d ζ) := by
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, law_attempt, LowerBounds.Exact.law_pure, mean_bind, mean_pure]
  unfold outcome
  generalize lackedBy ((⟨p, false⟩ : Corruption).role roles) = J
  generalize keyPieceAt piece roles = key
  generalize fixedMu H (.of a (image a.2 s)) msg = mu
  refine Eq.trans (congrArg _ (funext fun g => swap_draw J _
    (fun ζ x d ζ' => ind ((settleOut H a.2 s ⟨J, g, X, u, key, ζ⟩ x d ζ' mu).2 ≠ none)) fun ζ x d ζ' =>
      congrArg (fun z => ind (z.2 ≠ none)) (settleOut_congr H a.2 s (n := ⟨J, g, X, u, key, ζ⟩)
        (n' := ⟨J, g, X, u, key, 0⟩) x d ζ' mu rfl rfl rfl rfl rfl))) ?_
  exact mean_given_gOf J X (fun g x => mean (unif Dither) fun d => mean (unif Offsets) fun ζ =>
    ind ((settleOut H a.2 s ⟨J, g, X, u, key, 0⟩ x d ζ mu).2 ≠ none))
end FromStartProof

/-- **From the preprocessing to the signature.** -/
theorem fromStart : FromStart := by
  intro H E M p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT
  rw [FromStartProof.signsFrom_eq H E p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum]
  show _ = (law _ True).toReal
  congr 1
  refine Eq.trans ?_ ((FromStartProof.rhs_means H a s piece p roles X u msg).symm.trans (mean_ind_true _))
  refine congrArg (mean (unif NoncePiece)) (funext fun x => congrArg (mean (unif Dither)) (funext fun d => ?_))
  simp only [FromStartProof.mean_lookup H E (hT _) fun ζ => ind (FromStartProof.outcome H a s piece p roles X u msg x d ζ),
    mean_const]

/-- **Honest parties sign with a positive chance.** -/
theorem maySign : MaySign := by
  intro H E M p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum
  rw [FromStartProof.signsFrom_eq H E p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum]
  refine ENNReal.toReal_pos (fun h0 => ?_) (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
  have zero : ∀ {α : Type} {q : PMF α} {g : α → ℝ≥0∞}, mean q g = 0 → ∀ b ∈ q.support, g b = 0 := fun h b hb =>
    (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h b)).resolve_left hb
  -- the point of the offsets reads neither the nonce nor the dither
  let point : Point := (st.attempts.length,
    fun k => ((FromStartProof.prepared a ⟨p, false⟩ roles X u own keys tags (X 0) 0 (own 0) keys).own k).2)
  obtain ⟨z, hz⟩ := (lawW H E (lookup st.table point)).support_nonempty
  let J := lackedBy ((⟨p, false⟩ : Corruption).role roles)
  obtain ⟨x, hg, σ, hσ⟩ := accepted_draw H a.2 ⟨h1, h2⟩ ⟨J, gOf X, X, u, keyPieceAt piece roles, 0⟩ 0 z.1
    (fixedMu H (.of a (image a.2 s)) msg)
  have h := zero (zero (zero (zero (zero h0 x (PMF.mem_support_uniformOfFintype _)) 0 (PMF.mem_support_uniformOfFintype _))
    (own 0) (PMF.mem_support_uniformOfFintype _)) keys (PMF.mem_support_uniformOfFintype _)) z hz
  rw [ind_pos] at h
  · exact one_ne_zero h
  unfold FromStartProof.outcome
  rw [show gOf (update X J x) = gOf X from hg, hσ]
  exact Option.some_ne_none _

/-- **Honest parties meet no failed check.** -/
theorem endsOrderly : EndsOrderly := by
  intro H E M p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum
  show (lawW H E _ True).toReal = 1
  rw [← ENNReal.toReal_one]
  congr 1
  refine (mean_ind_true _).symm.trans ((FromStartProof.run_mean H E a s piece p roles X u own keys tags msg m₁ m₂ m₃ m₄ st
    h1 h2 hsum _ (fun _ _ => 1) fun _ out st' ho hacc _ => ?_).trans (by simp only [mean_const]))
  rw [lawW_pure, mean_pure, ind_pos ⟨ho, hacc⟩]

/-- **Honest parties sign often**, given that an attempt of the online game passes often. -/
theorem honestRate_of (h : AttemptPasses) : HonestRate := by
  intro H E M p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT
  rw [fromStart H E M p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT]
  show _ ≤ (law _ True).toReal
  refine (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mp ?_
  rw [← mean_ind_true]
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, mean_bind]
  refine le_trans (le_of_eq (mean_const (unif (Vec 5 (ZMod 8))) _).symm) (mean_mono _ fun g _ => ?_)
  refine le_trans (le_of_eq (mean_const (unif Offsets) _).symm) (mean_mono _ fun ζ _ => ?_)
  have hp := h H a.2 s ⟨lackedBy ((⟨p, false⟩ : Corruption).role roles), g, X, u, keyPieceAt piece roles, ζ⟩
    (fixedMu H (.of a (image a.2 s)) msg) h1 h2
  refine le_of_le_of_eq ((ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mpr hp) ?_
  change law _ True = _
  rw [← mean_ind_true, LowerBounds.Exact.law_map, mean_map]
  simp only [LowerBounds.Exact.law_pure, mean_pure]
end Nunatak.Band.Protocol
