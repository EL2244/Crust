import Nunatak.Band.Witness.Mac
import Nunatak.Band.Witness.Runs
import Nunatak.Band.Main
/-! # Controls for the rate in the mean over keys

The mean that `StockKeyRate` bounds from below stays under `0.19 + 2^-199`, so the claim at 0.2 is false. Under one hash a message
names the challenge, so the limit on what the message reads has force. -/
noncomputable section
namespace Nunatak.Band.Witness
open Classical Function Common Common.Regularity Nunatak.Band.Protocol
open Finset hiding image
open Nunatak (cOf ctOf Key)
open Nunatak.Protocol (Party Roles Signer lackedBy Corruption ModPair keyPieceAt Eta pr_seeded pr_fixed pr_mem
  entry_table sum_update_piece)
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal

/-- A 256-byte answer that starts with the given bytes. -/
def pad (x : Bytes) : Out := fun i => x.getD i 0
theorem take_len (m : ℕ) (o : Out) (h : m ≤ 256) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn]; omega
theorem take_pad (m : ℕ) (x : Bytes) (h : m ≤ 256) (hx : m ≤ x.length) : take m (pad x) = x.take m := by
  apply List.ext_getElem
  · rw [take_len m _ h, List.length_take]; omega
  · intro i h1 h2
    have : i < x.length := by rw [List.length_take] at h2; omega
    simp only [take, List.getElem_take, List.getElem_ofFn, pad]
    exact List.getD_eq_getElem _ _ this
/-- A hash under which a message of 64 bytes names the challenge. -/
def naming (dec : Bytes → Out) : Bytes → Out := fun x =>
  if x.length = 128 then pad (x.drop 64) else if x.length = 832 then pad x else dec x
/-- Under this hash the challenge of a message of 64 bytes is the same for every `w₁`, and the message picks it. -/
theorem names (dec : Bytes → Out) (pk : PK) (msg : Bytes) (hm : msg.length = 64) (w1 : Vec 6 (ZMod 16)) :
    cOf (naming dec) (fixedMu (naming dec) pk msg) w1 = sampleInBall (dec (msg.take 48)) := by
  have l1 := take_len 64 (naming dec pk.encode) (by norm_num)
  have e1 : fixedMu (naming dec) pk msg = msg := by
    unfold fixedMu
    generalize take 64 (naming dec pk.encode) = tr at l1
    have : naming dec (tr ++ msg) = pad msg := by
      unfold naming
      rw [if_pos (by rw [List.length_append, l1, hm]), List.drop_left' l1]
    rw [this, take_pad 64 msg (by norm_num) hm.ge, List.take_of_length_le hm.le]
  have lw : (w1Encode w1).length = 768 := by rw [w1Encode_form, bitPack, List.length_ofFn]
  have e2 : ctOf (naming dec) msg w1 = msg.take 48 := by
    unfold ctOf
    generalize w1Encode w1 = wb at lw
    have : naming dec (msg ++ wb) = pad (msg ++ wb) := by
      unfold naming
      rw [if_neg (by rw [List.length_append, lw, hm]; norm_num), if_pos (by rw [List.length_append, lw, hm])]
    rw [this, take_pad 48 _ (by norm_num) (by rw [List.length_append, lw, hm]; norm_num), List.take_append_of_le_length (by omega)]
  unfold cOf
  rw [e1, e2]
  unfold naming
  rw [if_neg (by rw [List.length_take, hm]; norm_num), if_neg (by rw [List.length_take, hm]; norm_num)]
/-- Control: under this hash the calm share is zero whenever the challenge that the message names is not calm. -/
theorem shareZero (dec : Bytes → Out) (pk : PK) (msg : Bytes) (hm : msg.length = 64) (t : Vec 6 Fq)
    (h : ¬ Calm t (sampleInBall (dec (msg.take 48)))) : calmShare (naming dec) t (fixedMu (naming dec) pk msg) = 0 := by
  unfold calmShare
  have : (fun w1 => Calm t (cOf (naming dec) (fixedMu (naming dec) pk msg) w1)) = fun _ => False := by
    funext w1; rw [names dec pk msg hm]; exact eq_false h
  rw [this, Gyre.Online.pr_eq_law, Gyre.Online.law_map, ← mean_ind_true, mean_map]
  have z : ind False = 0 := by simp [ind]
  rw [z, mean_const, ENNReal.toReal_zero]

/-- A cap on the chance of a pass, whatever is named, caps the chance that an honest run signs. -/
theorem signs_le {M : Mac} (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (st : Protocol.State M) (roles : Roles) (X u own keys tags) (msg : Bytes) (m₁ : Opening M) (m₂ m₃ m₄) (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hT : ∀ ω, st.table (st.attempts.length, ω) = none) (b : ℝ)
    (hb : 0 ≤ b)
    (h : ∀ n, Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) a.2 s n (fixedMu H (.of a (image a.2 s)) msg)) ≤ b) :
    signsFrom H E p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ ≤ b := by
  rw [fromStart' H E M p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT]
  show (law _ True).toReal ≤ _
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  rw [← mean_ind_true]
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, mean_bind]
  refine le_trans (mean_mono _ fun g _ => ?_) (le_of_eq (mean_const (unif (Vec 5 (ZMod 8))) _))
  refine le_trans (mean_mono _ fun ζ _ => ?_) (le_of_eq (mean_const (unif Offsets) _))
  have hp := h ⟨lackedBy ((⟨p, false⟩ : Corruption).role roles), g, X, u, keyPieceAt piece roles, ζ⟩
  refine le_of_eq_of_le ?_ ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hb).mpr hp)
  change _ = law _ True
  rw [← mean_ind_true, LowerBounds.Exact.law_map, mean_map]
  simp only [LowerBounds.Exact.law_pure, mean_pure]
/-- Control: the mean that `StockKeyRate` bounds from below is at most `0.19 + 2^-199`. -/
theorem upper (H : Bytes → Out) (M : Mac) (p : Party) (named : Key → Party → ModPair)
    (v : Key → Holdings M) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) :
    𝔼 E, signsInGame H E p named v msg m₁ m₂ m₃ m₄ ≤ 19 / 100 + 1 / 2 ^ 199 := by
  have z (A : Mat) : 0 ≤ lossOf A := (RateProof.attempt_line H A 0 ⟨0, 0, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩ []
    (by simp [size]) (by simp [size])).2
  have one (E : Rho → Mat) : signsInGame H E p named v msg m₁ m₂ m₃ m₄ ≤ 𝔼 rho, (19 / 100 + min 1 (lossOf (E rho))) := by
    have e : signsInGame H E p named v msg m₁ m₂ m₃ m₄ = 𝔼 rho, (mean Stock.key fun s => .ofReal
        (signsFrom H E p (rho, E rho) s (update (named ((rho, E rho), image (E rho) s)) p ((modq s.1, modq s.2) -
          ∑ p' ∈ univ.erase p, named ((rho, E rho), image (E rho) s) p')) ⟨fun _ => none, [], []⟩
          (v ((rho, E rho), image (E rho) s)).roles (v ((rho, E rho), image (E rho) s)).X (v ((rho, E rho), image (E rho) s)).u
          (v ((rho, E rho), image (E rho) s)).own (v ((rho, E rho), image (E rho) s)).keys (v ((rho, E rho), image (E rho) s)).tags
          (msg rho (high (image (E rho) s))) m₁ m₂ m₃ m₄)).toReal := pr_seeded H E _
    rw [e]
    refine expect_le_expect fun rho _ => ?_
    have hb : (0 : ℝ) ≤ 19 / 100 + min 1 (lossOf (E rho)) := add_nonneg (by norm_num) (le_min zero_le_one (z _))
    refine ENNReal.toReal_le_of_le_ofReal hb ?_
    refine le_trans (mean_mono _ fun s hs => ENNReal.ofReal_le_ofReal ?_) (le_of_eq (mean_const Stock.key _))
    rcases le_total 1 (lossOf (E rho)) with l | l
    · rw [min_eq_left l]; exact (pr_mem H E _).2.trans (by norm_num)
    · rw [min_eq_right l]
      exact signs_le H E p _ s _ _ _ _ _ _ _ _ _ m₁ m₂ m₃ m₄ (Stock.key_short hs).1 (Stock.key_short hs).2
        (sum_update_piece _ _ _) (fun _ => rfl) _ (add_nonneg (by norm_num) (z _)) fun n =>
          attempt_le H (E rho) s n _ (Stock.key_short hs).1 (Stock.key_short hs).2
  refine (expect_le_expect fun E _ => one E).trans ?_
  refine entry_table (ι := Rho) (fun _ A => 19 / 100 + min 1 (lossOf A)) _ fun _ => ?_
  rw [expect_add_distrib, expect_const univ_nonempty]
  exact add_le_add le_rfl small'
/-- Control: `StockKeyRate` with 0.2 in place of 0.023 is false. -/
theorem notAtFifth : ¬ ∀ (H : Bytes → Out) (M : Mac) (p : Party) (named : Key → Party → ModPair)
    (v : Key → Holdings M) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine)
    (m₄ : Low), 0.2 ≤ 𝔼 expandA, signsInGame H expandA p named v msg m₁ m₂ m₃ m₄ := by
  intro h
  obtain ⟨M, -⟩ := designMac
  have a := h (fun _ _ => 0) M 0 (fun _ _ => 0) (fun _ => ⟨Equiv.refl _, fun _ => 0, fun _ _ => 0, fun _ => (0, fun _ => 0), fun _ => (0, 0), fun _ => 0⟩)
    (fun _ _ => []) ((0, fun _ => 0), 0) (fun _ => 0, fun _ => 0) (fun _ => none, fun _ => none) (fun _ => 0)
  have b := upper (fun _ _ => 0) M 0 (fun _ _ => 0) (fun _ => ⟨Equiv.refl _, fun _ => 0, fun _ _ => 0, fun _ => (0, fun _ => 0), fun _ => (0, 0), fun _ => 0⟩)
    (fun _ _ => []) ((0, fun _ => 0), 0) (fun _ => 0, fun _ => 0) (fun _ => none, fun _ => none) (fun _ => 0)
  have c : (1 / 2 ^ 199 : ℝ) < 1 / 100 := by norm_num
  linarith
set_option exponentiation.threshold 600 in
/-- The two bounds lie under 0.024 and 0.036, the mean size is under 13,445 a coefficient, and at `87 · 2^64` requests the whole loss
lies between `2^-129` and `2^-128`. -/
theorem stockKeyFigures : (0.1683 * (1 - (20650000 / 24176640 + 256 / 9 ^ 5)) : ℝ) < 0.024 ∧ (1 - (20650000 / 21504000 + 256 / 9 ^ 5) : ℝ) < 0.036 ∧
    (20650000 / 1536 : ℝ) ≤ 13445 ∧ (1 / 2 ^ 129 : ℝ) < wholeLoss (87 * 2 ^ 64) ∧ wholeLoss (87 * 2 ^ 64) < 1 / 2 ^ 128 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> (unfold wholeLoss; norm_num)
end Nunatak.Band.Witness
