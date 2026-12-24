import Gyre.Online.Witness.Base
/-! # The game can be played and won

Under every hash, matrix and key an attempt is accepted with a positive chance. A forger with no bound on its work wins
the game for sure, so the bound of the main theorem is no statement about an event that cannot occur. -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The draw with the nonce 0 is accepted. -/
theorem zero_accepted (H : Bytes → Out) (A : Mat) {s : Pair} (hs : Short s) (d : Vec 6 Fq) (mu : Bytes) :
    ∃ x σ, tryOut H A s d mu (0, 0) (wide 0) 0 = (x, some σ) := by
  have hb (w) : Bounds (cOf H mu w) s (image A s) := bounds _ hs _
  have hy (i) : |(0 : Vec 5 ℤ) i| ≤ 1000 := by simp
  unfold tryOut
  dsimp only
  generalize rounded d (scaled A (wide 0) (maskSample A (0, 0)) 0) 0 = w
  have hv := (low_chosen (A := A) (d := d) (W := 0) (m' := 0) hy (fun k => by rw [modq_zero, app_zero]; simp) (by simp) (hb w)).2
  refine ⟨_, _, if_pos ⟨psi_window hy (hb w), fun k => ?_, ?_⟩⟩
  · have := abs_le.1 ((hb w).two k); have := hv k
    change -261683 ≤ vOf (chosen A s d 0 0 _) k ∧ vOf (chosen A s d 0 0 _) k ≤ 261682
    simp only [Pi.zero_apply] at this; omega
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    have := abs_le.1 ((hb w).two k); have := abs_le.1 ((hb w).low k); have := hv k
    change ¬ (261888 < vOf (chosen A s d 0 0 _) k + 9 + _ ∨ vOf (chosen A s d 0 0 _) k - 8 + _ ≤ -261888)
    simp only [Pi.zero_apply] at this; omega
theorem inRange_zero : InRange (0, 0) := ⟨by simp, by simp⟩

/-- Under every hash, matrix, short key, `D` and `μ`, an attempt is accepted with a positive chance. -/
theorem accepted (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    ∃ x σ, (x, some σ) ∈ (law (attempt (fixedHash H) A s d mu)).support := by
  obtain ⟨x, σ, h⟩ := zero_accepted H A ⟨h1, h2⟩ d mu
  refine ⟨x, σ, ?_⟩
  simp only [law_attempt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨_, mem_masks inRange_zero, _, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, h.symm⟩

instance : Nonempty Sig := ⟨⟨[], 0, fun _ => false⟩⟩
/-- The forger that searches for a signature on the empty message, and starts no attempt. -/
def search (H : Bytes → Out) (expandA : Rho → Mat) : Forger (.plain H expandA) := fun pk =>
  pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)
theorem winnable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) :
    Starts _ (search H expandA) 0 ∧ (World.plain H expandA).Pr (game _ strong (search H expandA)) = 1 := by
  refine ⟨fun _ => trivial, ?_⟩
  change (law (game (.plain H expandA) strong (search H expandA)) True).toReal = 1
  have key (a : Rho × Mat) {s : Pair} (hs : Short s) (f) :
      law (play (.plain H expandA) strong (search H expandA) a s f) = .pure True := by
    obtain ⟨x, σ, h⟩ := zero_accepted H a.2 hs 0 (muOf H (.of a (image a.2 s)) [])
    have e := epsilon_spec (p := fun σ => accepts (fixedHash H) 55 (.of a (image a.2 s)) [] σ = pure True)
      ⟨σ, passOut_valid hs (forward hs inRange_zero h).1⟩
    refine (congrArg law (?_ : _ = pure True)).trans (law_pure _)
    change (accepts (fixedHash H) 55 _ [] _ >>= fun v => pure (v ∧ _)) = _
    rw [e, pure_bind]
    cases strong <;> simp
  have e : law (game (.plain H expandA) strong (search H expandA)) = .pure True := by
    refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw Stock.key _).trans ?_
    exact (bind_congr_support _ fun s hs => key a (Stock.key_short hs) fun _ d _ mu => attempt (fixedHash H) a.2 s d mu).trans (PMF.bind_const _ _)
  rw [e, PMF.pure_apply_self, ENNReal.toReal_one]
end Gyre.Online
