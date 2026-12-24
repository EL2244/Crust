import KeyMoves.Proof.SignerDetach
import MoulinTables.Proof.Whole

/-! # Many working keys: the simulator is close to the signer -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Function Classical MoulinTables
open Common.Ladder (joint)
open MoulinCores (bits smoothFactor one_le_smoothFactor)
open MoulinCores.Join (bits_pos)
open MoulinTables.Join (stages late_blind)
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll gameMany bareAll forgerAll)
open scoped ENNReal
variable {ι : Type} {s : ι → Crew} {N : Counts} {ball : Seed → Out} {key : Key}

section
variable {Q σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} {t : σ} {t' : σ'}
theorem odds_worth (ok : σ → Prop) (D : Prog Q R Prop) : Run.odds ⟨σ, h, t, fun r => r.1 ∧ ok r.2⟩ D = (worth h ok D t).toReal := by
  rw [worth, mean_ind]; rfl
theorem odds_plain (D : Prog Q R Prop) : Run.odds ⟨σ, h, t, (·.1)⟩ D = (worth h (fun _ => True) D t).toReal := by
  rw [← odds_worth]; simp only [and_true]
theorem worth_real {ok ok'} {D : Prog Q R Prop} : (worth h ok D t).toReal ≤ (worth h' ok' D t').toReal ↔ worth h ok D t ≤ worth h' ok' D t' :=
  ENNReal.toReal_le_toReal (worth_ne_top _ _ _ _) (worth_ne_top _ _ _ _)
theorem worth_mono {ok ok' : σ → Prop} (e : ∀ u, ok u → ok' u) (D : Prog Q R Prop) : worth h ok D t ≤ worth h ok' D t :=
  mean_mono _ fun _ _ => ind_mono (And.imp_right (e _))
end

theorem mid_flat {p : Profile} (ok : p.Ok) (good : GoodKey key) (x : Ask p) (t) (o : Bool) (ho : ∀ a C v, x = .commit a C v → o = true) :
    RatioLe (.ofReal smoothFactor ^ o.toNat) (vaultWith N ball key.1.2 (Flat.midAnswer key) x t) (vaultWith N ball key.1.2 (flatAnswer key) x t) := by
  have one : 1 ≤ ENNReal.ofReal smoothFactor ^ o.toNat := one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_smoothFactor)
  obtain _ | t := t
  · simp only [vaultWith, guarded]; exact .of_eq rfl one
  simp only [vaultWith, guarded]
  split_ifs with al
  swap
  · exact .of_eq rfl one
  cases x with
  | commit a C v =>
    rw [ho a C v rfl, Bool.toNat_true, pow_one]
    exact (Flat.commit_three ok good.1 t al.1.2.2.2.1 al.1.2.2.2.2).map _
  | _ => exact .of_eq (by simp only [vaultAnswer, Flat.midAnswer, flatAnswer]) one
/-- From the true vaults to the late games, at one factor for each commitment. -/
theorem plain_late {rank} (ok : ∀ i, (s i).Ok rank) (good : GoodKey key) {D : Viewer s} (hD : Law.Calls (commits s) D N.tries) :
    worth (joint fun i => vaultWith (p := (s i).p) N ball key.1.2 (plainAnswer key)) (fun z => ∀ i, z i ≠ none) D (fun _ => some ({}, {})) ≤
      .ofReal smoothFactor ^ N.tries * worth (joint fun i => through (late (p := (s i).p) N ball key.pub (keyed _ key.2))) (fun z => ∀ i, z i ≠ none) D
        fun _ => some {} := by
  refine (joint_le (h' := fun i => vaultWith (p := (s i).p) N ball key.1.2 (Flat.midAnswer key)) (ok := fun _ z => z ≠ none) (ok' := fun _ z => z ≠ none)
    (s' := fun _ => some ({}, {})) (fun i D => worth_real.1 ?_) D).trans ?_
  · rw [← odds_worth, ← odds_worth]; exact (Flat.plain_eq_mid D).le
  refine (worth_ratio _ _ (h' := joint fun i => vaultWith (p := (s i).p) N ball key.1.2 (flatAnswer key)) (ENNReal.one_le_ofReal.2 one_le_smoothFactor)
    (fun x z => (mid_flat (ok x.1).1 good x.2 _ _ ?_).map _) hD _).trans (mul_le_mul_right ?_ _)
  · obtain ⟨i, x⟩ := x
    dsimp only
    rintro a C v rfl; rfl
  · refine joint_le (ok := fun _ z => z ≠ none) (ok' := fun _ z => z ≠ none) (fun i D => worth_real.1 ?_) D
    rw [← odds_worth, ← odds_worth]; exact stepLate _ N ball key good D
theorem blind_sim (k : Public) (D : Viewer s) :
    worth (joint fun i => through (blind (p := (s i).p) ball k)) (fun _ => ∀ _ : ι, True) D (fun _ => {}) ≤
      worth (fun x z => fixed ball ((bareAll s).sim k x z)) (fun _ => True) D fun _ => {} := by
  refine (joint_le (h' := fun i x z => fixed ball (simulate (p := (s i).p) k x z)) (ok := fun _ _ => True) (ok' := fun _ _ => True) (s' := fun _ => {})
    (fun i D => worth_real.1 ?_) D).trans_eq ?_
  · rw [← odds_plain, ← odds_plain]; exact stepSame _ ball k D
  · congr 1
    · funext x z; exact (fixed_map ..).symm
    · simp

theorem closeAll (coded : CodedAll) (tilt : StepTilt) (form : ThreeOk) {rank} (ok : ∀ i, (s i).Ok rank) (N : Counts) (ball) (key : Key)
    (gb : GoodKey key → GoodBall key.2 ball) :
    Bounded ⟨_, detached (ruledAll s N) N.caps ball key, ((ruledAll s N).start, 0), fun r => r.1 ∧ (ruledAll s N).valid r.2.1⟩
      ⟨_, fun x z => fixed ball ((ruledAll s N).sim key.pub x z), (ruledAll s N).simStart, fun r => r.1⟩
      (chain (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages .three N)) := by
  intro D
  have s0 := one_le_smoothFactor
  have mono {x y : ℝ} (hx : 0 ≤ x) (l : x ≤ y) : chain (stages .three N) x ≤ chain (stages .three N) y := by
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    gcongr
  rw [odds_worth (fun u : (Kept s × ℕ × ℕ) × ℕ => (ruledAll s N).valid u.1), odds_plain]
  by_cases good : GoodKey key
  · obtain ⟨c1, c2⟩ := cut_calls (commits s) D (N.tries, N.calls)
    obtain ⟨F, p, D', hF, row, e2, e4⟩ := coded ι s rank N ball key _ form ok c1 c2
    have e1 := (worth_mono (ok := fun u : (Kept s × ℕ × ℕ) × ℕ => (ruledAll s N).valid u.1) (fun _ => And.left) D).trans ((detached_le (N := N) (ball := ball) ok good D (ruledAll s N).start 0
      (by simp)).trans ((plain_late ok good c1).trans (mul_le_mul_right e2 _)))
    have e3 := late_blind stepEarly stepSmall tilt stepSwap F p N ball key hF good (gb good) D'
    have e5 := ENNReal.toReal_mono (worth_ne_top _ _ _ _) (e4.trans ((blind_sim key.pub _).trans (cut_le _ _ _ D _ _)))
    rw [kept, odds_worth (· ≠ none), odds_plain, row] at e3
    rw [chain, Real.rpow_one, add_zero]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (worth_ne_top _ _ _ _)) e1).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
    exact mul_le_mul_of_nonneg_left (e3.trans (mono ENNReal.toReal_nonneg e5)) (by positivity)
  · rw [detached_bad good, ENNReal.toReal_zero]
    have := bits_pos 340; have := bits_pos Row.three.farBits
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    positivity

end ManyBooks
