import MoulinCores.Witness.Reuse
import Common.Tools.Rounding

/-! # Controls: a dither that shows, and the window

Each caller runs beside the true vault with no rules. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Common.Negacyclic Finset Function
variable {p : Profile}

/-- Rounds an attempt, reads `w₁`, the low part and the dither, and gives the low part with the gap between the dither and the value that
the public parts would fix. -/
def showAll (a : Name) (J : Vec 6 ℕ) (υ : High) (v : p.Named) (c : Chal) : Caller p (Vec 6 Fq × Dither) := do
  put (.round a J υ v)
  let w ← put (.settle a []); let ψ ← put (.low a univ c); let U ← put (.spoilDither a)
  pure (ψ, U - ditherOf w υ ψ)

/-- The lift at a place, after a rounding. -/
def liftAt (V : Vault p) (a : Name) (J : Vec 6 ℕ) (v : p.Named) (i : Place) : ℤ :=
  let core := V.cores ((V.tries a).plan.block i); p.lift core.named v J core.residue core.coins i
/-- The low part under `c`, after a rounding. -/
def lowAt (key : Key) (V : Vault p) (a : Name) (J : Vec 6 ℕ) (c : Chal) : Vec 6 Fq := fun i =>
  (V.cores ((V.tries a).plan.block i)).residue i + 16 * p.moved J i - 16 * scale c (modq key.2.2) i

theorem showAll_run (key : Key) (V : Vault p) (a : Name) (J : Vec 6 ℕ) (υ : High) (v : p.Named) (c : Chal) :
    (lawWith (Vault.answer key) (showAll a J υ v c) V).map (·.1) =
      .pure (lowAt key V a J c, fun i => (liftAt V a J v i : ZMod 16) - (lowAt key V a J c i).val) := by
  rw [showAll, run_sure rfl, run_sure rfl, run_sure rfl, run_sure rfl, lawWith_pure, PMF.pure_map]
  have e : onSlots (p := p) univ (Vault.low key { V with tries := update V.tries a { V.tries a with
      point := fun i => (V.cores ((V.tries a).plan.block i)).residue i + 16 * p.moved J i
      arc := fun i => (V.tries a).dither i + υ i - liftAt V a J v i } } a c) = lowAt key V a J c := by
    funext i; simp [onSlots, Vault.low, lowAt]
  congr 1
  refine Prod.ext e (funext fun i => ?_)
  simp only [liftAt] at e
  simp only [e, update_self, ditherOf, Pi.sub_apply, liftAt]
  ring

/-- Control: beside `w₁` and the low part, the dither shows modulo 16 how often the lift wraps, that is, the integer `m` with
`lift = ψ' + 16 c s₂ + q m`. -/
theorem dither_shows_wrap (hp : p.Ok) (key : Key) (V : Vault p) (a : Name) {J : Vec 6 ℕ} (hJ : p.OnGrid J) (υ : High) (v : p.Named)
    (c : Chal) : ∃ m : Place → ℤ, (∀ i, liftAt V a J v i = (lowAt key V a J c i).val + 16 * scale c key.2.2 i + q * m i) ∧
      (lawWith (Vault.answer key) (showAll a J υ v c) V).map (·.1) = .pure (lowAt key V a J c, fun i => (m i : ZMod 16)) := by
  have h (i) : ∃ m : ℤ, liftAt V a J v i = (lowAt key V a J c i).val + 16 * scale c key.2.2 i + q * m := by
    have e : (((lowAt key V a J c i).val + 16 * scale c key.2.2 i : ℤ) : Fq) = liftAt V a J v i := by
      rw [liftAt, (hp.range _ v J _ _ i hJ).1]
      push_cast
      rw [ZMod.natCast_zmod_val, lowAt, ← modq_scale, modq]
      ring
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    exact ⟨m, by linarith⟩
  choose m hm using h
  refine ⟨m, hm, ?_⟩
  rw [showAll_run]
  congr 2
  funext i
  have h16 : (16 : ZMod 16) = 0 := by decide
  have hq : (8380417 : ZMod 16) = 1 := by decide
  rw [hm i]
  push_cast
  rw [h16, hq]
  ring

/-- Control: under the plain lift, an admitted challenge and a short key, this value is `-1` where `ψ' + 16 c s₂` reaches `q`, it is 1 where this sum
is negative, and 0 elsewhere. So each wrap shows the sign of `c s₂` at its place. -/
theorem wrap_shows_sign (last : ℕ) (key : Key) (hs : size key.2.2 ≤ 4) (V : Vault (tiny last)) (a : Name) {J : Vec 6 ℕ}
    (hJ : (tiny last).OnGrid J) (υ : High) {c : Chal} (hc : Fit c) :
    (lawWith (Vault.answer key) (showAll a J υ () c) V).map (·.1) = .pure (lowAt key V a J c, fun i =>
      let x := ((lowAt key V a J c i).val : ℤ) + 16 * scale c key.2.2 i
      if (q : ℤ) ≤ x then -1 else if x < 0 then 1 else 0) := by
  obtain ⟨m, hm, e⟩ := dither_shows_wrap (tiny_ok last) key V a hJ υ () c
  rw [e]
  congr 2
  funext i
  have h1 := (tiny_ok last).range (V.cores ((V.tries a).plan.block i)).named () J (V.cores ((V.tries a).plan.block i)).residue
    (V.cores ((V.tries a).plan.block i)).coins i hJ
  have h2 : 0 ≤ liftAt V a J () i ∧ liftAt V a J () i < 8380417 := by simpa [liftAt] using h1.2
  have h3 := abs_le.1 (hc.abs_scale_le hs i)
  have h4 : ((lowAt key V a J c i).val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt (lowAt key V a J c i)
  have h5 := hm i
  simp only [Nat.cast_ofNat] at h5 ⊢
  split_ifs
  · rw [show m i = -1 by omega]; rfl
  · rw [show m i = 1 by omega]; rfl
  · rw [show m i = 0 by omega]; rfl

theorem moved_zero (p : Profile) (i) : p.moved 0 i = 0 := by simp [Profile.moved]
/-- Control: one point outside the window at which the public parts do not fix the dither. Each coefficient of `s₂` is 1, the challenge is the
constant 1, and nothing was drawn, so the residues are zero. The low part is `q - 16`, and `ditherOf` misses the dither at each place. -/
theorem outside_misses (last : ℕ) (a : Rho × Mat) (s₁ : Vec 5 ℤ) (υ : High) :
    (lawWith (Vault.answer (a, s₁, 1)) (showAll 0 0 υ () one) ({} : Vault (tiny last))).map (·.1) = .pure (-16, -1) ∧
      ∀ i, ¬ (tiny last).Inside i ((-16 : Vec 6 Fq) i) := by
  have v : (-16 : Fq).val = 8380401 := by
    have := val_of_int (x := (-16 : Fq)) (m := 8380401) (by
      rw [← sub_eq_zero]; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (-16 - 8380401) q).2 (by norm_num)) (by norm_num) (by norm_num)
    exact_mod_cast this
  have e : lowAt (a, s₁, 1) ({} : Vault (tiny last)) 0 0 one = -16 := by
    funext i; simp [lowAt, scale_one, modq, moved_zero]
  refine ⟨?_, fun i h => ?_⟩
  · rw [wrap_shows_sign last _ (size_le_iff_abs.2 fun i => by simp) _ _ (tiny_grid last) υ fit_one, e]
    congr 2
    funext i
    simp [scale_one, v]
  · simp [Profile.Inside, v] at h
    norm_num at h

end MoulinCores.Witness
