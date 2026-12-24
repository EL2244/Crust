import MoulinTables.Witness.Engine.Opened
import SeedEngine.Specified.Witness.PassesDealt
import SeedEngine.Specified.Witness.PassesFresh

/-! # An honest batch on a build -/
noncomputable section
namespace MoulinTables.Opened.Witness
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness
open scoped ENNReal
variable {G : Setting} [G.Chosen]

/-- The set-up on the terms `τ`, the admissions of all honest holders, and the batch of the plan `u`, where each party gets the reply as its string. After a deal, corrupt
targets run honest code on the keys that it shows. -/
def wholeRun {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} (T : Setup.Setting.Serves G S.short P) (X : G.Profile) (u : G.Plan) (τ : P.Terms) (run : P.H → P.Id)
    (z : G.H → P.Dg → Y.Beside) (f : P.Dg → S.short.Fn) : (O : Origin P) → Joint S P O.Post O.Ans (Outcome G)
  | .kem _ D => freshRun T X u (fun _ r m => u.write r (u.prog.keep r m)) D τ run (D.enc (D.gen (Classical.arbitrary _)).1 (Classical.arbitrary _)).1 z
  | .dealer D => dealtRun T X f u (fun _ r m => u.write r (u.prog.keep r m)) D τ run z
/-- The chance that all honest targets pass with outputs of the program on some streams, under the function `f`. -/
def passing (V : Build G) (X : G.Profile) (u : G.Plan) (τ : V.P.Terms) (run : V.P.H → V.P.Id) (f : V.P.Dg → V.S.short.Fn) : ℝ :=
  V.O.real (above V.T X V.I f (Done u <$> wholeRun V.T X u τ run V.beside f V.O))
theorem build_passes (V : Build G) {X : G.Profile} {u : G.Plan} {N : G.Matching} (ok : G.Ok) (ok' : V.P.Ok) (good : u.prog.Good N X) (fits : u.Fits X)
    (no : ∀ t a, ¬ u.Refused t a) (tight : ∀ x, u.prog.target x = none) (plain : V.I = ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩) {η : ℝ} (hη : Suffices X η)
    {τ run} (fit : V.T.fits τ) (inj : Injective run) (hon : onKem V.O → G.corrupt = ∅) {δ : ℝ} (pos : 0 ≤ δ)
    (small : u.calls * (u.prog.nodeChance + .ofReal η) ≤ .ofReal δ) (f) : 1 - δ - loss V.O ≤ passing V X u τ run f := by
  obtain ⟨Y, S, P, T, I, z, O⟩ := V
  cases plain
  have w : Wraps u (fun _ r m => u.write r (u.prog.keep r m)) ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ := fun j r m _ _ _ _ =>
    ⟨fun _ _ => rfl, List.nodup_nil, fun y => iff_of_false List.not_mem_nil fun h => nomatch (tight _).symm.trans h.2.1⟩
  cases O with
  | kem W D => exact le_of_eq_of_le (by simp only [loss]; ring) (fresh_passes T f D _ (hon rfl) ok' ok good fits no w hη fit inj.injOn z pos small)
  | dealer D => exact le_of_eq_of_le (sub_zero _) (dealt_passes T f D ok good fits no w hη fit inj.injOn z pos small)
/-- At most `2^30` calls, each with a chance of `390/2^256` for a node and `2^-300` for a short stream, cost under `2^-217`. -/
theorem small_enough {c : ℕ} {a : ℝ≥0∞} (hc : c ≤ 2 ^ 30) (ha : a ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞))) :
    c * (a + .ofReal (1 / 2 ^ 300)) ≤ .ofReal (1 / 2 ^ 217) := by
  have e : (26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) : ℝ≥0∞) = .ofReal (26 * (15 / 2 ^ 256)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), Nat.cast_pow]; simp only [ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  calc (c : ℝ≥0∞) * (a + .ofReal (1 / 2 ^ 300)) ≤ ENNReal.ofReal (2 ^ 30) * (.ofReal (26 * (15 / 2 ^ 256)) + .ofReal (1 / 2 ^ 300)) := by
        gcongr
        · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; exact_mod_cast hc
        · exact e ▸ ha
    _ ≤ ENNReal.ofReal (1 / 2 ^ 217) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        set_option exponentiation.threshold 300 in exact ENNReal.ofReal_le_ofReal (by norm_num)
omit [G.Chosen] in
theorem calls_le (u : G.Plan) (h : Fintype.card G.H ≤ 25) (l : Nat.card ((s : G.S) × G.Las s) ≤ 2 ^ 20) (p : Fintype.card G.Place ≤ 34000000) (d : G.deep = 0)
    (r : u.prog.depth ≤ 72) (t : u.prog.tail = 0) (b : ∀ c, (u.prog.blocks c).length ≤ 13) : u.calls ≤ 2 ^ 30 := by
  rw [Nat.card_eq_fintype_card] at l
  have : u.prog.height ≤ 13 := Finset.sup_le fun c _ => b c
  have last : u.prog.last + 1 ≤ 87 := by unfold Program.last Program.closing Program.span; split_ifs <;> omega
  have e : parts G.deep = 0 := by rw [d]; rfl
  have x := Nat.mul_le_mul h (Nat.add_le_add_left p 4)
  have y := Nat.mul_le_mul last (Nat.mul_le_mul_right 2 (Nat.add_le_add_right h 1))
  simp only [Plan.calls, e, mul_zero, add_zero]
  omega

end MoulinTables.Opened.Witness
