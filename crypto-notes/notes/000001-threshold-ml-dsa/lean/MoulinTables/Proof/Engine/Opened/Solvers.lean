import MoulinTables.Statement.Engine.Solvers
import MoulinTables.Proof.Engine.Opened.Whole
import MoulinTables.Proof.Engine.Specified.Counts
import MoulinTables.Proof.Two.Engine.Specified.Counts
import SeedEngine.Setup.Main
import SeedEngine.Specified.Main

/-! # The solvers of the set-up -/
noncomputable section
namespace MoulinTables
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Look reorder unhedged Wire Hedging Derive)
namespace Opened

theorem calls_reorder {P : Setup.Setting} {W : P.Wiring} (D : Hedging W) {A : Prog ((Wire W ⊕ Derive D) ⊕ P.Look) (Two (Two Wire.Ans (Derive.Ans D)) Look.Ans) Prop}
    (o : Wire W ⊕ P.Look → Bool) {n} (h : A.Calls (fun | .inl (.inl c) => o (.inl c) | .inl (.inr _) => false | .inr c => o (.inr c)) n) :
    (unhedged D (A.via (reorder D))).Calls o n := by
  refine Setup.unhedgedCalls _ _ D _ o n ((one_mul n) ▸ Prog.Calls.via (k := 1) ?_ h)
  rintro ((c | z) | c)
  exacts [(Prog.Calls.call (R := Two (Two Wire.Ans Look.Ans) (Derive.Ans D)) (Sum.inl (Sum.inl c))).mono (by simp),
    Prog.Calls.call_zero (R := Two (Two Wire.Ans Look.Ans) (Derive.Ans D)) (x := Sum.inr z) rfl _,
    (Prog.Calls.call (R := Two (Two Wire.Ans Look.Ans) (Derive.Ans D)) (Sum.inl (Sum.inr c))).mono (by simp)]

theorem Origin.counted {P : Setup.Setting} (O : Origin P) (B : Prog (O.Post ⊕ P.Look) (Two O.Ans Look.Ans) Prop) {t r σ : ℕ}
    (few : ∀ τ j, #{U | j ∈ P.members τ U} ≤ σ) (a : B.Calls (Sum.elim O.sends fun _ => false) t)
    (b : B.Calls (fun | .inr (.read ..) => true | _ => false) r) : O.Counted B t r σ := by
  cases O with
  | kem W D =>
    have w := Setup.wiredCalls P W (unhedged D (B.via (reorder D))) t r (calls_reorder D _ (a.of_le ?_)) (calls_reorder D _ (b.of_le ?_))
    · exact ⟨w.1, fun n out => Setup.solverCalls P _ _ W.F n t r σ out _ few w.2.1 w.2.2, w.2.1, w.2.2⟩
    · rintro ((c | _) | _) h <;> first | exact h | (cases c <;> exact h)
    · rintro ((_ | _) | (_ | _)) h <;> exact h
  | dealer D => exact ⟨fun n => Specified.dealtCalls P D B n, fun n => Setup.dealerCalls P _ id D.F _ _ _ _ B n r (b.of_le (by rintro (_ | (_ | _)) h <;> exact h))⟩
theorem solverCalls : SolverCalls := fun G _ V X A m t q σ few reads sends looks f =>
  have a := Specified.aboveCalls G V.Y V.S V.P V.T X V.I f _ _ _ (A.at f) V.O.sends t m q
    (calls_at _ (sends.of_le (by rintro (((_ | _) | _) | _) h <;> exact h)) f) (calls_at _ reads f)
    (calls_at _ (looks.of_le (by rintro (((_ | (_ | _)) | _) | _) h <;> exact h)) f)
  V.O.counted _ few a.1 (a.2.of_le (by rintro (_ | (_ | _)) h <;> exact h))

theorem overF_mono {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {f g : (P.Dg → S.short.Fn) → ℝ} (h : ∀ F, f F ≤ g F) :
    overF S P f ≤ overF S P g := div_le_div_of_nonneg_right (sum_le_sum fun F _ => h F) (Nat.cast_nonneg _)
set_option exponentiation.threshold 600 in
theorem setupFigures : SetupFigures := by
  rintro G _ ⟨Y, S, P, T, I, beside, O⟩ X A d e hK hD hI hH sized
  refine (overF_mono fun f => ?_).trans_eq ((overF_add ..).trans (congrArg _ (overF_const _)))
  cases O with
  | kem W D =>
    obtain ⟨fresh, fail, hd, he⟩ := sized
    have a := (Setup.atSize P W (unhedged D ((above T X I f (A.at f)).via (reorder D))) d hK hD hI hH fail hd).le
    have i : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hI
    have j : (e : ℝ) ≤ 2 ^ 128 := by exact_mod_cast he
    have b : ((e : ℝ) + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh ≤ 1 / 2 ^ 125 := by
      rw [fresh, Nat.cast_pow, Nat.cast_ofNat]
      calc _ ≤ ((2 : ℝ) ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
        _ ≤ _ := by norm_num
    have c : (1 : ℝ) / 2 ^ 125 + 1 / 2 ^ 125 = 1 / 2 ^ 124 := by norm_num
    simp only [Origin.terms, Origin.solvers, Origin.rest]
    linarith
  | dealer D =>
    obtain ⟨fresh, hd, he⟩ := sized
    have i : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
    have j : (e : ℝ) ≤ 2 ^ 128 := by exact_mod_cast he
    simp only [Origin.terms, Origin.solvers, Origin.rest, dealtCost]
    rw [fresh, hD, Nat.cast_pow, Nat.cast_ofNat]
    refine add_le_add le_rfl ?_
    calc _ ≤ (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 := by gcongr
      _ ≤ _ := by norm_num
end Opened

theorem Run.solversOnKeys : Run.SolversOnKeys := fun p F C C' X V N ν P c t q σ few h sends looks => by
  rw [Run.Frame.onKeysShown, ← Run.play_with]
  letI := Run.drawsBy ν
  exact Opened.solverCalls _ V _ _ _ t q σ few (Run.Carry.tallied N h).1.2.2
    (Run.Carry.calls_keys N sends (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ e => nomatch e) (fun _ _ e => nomatch e) fun _ e => e)
    (Run.Carry.calls_keys N looks (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ e => nomatch e) (fun _ _ e => nomatch e) fun _ e => e)
theorem Two.Run.solversOnKeys : Two.Run.SolversOnKeys := fun p F C C' X V N ν P c t q σ few h sends looks => by
  rw [Two.Run.Frame.onKeysShown, ← Two.Run.play_with]
  letI := Two.Run.drawsBy ν
  exact Opened.solverCalls _ V _ _ _ t q σ few (Two.Run.Carry.tallied N h).1.2.2
    (Two.Run.Carry.calls_keys N sends (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ e => nomatch e) (fun _ _ e => nomatch e) fun _ e => e)
    (Two.Run.Carry.calls_keys N looks (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ e => nomatch e) (fun _ _ e => nomatch e) fun _ e => e)

end MoulinTables
