import Glaze.Game.Proof.Line.ScoreColumns
import Glaze.Game.Proof.Figures.FailsGap
import Glaze.Game.Proof.Figures.Derived
/-! # Code for the range and the scores of a cheater -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Scoring
open Common hiding Vec
open Classical Cost Cost.Val JointTest Heavy Spec
open Finset hiding image
open Cost.Leak (fits abs_lt_of abs_div_le ev_pair ev_eq)
open Cost.Short (sized_up asIs_eq)
open Cost.Nilas (lib)
open Data (code)
variable {E : Library} {v : Val} {c c' : Cost.Code} {a b k m m' n : ℕ}

abbrev Coins := Fin 257 → Fin 257 → Fin (2 ^ 26)
def topBy (K a : Ints 257) (cols : Fin 257 → Ints 257) (coins : Coins) : ℤ :=
  (∑ i, K i * ∑ t, (cols t i + (coins i t).val) / 2 ^ 26 * a t + 265720) / 531441
theorem top_made : Cost.Made 1500 fun g => ∀ E (Z : (Ints 257 × Ints 257) × (Fin 257 → Ints 257) × Coins) w,
    both (both small small) (both (table (table (int 1590))) (table (table (sized 28)))) Z w → Ev E w (topBy Z.1.1 Z.1.2 Z.2.1 Z.2.2) (int 1700) g 12000000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := sized _) (by unfold topBy; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shell_lt (j j' : ZMod 32) : shell j j' < 63 := by have := j'.val_lt; unfold shell; split_ifs <;> omega
theorem shell_made : Cost.Made 300 fun g => ∀ E (Z : (ZMod 32 × ZMod 32) × ZMod 32 × ZMod 32) w, both shifts shifts Z w →
    Ev E w (shell (Z.1.1 + Z.2.1) (Z.1.2 + Z.2.2)) (upto 62) g 1000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := sized _) (by unfold shell; infer_instance) (fun _ q => ⟨q.1, Nat.le_of_lt_succ (shell_lt ..)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ends_small {s : ℕ} (h : s < 63) : (lowEnd s).natAbs < 2 ^ 15 ∧ (highEnd s).natAbs < 2 ^ 15 := by
  obtain ⟨a, b⟩ := Qty.Gap.ends_le h
  have d := Prem.endAt_lt h
  have : 0 ≤ lowEnd s := Int.floor_nonneg.2 (by linarith)
  have : lowEnd s ≤ 25600 := Int.floor_le_iff.2 (by push_cast; linarith)
  have : 0 ≤ highEnd s := Int.ceil_nonneg (by linarith)
  have : highEnd s ≤ 25600 := Int.ceil_le.2 (by push_cast; linarith)
  omega
theorem ends_made : Cost.Made 4000 fun g => ∀ E (s : ℕ) w, upto 62 s w → Ev E w (lowEnd s, highEnd s) (both (int 19) (int 19)) g 12000 :=
  ⟨_, fun E s w p => p.1 ▸ (ev_pair ((consts_made (n := 63) fun i h => (ends_small h).1).spec E s (Nat.lt_succ_of_le p.2))
    ((consts_made (n := 63) fun i h => (ends_small h).2).spec E s (Nat.lt_succ_of_le p.2))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def scoreBy (H M r T : ℤ) : ℤ := -H - M * r * T
theorem pair_made : Cost.Made 800 fun g => ∀ E (Z : (ℤ × ℤ) × (ℤ × ℤ) × ℤ) w, both (both (int 44) (int 8)) (both (both (int 19) (int 19)) (int 1700)) Z w →
    Ev E w (Z.2.2, scoreBy Z.1.1 Z.1.2 Z.2.1.1 Z.2.2, scoreBy Z.1.1 Z.1.2 Z.2.1.2 Z.2.2) (both (int 1700) (both (int 1730) (int 1730))) g 140000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := both (sized _) (both (sized _) (sized _))) (by unfold scoreBy; infer_instance)
      (fun _ q => ⟨q.1, sized_le (by decide +kernel) q.2.1, sized_le (by decide +kernel) q.2.2⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem most_made : Cost.Made 1000 fun g => ∀ E (Z : ℤ × ℤ × ℤ) w, both (int 1700) (both (int 1730) (int 1730)) Z w →
    Ev E w (|Z.1| ≤ 21523360, max (1 * Z.2.1) (1 * Z.2.2) + slack, max (-1 * Z.2.1) (-1 * Z.2.2) + slack) (both (sized 2) (both (int 2400) (int 2400))) g 100000 :=
  ⟨_, fun E Z w p => by
    have : Has _ Z w := ⟨p⟩
    have h := (inferInstance : Ev E w (|Z.1| ≤ 21523360, (if Z.2.1 < Z.2.2 then Z.2.2 else Z.2.1) + 2141450960, (if Z.2.1 < Z.2.2 then -Z.2.1 else -Z.2.2) + 2141450960)
      (both (sized _) (both (sized _) (sized _))) _ _)
    refine (ev_eq h ?_).mono (fun _ q => ⟨q.1, sized_le (by decide +kernel) q.2.1, sized_le (by decide +kernel) q.2.2⟩) (by decide +kernel)
    unfold slack; congr 3 <;> split_ifs <;> omega, Sized.out.trans (by decide +kernel)⟩
theorem row_small : ∀ ρ ∈ rows, (Qty.halfAt ρ Qty.lnLo).natAbs < 2 ^ 40 ∧ (ρ.m₀ : ℤ).natAbs < 2 ^ 4 := by decide +kernel
theorem _root_.Glaze.Game.Line.scoreCode (V : VectorCode) (S : SlopeCode) : ScoreCode := fun ρ hρ => by
  have S : Cost.Made (2 ^ 14) _ := S ρ hρ
  have H := const_made (z := ρ.half) (k := 40) (Qty.half_eq hρ ▸ (row_small ρ hρ).1)
  have M := const_made (row_small ρ hρ).2
  apply Exists.intro
  refine ⟨fun E c x ω w fit sm p => ?_, ?_⟩
  · have C : Ev E w c chal (.comp .fst .fst) 3 := ⟨_, _, rfl, p.1.1, le_rfl⟩
    have X : Ev E w x entry (.comp .snd .fst) 3 := ⟨_, _, rfl, p.1.2, le_rfl⟩
    have A : Ev E w x.a small (.comp .snd (.comp .fst (.comp .snd .fst))) 7 := ⟨_, _, rfl, p.1.2.1.2, le_rfl⟩
    have J : Ev E w (x.j, x.j') shifts (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.1.2.2, le_rfl⟩
    have W : Ev (α := Fin 257 → Fin 129 → Words) E w ω.word (table pairs) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, p.2.1.1, le_rfl⟩
    have O : Ev E w ω.coins (table (table (sized 28))) (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, p.2.1.2, le_rfl⟩
    have J' : Ev E w (ω.shift, ω.shift') shifts (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    have K : Ev E w (keyOf ρ c x) small _ _ := ((ev_pair (ev_pair C (ev_num 0 8)) X).comp fun u q => S.spec E c 0 x u fit sm (Nat.zero_le _) q).comp
      fun u q => (⟨_, _, rfl, q.1, le_rfl⟩ : Ev E u _ _ .fst 1)
    have T : Ev E w (x.top ρ ω c) (int 1700) _ _ := (ev_pair (ev_pair K A) (ev_pair (W.comp ((columns_made V).spec E _)) O)).comp (top_made.spec E ((_, _), _, _))
    have R : Ev E w (lowEnd (x.shell ω), highEnd (x.shell ω)) _ _ _ := ((ev_pair J J').comp (shell_made.spec E ((_, _), _, _))).comp (ends_made.spec E _)
    refine (ev_eq (((ev_pair (ev_pair (H.spec E w) (M.spec E w)) (ev_pair R T)).comp (pair_made.spec E ((_, _), (_, _), _))).comp (most_made.spec E (_, _, _))) ?_).le
      (by decide +kernel)
    exact Prod.ext (propext ⟨fun h => ⟨sm.1, sm.2.1, sm.2.2.1, sm.2.2.2, h⟩, fun h => h.2.2.2.2⟩) rfl
  · exact Sized.out.trans (by decide +kernel)
end Glaze.Game.Line.Scoring
