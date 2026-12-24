import Moulin.Counted.MathPad
import Moulin.Counted.PhiKept
import MoulinMajority.Counted.Proof.Programs.Port
open Cost Moulin Moulin.Proof Moulin.Proof.Box
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}
variable {π : ℕ}

def runParts (x : Box.Run) := (x.rid, x.D, x.ω, x.Xi)
abbrev runShape : _root_.Cost.Rep (Dig × Vec 5 ℤ × Option Omega × Option (Fin 21 → ℤ)) := _root_.Cost.both dig' (_root_.Cost.both any (_root_.Cost.both (maybe (table fp)) (maybe any)))
abbrev aRun : _root_.Cost.Rep Box.Run := via' runParts runShape
section
variable {x : Box.Run} {ρ}
instance evRun [h : Ev E v x (via' runParts ρ) c m] : Ev E v (runParts x) ρ c m := h.as fun _ => id
instance evRunMk {x₁ x₂ x₃ x₄ r} [h : Ev E v (x₁, x₃, x₄) r c m] [s : _root_.Cost.Sub r (_root_.Cost.both dig' (_root_.Cost.both (maybe (table fp)) (maybe any)))] :
    Ev E v (⟨x₁, x₂, x₃, x₄⟩ : Box.Run) aRun (.comp (.pair .fst (.pair (.num 0) .snd)) c) (m + 5 + 1) :=
  h.comp fun w g => ⟨_, _, rfl, ⟨(s.out _ _ g).1, trivial, (s.out _ _ g).2⟩, le_rfl⟩
instance evRunRid {r} [h : Ev E v (runParts x).1 r c m] : Ev E v x.rid r c m := h
instance evRunOmega {r} [h : Ev E v (runParts x).2.2.1 r c m] : Ev E v x.ω r c m := h
instance evRunXi {r} [h : Ev E v (runParts x).2.2.2 r c m] : Ev E v x.Xi r c m := h
end
def runs : _root_.Cost.Rep (List (ℕ × Box.Run)) := fun l w => ∃ o : Option Box.Run, l = (o.map (0, ·)).toList ∧ maybe aRun o w
instance evNoRuns : Ev E v ([] : List (ℕ × Box.Run)) runs (.num 0) 1 := ⟨_, _, rfl, ⟨none, rfl, rfl⟩, le_rfl⟩
instance evRunZero {l : List (ℕ × Box.Run)} [h : Ev E v l runs c m] : Ev E v (l.lookup 0) (maybe aRun) c m :=
  h.as (by rintro _ ⟨_ | x, rfl, g⟩ <;> exact g)
theorem ev_oneRun {x : Box.Run} (h : Ev E v x aRun c m) : Ev E v [(0, x)] runs (.pair (.num 1) c) (m + 3) :=
  (inferInstance : Ev E v (some x) (maybe aRun) _ _).as fun _ g => ⟨some x, rfl, g⟩
theorem runs_nil {l w} (h : runs l w) (e : l.lookup 0 = none) : l = [] := by
  obtain ⟨_ | x, rfl, -⟩ := h
  exacts [rfl, by simp at e]
theorem runs_one {l w x} (h : runs l w) (e : l.lookup 0 = some x) : l = [(0, x)] := by
  obtain ⟨_ | y, rfl, -⟩ := h <;> simp_all

theorem horner (P : ℕ) (g : Fin 12 → ℕ) : ∑ j : Fin 10, g (j.castLE (by decide)) * P ^ j.val =
    g 0 + P * (g 1 + P * (g 2 + P * (g 3 + P * (g 4 + P * (g 5 + P * (g 6 + P * (g 7 + P * (g 8 + P * g 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp; ring
theorem rhoOf_made : Made (2 ^ 11) fun c => ∀ E (ω : Omega) w, table fp ω w → Ev E w (rhoOf ω) bytes32 c (2 ^ 20) := by
  apply Exists.intro
  refine ⟨fun E ω w p => ?_, ?_⟩
  · have : Has _ ω w := ⟨p⟩
    have h₁ : Ev E w ((ω 0).val + Moulin.P * ((ω 1).val + Moulin.P * ((ω 2).val + Moulin.P * ((ω 3).val + Moulin.P * ((ω 4).val + Moulin.P * ((ω 5).val +
      Moulin.P * ((ω 6).val + Moulin.P * ((ω 7).val + Moulin.P * ((ω 8).val + Moulin.P * (ω 9).val))))))))) (sized _) _ _ := inferInstance
    have h := h₁.once (f := fun z (i : Fin 32) => Fin.ofNat 256 (z / 256 ^ i.val)) (r' := sized _) fun _ => inferInstance
    rw [← horner Moulin.P fun j => (ω j).val] at h
    exact Ev.le h (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evRhoOf {ω ρ} [h : Ev E v ω ρ c m] [s : _root_.Cost.Sub ρ (table fp)] :
    Ev E v (rhoOf ω) bytes32 (.comp rhoOf_made.code c) (m + 2 ^ 20 + 1) := h.useAs' s (rhoOf_made.spec E ω)

theorem wides_made (n : ℕ) (hn : n ≤ 1280) : Made 64 fun c => ∀ (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) w,
    _root_.Cost.Ex E δ J w (sample (each n fun _ => gauss sW)) (table (sized 64)) c (n * (π + 128) + 64) := by
  have : Fixed n := ⟨⟩
  have z : n.size ≤ 11 := Nat.size_le.2 (by omega)
  refine ⟨_, fun E δ π G Q R J w => ((Ex.each (k := n) (f := fun _ => sample (gauss sW)) (r' := sized 64) (s := fun _ => sized 64) (h := fun i => (G.wide Q R J).after (v := pair w i.w)
    (c' := .pair (.num 0) (.pair (.num 0) (.num 0))) rfl)).alike (alike_each _ _)).mono (fun _ _ => id) ?_, Sized.out.trans ?_⟩
  · simp only [wd_eq, Nat.size_zero]; generalize n.size = s at z; nlinarith
  · simp only [sz, show Nat.size 4 = 3 by decide +kernel]; omega
instance (priority := 1100) exWides5 [Gauss E δ π] : _root_.Cost.Ex E δ J v (sample (each (5 * 256) fun _ => gauss sW)) (table (sized 64))
    (wides_made (5 * 256) le_rfl).code (1280 * π + 2 ^ 18) := ((wides_made _ le_rfl).spec E δ π Q R J v).mono (fun _ _ => id) (by omega)
instance (priority := 1100) exWides21 [Gauss E δ π] : _root_.Cost.Ex E δ J v (sample (each 21 fun _ => gauss sW)) (table (sized 64))
    (wides_made 21 (by decide)).code (21 * π + 2 ^ 12) := ((wides_made _ (by decide)).spec E δ π Q R J v).mono (fun _ _ => id) (by omega)
theorem omega_made : Made (2 ^ 8) fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    _root_.Cost.Ex E δ J w (sample (unif Omega)) (table fp) c (2 ^ 12) :=
  ⟨_, fun E _ δ Q R J w => Ex.mono (r := table (sized (wd Moulin.P))) inferInstance (fun _ _ => Sub.out _ _) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) exOmega [Dice E] {_ : Fintype Omega} {_ : Nonempty Omega} :
    _root_.Cost.Ex E δ J v (sample (unif Omega)) (table fp) omega_made.code (2 ^ 12) := by convert omega_made.spec E δ Q R J v
theorem quotient_made : Made (2 ^ 8) fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    _root_.Cost.Ex E δ J w (sample (unif Proof.Quotient)) (table (sized (wd (2 ^ 20)))) c (2 ^ 18) :=
  ⟨_, fun E _ δ Q R J w => Ex.mono inferInstance (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) exQuotient [Dice E] {_ : Fintype Proof.Quotient} {_ : Nonempty Proof.Quotient} :
    _root_.Cost.Ex E δ J v (sample (unif Proof.Quotient)) (table (sized (wd (2 ^ 20)))) quotient_made.code (2 ^ 18) := by
  convert quotient_made.spec E δ Q R J v

theorem size_four (i : Fin 4) : (code i).size ≤ 4 := (Small.out i).trans (by decide +kernel)
theorem useCall_size {u w} (h : useCall b u w) : w.size ≤ b + 2 ^ 22 + 2 ^ 10 := by
  have : Nat.size 2 = 2 ∧ Nat.size 3 = 2 := by decide +kernel
  cases u with
  | block no a => obtain ⟨x, y, rfl, h1, h2⟩ := h; have := h1.2; have := h2.2; (conv_lhs => simp [tuple, Val.size]); omega
  | commit no i m W =>
    obtain ⟨x, y, z, rfl, h1, h2, h3⟩ := h; have := h1.2; have := h2.2; have := h3.2; have := size_four i
    (conv_lhs => simp [tuple, Val.size]); omega
  | test no i k => obtain ⟨x, y, rfl, h1, h2⟩ := h; have := h1.2; have := h2.2; have := size_four i; (conv_lhs => simp [tuple, Val.size]); omega
  | release no i => obtain ⟨x, rfl, h1⟩ := h; have := h1.2; have := size_four i; (conv_lhs => simp [tuple, Val.size]); omega
theorem stepCall_size {x w} (h : stepCall b x w) : w.size ≤ b + 2 ^ 23 := by
  have : Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 := by decide +kernel
  cases x with
  | mask j rid =>
    obtain ⟨rfl, rfl⟩ := h; have := Small.out (α := Dig) rid
    change (pair (num 0) (pair (num 0) (code rid))).size ≤ _; simp only [Val.size, Nat.size_zero]; omega
  | seed j => obtain ⟨rfl, rfl⟩ := h; exact le_add_left (by decide +kernel)
  | sums j => obtain ⟨rfl, rfl⟩ := h; exact le_add_left (by decide +kernel)
  | publish => obtain rfl := h; exact le_add_left (by decide +kernel)
  | use u =>
    obtain ⟨h1, h2⟩ := h
    have := useCall_size h2
    cases w with
    | num n => cases h1
    | pair s t => obtain rfl : s = num 4 := h1; simp only [Val.size, Val.snd] at *; omega
end MoulinMajority.Counted.Programs.Box
