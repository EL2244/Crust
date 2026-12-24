import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Programs.AnsTie
import MoulinMajority.Counted.Proof.Programs.ByteRep
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Counted.Programs.Code
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
variable {E : Library}

theorem sum_eq (ω : Omega) : Ans.sumOf ω = ∑ i : Fin 12, (ω i).val * 2 ^ (44 * i.val) := by
  rw [Ans.sumOf, Finset.sum_range]; exact sum_congr rfl fun i _ => by rw [nth, dif_pos i.isLt]
theorem sum_made : Made 200 fun c => ∀ (E : Library) (ω : Omega) w, sized 600 ω w → Ev E w (Ans.sumOf ω) (sized 600) c (2 ^ 16) := by
  apply Exists.intro; refine ⟨fun E ω w h => ?_, ?_⟩
  · have : Has _ ω w := ⟨h⟩
    rw [sum_eq]
    have e (i : Held (sized (wd 12) : Cost.Rep (Fin 12))) := Ev.shl (E := E) (v := pair w i.w) (x := (ω i.a).val) (y := 44 * i.a.val) (d := 484)
      inferInstance inferInstance (by have := i.a.isLt; omega)
    exact Ev.mono inferInstance (fun _ p => ⟨p.1, p.2.trans (by decide +kernel)⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem tie_made : Made 1000 fun c => ∀ (E : Library) (rid : Dig) (ω : Omega) (l : Fin 21) t u w x, sized 514 rid u → sized 600 ω w →
    sized 6 l x → Ev E (pair (pair t (pair u w)) x) (tieBytes rid ω l) (sized 1400) c (2 ^ 18) := by
  apply Exists.intro; refine ⟨fun E rid ω l t u w x h h' h'' => ?_, ?_⟩
  · have : Has _ rid u := ⟨h⟩
    have : Has _ ω w := ⟨h'⟩
    have : Has (sized 6) l.val x := ⟨h''⟩
    have := (inferInstance : Ev E (pair (pair t (pair u w)) x) ω (sized 600) _ _).comp fun y => sum_made.spec E ω y
    rw [Ans.tie_eq]
    exact Ev.mono inferInstance (fun _ p => ⟨p.1, p.2.trans (by decide +kernel)⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem size_tie (rid ω l) : (code (tieBytes rid ω l)).size = 1122 := by
  change (Cost.pack _).size + 1 = _
  rw [size_pack, Ans.tie_eq]; simp [Byte.le_length]
theorem coded_bytes {n b : ℕ} {f : Fin n → Fin 256} {w : Val} (h : w = code f) (e : 8 * n + 2 ≤ b) : sized b f w :=
  ⟨h, h ▸ (Small.out f).trans e⟩
theorem size_omega (ω : Omega) : (code ω).size ≤ 600 := (Small.out ω).trans (by decide +kernel)
theorem size_weights (a : Weights) : (code a).size ≤ 2 ^ 18 := by
  have := (code_of_many (many_code (l := List.ofFn a) (r := sized 10242) fun x _ => ⟨rfl, Small.out (α := Fin (5 * 256) → Fin 256) x⟩)).2
  rw [List.length_ofFn] at this
  exact this.trans (by norm_num)
abbrev stemCode : Code := .pair (.num 2) (.pair (.num 0) (.pair (word (label "tie")) tie_made.code))
variable [Flips E] {g : ℕ} (ht : ∀ z, E.toll (.inr z) ≤ g)
include ht
omit ht
omit [Flips E] in
theorem chosen {Q α : Type} {R : Q → Type} {J : Port Q R} {v : Val} {p : Prog Q R α} {r : Cost.Rep α} {c : Code} {cs : List Code} {n f : ℕ} (k : ℕ)
    (h : v.fst = num k) (hc : cs[k]? = some c) (H : Cost.Ex E 0 J v p r c n) (e : n + 80 ≤ f) (hk : k ≤ 2 := by decide) :
    Sim 0 J (fun a (y : Val × ℕ) g => r a y.1 ∧ y.2 + g + 16 ≤ f) p (run E (Cost.pick .fst cs 0) v) :=
  (Ex.pick (tag := .fst) (m := 1) (congrArg (fun u => (pure (u, 1) : Cost.Run _)) h) hc H).out.mono fun _ _ _ q => ⟨q.1, by
    have : k.size ≤ 2 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul (show k + 1 ≤ 3 by omega) (show 1 + 3 * k.size + 6 ≤ 13 by omega)
    have := q.2; omega⟩
end MoulinMajority.Counted.Programs.Code
