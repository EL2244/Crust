import MoulinMajority.Adaptive.Counted.Proof.DeltaPlainWalk
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheck
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyFlow
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyMake
import MoulinMajority.Adaptive.Proof.SolveCheck
/-! # The last three values of the check, at given kept values and plain values 0 -/
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Plain
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {m m' n β : ℕ}

def onKept (U : Vals) (b : Bool) : Vals := if b then U else 0
def mapped (t : Task G) (r : Broadcast G) (U : Vals) : Program Fp (Outputs Fp) :=
  if t.attempts = 0 then keygenProgram t.row (fun n => (U n).1) 0 else batchProgram t.row (fun n => (U n).1) 0 t.attempts (candidateOf t r)
abbrev inputs : _root_.Cost.Rep (Row × (ℕ → Fp) × (ℕ → Fp) × ℕ × (ℕ → ℕ)) :=
  _root_.Cost.both row (_root_.Cost.both (table fp) (_root_.Cost.both (table fp) (_root_.Cost.both (upto 32) (table (sized 8)))))
theorem ask_made : Made (2 ^ 21 + 200) fun g => ∀ (G : Setup) E (t : Task G) r (U : Vals) wa, inputs (t.row, fun n => (U n).1, 0, t.attempts, candidateOf t r) wa →
    ∀ R n wR, replies R wR → n ≤ 64 → Ev E (pair wa (pair wR (num n))) (reach R n 0 (mapped t r U)) (ahead outs) g (11 * 2 ^ 35 + 100) :=
  ⟨_, fun G E t r U wa h R n wR p l => (Ev.branch (p := t.attempts ≠ 0) (ev_at' (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 h.2.2.2.1)
    (fun _ e => by simp [e.1]) (fun e => by rw [mapped, if_neg e]; exact batching_made.spec E _ _ _ _ _ R n _ ⟨h, p, rfl, l⟩) fun e => by
      rw [mapped, if_pos (not_not.1 e)]
      exact (ev_pair (ev_pair (ev_at' (.comp .fst .fst) 3 h.1) (ev_pair (ev_at' (.comp .fst (.comp .snd .fst)) 5 h.2.1) Ev.blank))
        (ev_snd (w := pair wR (num n)) (x := (R, n)) (r := _root_.Cost.both replies (upto 64)) ⟨p, rfl, l⟩)).comp (making_made.spec E _ _ _ R n)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
variable {t : Task G} {g : Got G} {γ : List (Got G)} {y : Goal G} {U : Vals}
abbrev Ends (t : Task G) (g : Got G) (γ : List (Got G)) (y : Goal G) : Prop :=
  Adaptive.reach (t.plan.program (signsOf g.1.sum) (candidateOf t g.1)) t.plan.start (squares t.plan g.1) γ = some (.inl y)
theorem first_stands (h : view t w) (hk : t.slots = 0) (e : Ends t g γ y) : Stands (onKept U) (mapped t g.1 U) y 13
    ⟨t.plan.program (signsOf g.1.sum) (candidateOf t g.1), t.plan.start, squares t.plan g.1, γ⟩ (fun _ _ => 0) 0 := by
  have f := planned G h.fair.ok t h.ok hk
  have := f.counts; have := h.kept.2; have := h.masks.2
  refine ⟨le_rfl, ?_, deep_run .., ⟨_, _, _, _, _, fun b => ?_, f.within g.1.sum g.1, ?_⟩, e⟩
  · let L : Affine →ₗ[Fp] Fp := ⟨⟨valued (onKept U), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have nat := natural _ _ L rfl t.row (cell true) (signsOf g.1.sum) t.attempts (candidateOf t g.1)
    rw [show L ∘ cell true = fun n => (U n).1 from rfl, show L ∘ signsOf g.1.sum = 0 from funext fun _ => mul_zero _,
      show ⇑L = valued (onKept U) from rfl] at nat
    have := (tries_cases h.ok).2.2
    rw [reach_zero, mapped]
    rcases t with _ | ⟨S, key, K, _, _⟩ | _
    · simp only [Task.plan, Task.attempts, if_true]; exact nat.2
    · rw [if_neg fun q => this.1 q _ _ _ rfl]; simp only [Task.plan]; exact nat.1
    · simp only [Task.plan, Task.attempts, if_true]; exact nat.2
  · cases b <;> simp <;> omega
  · simp [squares]; omega
theorem seen_made : Made (2 ^ 22) fun c => ∀ (G : Setup) E β (t : Task G) g γ (y : Goal G) U u₁ u₂ u₃, view t u₁ → many (got β) 44 (g :: γ) u₂ → vals U u₃ →
    t.slots = 0 → Ends t g γ y → Ev E (pair (pair u₁ u₂) u₃) (y.2.1.map (evalShown (valued (onKept U))), y.2.2)
      (_root_.Cost.both (many shownAs (2 ^ 22)) (many (got β) 44)) c (5 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β t g γ y U u₁ u₂ u₃ h₁ h₂ h₃ hk e => ?_, ?_⟩
  · obtain ⟨wg, wγ, rfl, hg, hγ⟩ := h₂.split
    have : Has view t u₁ := ⟨h₁⟩
    have := ev_at' (E := E) (v := pair (pair u₁ (pair wg wγ)) u₃) (.comp .fst (.comp .fst (.comp .snd .fst))) 7 hg.1
    have : Has vals U u₃ := ⟨h₃⟩
    have a1 := ev_pair (seek E (pair (pair u₁ (pair wg wγ)) u₃) t.row) (ev_pair (call1 (f := fun z : Vals => fun n => (z n).1) (kept_made.spec E) (seek E _ U))
      (ev_pair (Ev.blank (r := table fp) (x := (0 : ℕ → Fp))) (ev_pair (seek E _ t.attempts) (seekAs E _ (candidateOf t g.1) (table (sized 8))))))
    have a2 := fun wa => seekAs E (pair (pair (pair u₁ (pair wg wγ)) u₃) wa) (t.plan.signs, t.plan.firstKeptMask) (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)))
    have a3 := fun wa => (ev_pair (seek E (pair (pair (pair u₁ (pair wg wγ)) u₃) wa) t.plan.signs) (ev_pair ev_vals0 (seek E _ g.1.sum).inRound)).once
      (f := fun z => (List.range z.1).map fun n => (([((z.2.1 n).1, (z.2.1 n).1)], (0 : Fp)), (z.2.2 n).1)) (squares_made.spec E)
    refine (a1.keep fun wa p => (((((ev_at' (y := ()) (p := fun _ s => s = pair (pair (pair (pair (num 0) u₃) wa) (num 0)) (num 0))
      (.pair (.pair (.pair (.pair (.num 0) (.comp .snd .fst)) .snd) (.num 0)) (.num 0)) 11 rfl).two (a2 wa)).two (a3 wa)).two
      (ev_at' (.comp .snd (.comp .snd (.comp .fst .fst))) 7 hγ)).as (e' := ()) (r' := fun _ => walking (onKept U) (mapped t g.1 U) y β wa 13) ?_).comp
        fun _ => walks (ask_made.spec G E t g.1 U wa p)).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, p₁⟩, p₂⟩, p₃⟩
    refine ⟨_, _, 0, _, _, _, _, _, rfl, ⟨vals_zero, h₃, rfl⟩, fun _ _ => ?_, p₁, ?_, p₃, first_stands h₁ hk e⟩
    · rw [get_zero, get_zero]; exact Blank.out
    · rw [squares, List.map_map]; exact p₂
  · exact Sized.out.trans (by decide +kernel)
theorem weighed_made : Made 5000 fun g => ∀ E (a : Affine → Fp) (r : Kp) (l : List OpenedRelation) u₁ u₂, four r u₁ →
    many shownAs (2 ^ 22) (l.map (evalShown a)) u₂ → products l ≤ 2 ^ 22 → Ev E (pair u₁ u₂) (combined a r l) pairing g (86 * 2 ^ 35) := by
  apply Exists.intro; refine ⟨fun E a r l u₁ u₂ p q e => ?_, ?_⟩
  · have h1 := fun z : Held (_root_.Cost.both (many (_root_.Cost.both four four) (2 ^ 22)) four) =>
      ((seek E z.w z.a.1.reverse).comp fun u h => tabulate_made.spec _ E _ 0 _ u h).two (seek E z.w z.a.2)
    exact ((flat_made.spec E r _ u₁ u₂ ⟨p⟩ ⟨q⟩ (le_trans (by rw [flat_length, products]; simp [evalShown, Function.comp_def]) e)).comp fun u h =>
      (h1 ⟨_, u, h⟩).as (e' := combined a r l) (r' := pairing)
      fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨by rw [weighed_xy]; simpa [Val.fst] using g, by rw [weighed_z]; exact g'⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- The challenges and the sums of the check. -/
def told : _root_.Cost.Rep Course := fun y => _root_.Cost.both broad (_root_.Cost.both sums (_root_.Cost.both four (_root_.Cost.both sums four)))
  (y.r₀, y.τ₂, y.r₁, y.τ₄, y.r₂)
theorem three_made : Made 80000 fun c => ∀ (G : Setup) E (t : Task G) (y : Course) (x : Dealt) a u₁ u₂ u₃, view t u₁ → told y u₂ →
    many shownAs (2 ^ 22) (y.seen.map (evalShown a)) u₃ → products y.seen ≤ 2 ^ 22 → x false = 0 →
    combined (read x) y.r₀.1 y.seen = combined a y.r₀.1 y.seen → let z := Patch.lastThree t.plan y x
    Ev E (pair (pair u₁ u₂) u₃) (z 0, z 1, z 2) (_root_.Cost.both four (_root_.Cost.both four four)) c (7 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E t y x a u₁ u₂ u₃ p q h l e e' => ?_, ?_⟩
  · have : Has view t u₁ := ⟨p⟩
    have hk : t.plan.k2 ≤ 2048 := p.k2.2
    have m0 {v} : Ev E v (0 : ℕ → Kp) masks (.num 0) 1 := ⟨_, _, rfl, fun _ _ => (get_zero _).symm ▸ Blank.out (r := four) (x := 0), le_rfl⟩
    have h0 := use2 (ev_at' (v := pair (pair u₁ u₂) u₃) (.comp .fst (.comp .fst (.comp .snd .fst))) 7 q.1.1) (ev_snd h) fun _ _ p₁ p₂ =>
      weighed_made.spec E a _ _ _ _ p₁ p₂ l
    have h1 := use6 (seek E (pair (pair u₁ u₂) u₃) t.plan.second) h0 m0 (ev_at' (.comp .fst (.comp .snd (.comp .snd .fst))) 7 q.2.1)
      (ev_at' (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 q.2.2.1) ((seek E _ (t.plan.k1 * t.plan.k2)).upto ((places_le p).trans (by decide)))
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => folded_made.spec E 2316576 _ _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ (places_le p) (stops_all t.plan.second _)
    have h2 := use2 h1 (Ev.blank (r := _root_.Cost.both four four) (x := 0)) fun _ _ p₁ p₂ => cons_made.spec E _ 0 _ _ ⟨p₁⟩ ⟨p₂⟩ fun n l => by
      rw [folded_xy]; exact if_neg (not_lt.2 (hk.trans l))
    have h3 := use6 (seek E (pair (pair u₁ u₂) u₃) t.plan.fourth) h2 m0 (ev_at' (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 q.2.2.2.1)
      (ev_at' (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 q.2.2.2.2) (seekUp E _ (t.plan.k2 + 1) _)
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => folded_made.spec E 2049 _ _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩
        (Nat.succ_le_succ hk) fun _ l l' => absurd (l'.trans_eq (Nat.mul_one _)) (not_lt.2 l)
    have z := Patch.quad_zero (P := t.plan) e
    simp only [Patch.lastThree, Plan.ends, Plan.claim5, Plan.claim3, claim1, e', Plan.x₀, Plan.y₀, z, show t.plan.mask2 x = 0 from funext fun _ => z _,
      show t.plan.mask4 x = 0 from funext fun _ => z _]
    exact (h3.once (f := fun C : Pairing => (C.x 0, C.y 0, C.z)) fun C => seek E C.w (C.a.x 0, C.a.y 0, C.a.z)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Plain
