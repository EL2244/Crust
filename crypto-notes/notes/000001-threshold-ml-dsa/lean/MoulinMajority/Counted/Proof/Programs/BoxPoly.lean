import Moulin.Counted.IntTest
import Moulin.Counted.Math
import MoulinMajority.Counted.Proof.Programs.BoxBase
open Common Cost Shared.Gauss Moulin.Proof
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
variable {E : Library} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

theorem times_made : Made 500 fun c => ∀ a b E (x y : Fin 256 → ℤ) u w, table (sized a) x u → table (sized b) y w →
    Ev E (pair u w) (Shared.Gauss.times x y) (table (sized (a + b + 13))) c (90000000 + 1700000 * (a + b) + 65536 * (a * b)) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    exact Ev.mono (r := table (sized _)) (by unfold Shared.Gauss.times; infer_instance)
      (fun _ t i => ⟨(t i).1, (t i).2.trans (by simp only [wd_eq, sz]; omega)⟩)
      (by simp only [wd_eq, sz, Nat.reduceMul, max_eq_right (Nat.le_succ a), Nat.succ_eq_add_one, add_one_mul a]; omega),
    Sized.out.trans (by decide +kernel)⟩
instance evTimes {x y} [h : Ev E v x (table (sized a)) c m] [h' : Ev E v y (table (sized b)) c' m'] :
    Ev E v (Shared.Gauss.times x y) (table (sized (a + b + 13))) (.comp times_made.code (.pair c c'))
      (m + m' + 1 + (90000000 + 1700000 * (a + b) + 65536 * (a * b)) + 1) := h.via h' (times_made.spec a b E x y)
theorem conj_eq (x : Fin 256 → ℤ) : conj x = fun m => if m = 0 then x 0 else -x (0 - m) := by
  funext m; simp [conj]
theorem conj_made : Made 200 fun c => ∀ a E (x : Fin 256 → ℤ) w, table (sized a) x w →
    Ev E w (conj x) (table (sized (a + 1))) c (2 ^ 17) :=
  ⟨_, fun a E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by rw [conj_eq]; infer_instance)
      (fun _ t i => ⟨(t i).1, (t i).2.trans (by omega)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evConj {x} [h : Ev E v x (table (sized a)) c m] :
    Ev E v (conj x) (table (sized (a + 1))) (.comp conj_made.code c) (m + 2 ^ 17 + 1) := h.comp (conj_made.spec a E x)
instance evSides {g : Fin 256 → ℤ} {r} [h : Ev E v (∑ k : Fin 256, if 1 ≤ k.val ∧ k.val ≤ 127 then g k else 0) r c m] :
    Ev E v (Moulin.Proof.sides g) r c m := by unfold Moulin.Proof.sides; rw [sum_filter]; exact h

theorem filter_made : Made (2 ^ 12) fun c => ∀ E (x : Chal) w, ball' x w → Ev E w (Moulin.Proof.Filter x) (sized 2) c (2 ^ 29) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (Ev.once (x := Shared.Gauss.times x (conj x)) (f := fun g => Moulin.Proof.sides (g · ^ 2) ≤ 1250) (r' := sized 2)
      inferInstance fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evFilter {x ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ ball'] :
    Ev E v (Moulin.Proof.Filter x) (sized 2) (.comp filter_made.code c) (m + 2 ^ 29 + 1) := h.useAs' s (filter_made.spec E x)
theorem first_made : Made (2 ^ 13) fun c => ∀ E (x : Fin 16 → Chal) w, table ball' x w →
    Ev E w (first x) (maybe (sized (wd 16))) c (2 ^ 34) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (by unfold first; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evFirst {x ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ (table ball')] :
    Ev E v (first x) (maybe (sized (wd 16))) (.comp first_made.code c) (m + 2 ^ 34 + 1) := h.useAs' s (first_made.spec E x)
instance evTake {o : Out} [Fixed n] [h : Ev E v ((List.ofFn o).take n) (sized a) c m] : Ev E v (take n o) (sized a) c m := h
theorem picked_made : Made (2 ^ 7) fun c => ∀ E (x : Fin 8192 × Bytes × Chal) w,
    _root_.Cost.both (sized (wd 8192)) (_root_.Cost.both (sized 386) ball') x w → Ev E w (⟨x.1, x.2.1, x.2.2⟩ : Pick) pick c (2 ^ 16) := by
  apply Exists.intro
  refine ⟨fun E x w p => ?_, ?_⟩
  · have h₁ : Ev E w x.1 _ .fst 1 := ev_fst' p.1
    have h₂ : Ev E w x.2.1 _ (.comp .fst .snd) 3 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have h₃ : Ev E w x.2.2 _ (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    have h₀ : Ev E w () (fun _ u => u = Val.num 0) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine ((h₁.two (h₂.two ((refit h₃).two h₀))).as ?_).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, ⟨rfl, -⟩, _, _, rfl, g₂, u, _, rfl, g₃, rfl⟩
    have := (sized_pack.1 g₂).2
    exact ⟨u, by rw [g₂.1]; rfl, by simp only at this ⊢; omega, fits_le (by decide +kernel) g₃⟩
  · exact Sized.out.trans (by decide +kernel)
theorem pick_made : Made (2 ^ 8) fun c => ∀ E (x : Fin 8192 × Out × Chal) w, _root_.Cost.both (sized (wd 8192)) (_root_.Cost.both out256' ball') x w →
    Ev E w (⟨x.1, take 48 x.2.1, x.2.2⟩ : Pick) pick c (2 ^ 18) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (Ev.comp (Ev.into' inferInstance) (picked_made.spec E (x.1, take 48 x.2.1, x.2.2))) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evPick {k o x ρ} [h : Ev E v (k, o, x) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both (sized (wd 8192)) (_root_.Cost.both out256' ball'))] :
    Ev E v (⟨k, take 48 o, x⟩ : Pick) pick (.comp pick_made.code c) (m + 2 ^ 18 + 1) := h.useAs' s (pick_made.spec E (k, o, x))
theorem finds_made : Made (2 ^ 12) fun c => ∀ E b (x : Mat × Vec 6 Fq × Pair) w, _root_.Cost.both mat (_root_.Cost.both (vec 6) (pairOf' b)) x w →
    Ev E w (Finds x.1 x.2.1 x.2.2) (sized 2) c (2 ^ 34 + 2 ^ 18 * b) :=
  ⟨_, fun E b x w p => by
    have : Has _ x w := ⟨p⟩
    have h : Ev E w ((Common.size x.2.2.1 ≤ 4 ∧ Common.size x.2.2.2 ≤ 4) ∧ Common.image x.1 x.2.2 = x.2.1) (sized 2) _ _ := inferInstance
    refine Ev.le h ?_
    clear h; simp only [wd_eq, sz, Nat.reduceMul, (show Nat.size 4 = 3 by decide +kernel)]; omega, Sized.out.trans (by decide +kernel)⟩
instance evFinds {A T s ρ ρ'} [h : Ev E v (A, T, s) (_root_.Cost.both ρ (_root_.Cost.both ρ' (pairOf' b))) c m] [t : _root_.Cost.Sub ρ mat] [t' : _root_.Cost.Sub ρ' (vec 6)] :
    Ev E v (Finds A T s) (sized 2) (.comp finds_made.code c) (m + (2 ^ 34 + 2 ^ 18 * b) + 1) :=
  h.comp fun w p => finds_made.spec E b (A, T, s) w ⟨t.out _ _ p.1, t'.out _ _ p.2.1, p.2.2⟩
end MoulinMajority.Counted.Programs.Box
