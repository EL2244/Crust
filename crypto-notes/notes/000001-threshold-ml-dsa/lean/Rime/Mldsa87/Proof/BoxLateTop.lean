import Rime.Mldsa87.Proof.BoxLateKeep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games _root_.Common
open Rime.Core (each_pmf_pure)
open Rime.Core.Late (val_two)
open Rime.Mldsa87.Tokens (lateHead)
open Rime.Lemmas.GadgetBinding (piPMF)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
theorem wide_of (h : ρ.Fine) : Wide ρ := by
  obtain ⟨-, rj, -, dr, -⟩ := h
  exact ⟨by have := rj.1; omega, by have := dr.2.2.2.2.1; omega, by have := dr.2.2.2.2.2; omega⟩
theorem mean_pi_pure {ι α : Type} [Fintype ι] (f : ι → α) (F : (ι → α) → ℝ≥0∞) : mean (piPMF fun i => PMF.pure (f i)) F = F f := by
  rw [mean_pi, each_pmf_pure, mean_pure]; simp only [Equiv.symm_apply_apply]
theorem lazy_mono {p p' : D ρ W Bool} (h : ∀ G, fixed G p true ≤ fixed G p' true) :
    lazy Deep.law p (fun _ => none) true ≤ lazy Deep.law p' (fun _ => none) true := by
  haveI (z : Deep ρ W) : Countable z.Ans := by cases z <;> infer_instance
  simpa [lazy_pure] using lazy_le Deep.law p p' (pure false) 1 0 fun G => by
    rw [one_mul, add_zero]; exact (h G).trans le_self_add
theorem fixed_play {I Q α σ : Type} {R : Q → Type} (G : (z : Deep ρ W) → z.Ans) (f : D ρ W (I × σ))
    (h : (x : Q) → σ → D ρ W (R x × σ)) (l : α → σ → D ρ W Bool) (A : I → Prog Q R α) :
    fixed G (play f h l A) true = mean (fixed G f) fun y =>
      Hop.val (fun x s => fixed G (h x s)) (fun a s => fixed G (l a s) true) (A y.1) y.2 := by
  rw [play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => fixed_run ..)
def start (k : Start) (lost : Bool) : Mid ρ W :=
  ⟨k, false, none, fun _ => none, lost, .empty, ⟨fun _ => ⟨0, 0, 0⟩, fun _ => ⟨0, 0, fun _ => pure none⟩, 0⟩, fun _ => .mute⟩
theorem inv_start (k : Start) (lost : Bool) : Inv O (start (W := W) k lost) :=
  ⟨Book.ok_empty, nofun, nofun, nofun, fun _ _ => rfl, fun _ _ => rfl⟩
theorem step_all {G : (z : Deep ρ W) → z.Ans} (hc : ∀ i S, Step C' O G (.commit i S)) (ho : ∀ n ct c, Step C' O G (.askOff n ct c))
    (ha : ∀ n tk mu, Step C' O G (.ask n tk mu)) (x : Call ρ W) : Step C' O G x := by
  cases x with
  | commit i S => exact hc i S
  | ask n tk mu => exact ha n tk mu
  | askOff n ct c => exact ho n ct c
  | _ => exact fun m ok _ F F' H => step_common _ ok H (fun _ => rfl) (fun _ => rfl) (common_keeps _ (by exact trivial) ok)
theorem lates_of (fine : ρ.Fine) (hc : ∀ G i S, Step C' O G (.commit i S)) (ho : ∀ G n ct c, Step C' O G (.askOff n ct c))
    (ha : ∀ G n tk mu, Step C' O G (.ask n tk mu)) (B : Caller ρ W) :
    (held' C' true (Both ρ) (lateHead O) O.serves).chance B ≤ (staged C' O .real).chance B := by
  rw [held', staged, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono fun G => ?_)
  rw [fixed_play, fixed_play]
  simp only [opening, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure]
  refine mean_mono _ fun i _ => mean_mono _ fun r _ => mean_mono _ fun s _ => ?_
  have h := val_two (l := fun x s => fixed G (holding C' true (lateHead O) O.serves x s))
    (r := fun x s => fixed G (staging C' O .real x s)) (left O) (right O G) (Inv O)
    (f := fun a s => fixed G (s.ending (fun y => deep (.f y)) a) true)
    (f' := fun a s => fixed G (s.ending (fun y => deep (.f y)) a) true) (fun a m _ => ?_)
    (fun x m F F' ok H => step_all (hc G) (ho G) (ha G) x m ok (wide_of fine) F F' fun y m' ok' => by
      simpa only [left, right, mean_map] using H y m' ok') (B i) (start ⟨i.1, i.2, r, s⟩ (decide (¬ Both ρ i.2))) (inv_start ..)
  · rw [left, right, mean_map, mean_map] at h
    exact (mean_pi_pure (fun _ => (⟨0, 0, 0⟩ : Body ρ)) _).ge.trans (h.trans (mean_pi_pure (fun _ => none) _).le)
  · rw [left, right, mean_map, mean_map]
    exact (mean_const _ (fixed G (m.ending (fun y => deep (.f y)) a) true)).le.trans (mean_const _ _).ge
def Steps : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) G,
  (∀ i S, Step C' O G (.commit i S)) ∧ (∀ n ct c, Step C' O G (.askOff n ct c)) ∧ ∀ n tk mu, Step C' O G (.ask n tk mu)
theorem lates_of_steps (h : Steps) : Lates := fun ρ W C' Cn _ _ O B fine _ _ _ =>
  lates_of fine (fun G => (h ρ W C' Cn O G).1) (fun G => (h ρ W C' Cn O G).2.1) (fun G => (h ρ W C' Cn O G).2.2) B
end Rime.Mldsa87.Box.Late
