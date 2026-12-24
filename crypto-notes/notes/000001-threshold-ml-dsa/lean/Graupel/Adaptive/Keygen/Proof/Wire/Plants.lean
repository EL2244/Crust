import Graupel.Adaptive.Keygen.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Planted
import Graupel.Keygen.Links.Proof.Tidy
import Graupel.Keygen.Links.Proof.Vows
/-! # Real messages under adaptive corruption: the commitment of h becomes ideal, and values are drawn before the run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream)
open Graupel.Keygen.Links (Tools Ring Gap Mix prune)
open Graupel.Keygen.Links.Counts (Weighs Rates weighs_among weighs_plus)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_drawn costs_via costs_serve costs_of_calls)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count}

/-- The calls of the part for G. -/
def hashes : Piece Λ → ℕ | .inr (.inl _) => 1 | _ => 0
def vowRates : Rates := ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1⟩
theorem answer_weighs (C : Finset Party) (x : Keygen.Links.Prim Λ) (w : Ring Λ) :
    Weighs (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0) (Ring.answer N C x w) (vowRates.of x) := by
  have st (i j y) : Weighs (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0) (w.stream C i j y) 0 := by
    unfold Ring.stream; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  have zs (i ι d) : Weighs (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0) (w.zeroShare N C i ι d) 0 :=
    costs_map (weighs_among (n := 0) fun _ _ => costs_map (st ..))
  cases x with
  | link | reveal => trivial
  | pad => exact costs_map (zs ..)
  | tag | test | point | encrypt | decrypt | stored => exact costs_map (st ..)
  | masks | errors | coinKey | G => exact ⟨le_rfl, fun _ => trivial⟩
  | vow i d y =>
    rw [Ring.answer]; split
    · trivial
    · refine costs_le (m := 1) (zs ..) (fun _ => ?_) le_rfl
      exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem real_weighs (C : Finset Party) (x) (w : Store Λ) : Weighs hashes
    (running N plain C (call (R := Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ)) x) w) (vowRates.weight x) := by
  rw [running, serve_call]
  rcases x with (z | z) | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine costs_map (costs_via ?_ (answer_weighs ..))
    rintro (((z | z) | z) | z | z) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem laying_weighs (C B : Finset Party) (x) (w : Store Λ) : Weighs hashes (laying N h C B x w) (vowRates.weight x) := by
  have rd (y : Read Λ) (n) : Weighs hashes (readAt y) n := ⟨Nat.zero_le _, fun _ => trivial⟩
  rcases x with z | x
  · exact real_weighs ..
  cases x with
  | point | encrypt => exact costs_ite (fun _ => costs_map (rd ..)) (real_weighs ..)
  | masks | errors | coinKey | stored => exact costs_map (rd ..)
  | vow i d y =>
    refine costs_ite (fun _ => real_weighs ..) (costs_le (m := 1) (real_weighs C (.inr (.pad i 31 d 0)) w) (fun _ => ?_) le_rfl)
    exact ⟨le_rfl, fun _ => trivial⟩
  | reveal => exact costs_ite (fun _ => real_weighs ..) ⟨le_rfl, fun _ => trivial⟩
  | _ => exact real_weighs ..
theorem pieces_weigh {α : Type} (p : Keygen.Code α) (n) : Weighs hashes (onPieces (Λ := Λ) p) n := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨Nat.zero_le _, ih⟩
theorem laid_weighs {whole} {A : Adversary Λ T N F} {qH q M : ℕ} (u : Counted Λ T N F A qH q M) :
    Weighs hashes (laidRun Λ T N h loads F c whole A) (q + 256 * M) := by
  have a := weighs_plus (costs_of_calls (d := 1) u.2.1 fun _ => le_rfl) (costs_of_calls (d := 256) u.2.2 fun _ => le_rfl)
  rw [one_mul] at a
  refine costs_add (m := 0) (costs_serve (fun x ⟨B, b, s, w, g, l⟩ => ?_) a _) fun _ => pieces_weigh ..
  rcases x with (x | z | x | ⟨i, o⟩ | i | (z | z) | _) | σ
  · exact costs_ite (fun _ => costs_map (pieces_weigh ..)) trivial
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_map (costs_serve (laying_weighs _ _)
      ((vowRates.rated ..).step (k := 1) (n := 256) (by simp [Rates.Fits, vowRates]) o) w))
  · exact costs_ite (fun _ => trivial) (costs_map (pieces_weigh ..))
  · exact costs_ite (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) trivial
  · exact costs_ite (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) trivial
  · trivial
  · exact costs_ite (fun _ => trivial) fun _ _ => costs_ite (fun _ => trivial) fun _ _ => trivial
theorem parts_same {σ : Type} {vows reads} {u : σ} {p p' : Pieces Λ Prop} (e : p.Same p') : parts vows reads u p = parts vows reads u p' := by
  rw [parts, parts, Channels.win, e]; rfl
theorem plants : Plants := fun Λ T N h loads E F c whole A _ qH q M u => by
  obtain ⟨P, few, e⟩ := prune (o := fun x => hashes x = 1) ((laid_weighs (whole := whole) (h := h) (loads := loads) (c := c) u).calls fun x => by
    rcases x with _ | _ | _ <;> simp [hashes])
  simp only [parts_same e]
  refine (Gap.right _ _ (Gap.left _ _ fun B hB => Keygen.Links.Vows.claim _ _ _ _ _ B _ (hB.of_le fun _ _ => by simp [hashes])) P few).trans ?_
  rw [card_Dig]
  push_cast
  exact add_le_add_left (Mix.right _ _ (Mix.right _ _ (Keygen.Links.Plant.claim _ _ _ _)) P).le _
end Graupel.Adaptive.Keygen.Wire
