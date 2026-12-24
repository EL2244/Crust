import MoulinMajority.Proof.Packed.BoxTry
import MoulinMajority.Proof.Reduction.DitherStep
import MoulinMajority.Proof.Reduction.Plan
open Shared.Games.Lifted Moulin
noncomputable section
namespace MoulinMajority.Reduction.Dither
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Dither MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open scoped ENNReal
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair gaussAt coin)
variable (C : Caps) (g : Bytes → Out) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq)

variable (m : Bytes) (Wq : Vec 6 Fq)
def real1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let w := image pk.A τ.y; let mu := muOf g pk m set
  PMF.pure (w, { τ with stage := .opened mu w (pickOf g r pk.A set mu (enc' 14 (w + Wq))) }, set)
def split1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Vec 6 Fq)).map fun w => (w, { τ with stage := .opened mu w (pickOf g r pk.A set mu (enc' 14 (w + Wq))) }, set)
def set1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Vec 6 Fq)).bind fun w => (unif (Fin 16 → Out)).map fun o =>
    let set' := set.put (points r pk.A mu (enc' 14 (w + Wq))) o
    (w, { τ with stage := .opened mu w (pickOf g r pk.A set' mu (enc' 14 (w + Wq))) }, set')
def early1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Fin 16 → Out)).bind fun o => let c j := sampleInBall (rd g set (take 48 (o j)))
    (gaussAt (width r.d1) (width r.d2) (centre r τ)).bind fun Z =>
      ((first c).elim (unif _) fun j => PMF.pure (image pk.A Z - scale (c j) T)).map fun w =>
        (w, { τ with y := Z, stage := .opened mu w (pickAt g r pk.A set (enc' 14 (w + Wq)) o) },
          set.put (points r pk.A mu (enc' 14 (w + Wq))) o)

def form (blk : (Fin 4 → Both Fp) → PMF (Fin 4 → Attempt))
    (b1 : Bytes → Vec 6 Fq → Attempt → Cover → PMF (Vec 6 Fq × Attempt × Cover)) (b2 : Chal → Attempt → PMF Fp)
    (b3 : Fin 4 → Attempt → Vec 6 Fq → Chal → Fp → PMF (Option (Vec 5 Fq))) : (u : Use) → Ans u.Value
  | .block no a => onBlock C no (blk a)
  | .commit no i m Wq => onTry no i (first1 C (muOf g pk m) (b1 m Wq))
  | .test no i c => onTry no i (second c (b2 c))
  | .release no i => onTry no i (third (b3 i))
variable (u : Use) (x : Attempts × Cover) (k : (keys x.1.blocks).Nodup)
include k
theorem real_form : ans (code C .real s r pk T) g u x =
    form C g pk (exactBlock r) (real1 g r pk) (real2 s r) (fun _ => real3 s r) u x := by
  obtain ⟨⟨l, mus⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, use, form, onBlock, onTry, get_eq, put_eq]
  case block =>
    split_ifs <;> simp only [fixed_map', fixed_bind', fixed_sample', fixed_pure', mean_map, mean_bind, mean_pure, mean_pure',
      exactBlock, Option.map]
  case commit no i m Wq =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_map', fixed_bind', fixed_pure', fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure, mean_pure',
        real1, Option.map, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_pure', mean_map, mean_pure, mean_pure', second, real2, Option.map, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, real3] <;>
      (try split_ifs) <;> simp only [fixed_map', fixed_pure', mean_map, mean_pure, mean_pure', Option.map, back, h]
theorem split_form : ans (code C .split s r pk T) g u x =
    form C g pk made (split1 g r pk) (fun _ _ => unif Fp) (split3 s r pk T) u x := by
  obtain ⟨⟨l, mus⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, late, simulate, reduceCtorEq, if_false, if_true, form, onBlock, onTry, get_eq,
    put_eq]
  case block => split_ifs <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure']
  case commit no i m Wq =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure,
        mean_pure', mean_const, split1, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', second, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, split3] <;>
      (try split_ifs) <;> simp only [fixed_bind', fixed_sample', fixed_pure', mean_map, mean_bind, mean_pure, mean_pure',
        decide_eq_true_eq, back, h]
theorem set_form : ans (code C .set s r pk T) g u x =
    form C g pk made (set1 g r pk) (fun _ _ => unif Fp) (set3 r pk T) u x := by
  obtain ⟨⟨l, mus⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, late, simulate, reduceCtorEq, if_false, if_true, add_zero, form, onBlock, onTry, get_eq,
    put_eq]
  case block => split_ifs <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure']
  case commit no i m Wq =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure,
        mean_pure', set1, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', second, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, set3] <;>
      (try split_ifs) <;> simp only [fixed_bind', fixed_sample', fixed_pure', mean_map, mean_bind, mean_pure, mean_pure', back, h]
theorem first_form : ans (code C .first s r pk T) g u x =
    form C g pk made (early1 g r pk T) (fun _ _ => unif Fp) (fun _ => early3 r) u x := by
  obtain ⟨⟨l, mus⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, simulate, form, onBlock, onTry, get_eq, put_eq]
  case block => split_ifs <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure']
  case commit no i m Wq =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', fixed_digest, fixed_balls, fixed_elim, mean_map, mean_bind,
        mean_pure, mean_pure', early1, pickAt, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', second, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, early3] <;>
      (try split_ifs) <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', back, h]
end MoulinMajority.Reduction.Dither
