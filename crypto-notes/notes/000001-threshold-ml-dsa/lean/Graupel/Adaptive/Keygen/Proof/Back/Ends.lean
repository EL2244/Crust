import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Adaptive.Keygen.Proof.Back.EndsLate
open Common.Hop
/-! # The way back: the game judge ends in key-only forgery -/
noncomputable section
namespace Graupel.Adaptive.After.Exact
open Classical Function Real Common Graupel.Falls Graupel.Proof Graupel.Proof.Sign
open Common (Game Gains World)
open Graupel.Tamper (Named game any ora mm bm)
open Graupel.Tamper.Phase (phases chance_phases early_rest reading_none)
open Graupel.Adaptive.Keygen.Back (judge)
open Graupel.Release (Freed relisted)
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-- The draws of judge. -/
def start : Prog Sign.Inner Inner.Ans Sign.Plain := sample (unif (Key × Mat)) >>= fun a => sample Stock.key >>= fun s =>
  pure ⟨⟨a.1, a.2, high (image a.2 s)⟩, image a.2 s, 0⟩
/-- A run that does not read the first vector r has one chance under both laws of the simulator's data. -/
theorem start_eq (G : Sign.Plain → Prog Sign.Inner Inner.Ans Bool) (h : ∀ k r, G { k with r := r } = G k) :
    lazy Inner.dist (start >>= G) (fun _ => none) = lazy Inner.dist (sample (Key.keys caps) >>= G) fun _ => none := by
  rw [Hops.Core.lazy_sample, Key.keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  exact ((PMF.bind_const ..).symm.trans (congrArg _ (funext fun r => congrArg (lazy _ · _) (h _ r).symm)))
theorem judge_eq (rel : Bool) (X) : (judge rel).chance X = (lazy Inner.dist (sample (Key.keys caps) >>= fun k => phases (Tamper.Phase.early call)
    (fun d q => q.serve (Release.noting caps (Sign.simulated caps engine.toEngine call) (·.pk)) ((shift d k, .start, fun _ => none), .start) >>=
      fun r => (Sign.simulated caps engine.toEngine call r.2.1.1).forges r.2.1.1.pk r.1 (if rel then Release.read r.2 else r.2.1.2))
    false (X k.given)) (fun _ => none) true).toReal := by
  refine (chance_phases Inner.dist start Sign.Plain.given (fun k => ((k, Tries.start, fun _ => none), Freed.start))
    (Release.noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (if rel then Release.read s else s.1.2)) _
    (fun (d : Δ) s => ((shift d s.1.1, s.1.2), s.2)) (Tamper.Phase.early call) (fun k x hx => ?_) (early_rest _) X).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  · exact congrArg (fun p : PMF Bool => (p true).toReal) (start_eq _ fun _ _ => rfl)
theorem judge_late (X) : (judge true).chance X = Late.plain.chance X := (judge_eq true X).trans (Late.plain_eq X).symm
theorem judge_opened (X) : (judge false).chance X = plain.chance X := by
  refine (judge_eq false X).trans (Eq.symm ((chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => (k, Tries.start, fun _ => none)) (Sign.hosting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1).forges s.1.pk o s.2) _
    (fun (d : Δ) s => (shift d s.1, s.2)) (Tamper.Phase.early call) (fun k x hx => ?_) (early_rest _) X).trans ?_))
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
  rw [Hops.Core.lazy_sample, Key.keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun T => congrArg (PMF.bind _) (funext fun k => congrArg (lazy _ · _) ?_))
  refine congrArg (phases _ · false _) (funext₂ fun d q => ?_)
  have e := serve_abs (h := Release.noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (h' := Sign.hosting caps (Sign.simulated caps engine.toEngine call) (·.pk)) Prod.fst
    (fun x s => (mm ..).trans (id_map' _)) q ((shift d k, .start, fun _ => none), .start)
  exact (congrArg (· >>= _) e.symm).trans (bm ..)
set_option exponentiation.threshold 6000 in
theorem ends : Keygen.Back.Ends := fun rel X n b few top short => by
  have v : (Gains.counted n).Bounds ora X := (Pass.meets _ _ _ _ _).1 X n b
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n1 : (n : ℝ) ≤ 2 ^ 256 := by exact_mod_cast top
  have loop : max 0 ((Gains.counted n).search 1 (Sign.own caps) (1 / 2 ^ 512)) ≤ 1 / 2 ^ 250 := by
    refine max_le (by positivity) ?_
    simp only [Gains.counted, Sign.own, caps]
    push_cast; linarith
  have last : (2 : ℝ) ^ (-197 : ℝ) = 1 / 2 ^ 197 := by rw [rpow_neg zero_le_two, one_div]; norm_num
  rw [last]
  cases rel
  · rw [judge_opened, Keygen.Back.factor, if_neg nofun, one_mul]
    exact (ending X _ v few).trans (add_le_add le_rfl (loop.trans (by norm_num)))
  · rw [judge_late, Keygen.Back.factor, if_pos rfl]
    have e0 : 0 ≤ (Gains.counted n).freshE 1 (Sign.own caps) caps.tries eCell :=
      (Signer.counted_positive n _ _ _ _ (by unfold eCell; positivity)).2.1
    refine (Late.ending X _ v few short).trans ((add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg e0) _).trans ?_)
    rw [add_assoc]
    refine add_le_add le_rfl (le_trans (add_le_add ?_ (add_le_add loop le_rfl))
      (show 1 / 2 ^ 250 + (1 / 2 ^ 250 + 1 / 2 ^ 198) ≤ (1 / 2 ^ 197 : ℝ) by norm_num))
    simp only [Gains.counted, Sign.own, caps, eCell]
    push_cast; linarith
end Graupel.Adaptive.After.Exact
theorem Graupel.Adaptive.Keygen.Back.ends : Graupel.Adaptive.Keygen.Back.Ends := Graupel.Adaptive.After.Exact.ends
