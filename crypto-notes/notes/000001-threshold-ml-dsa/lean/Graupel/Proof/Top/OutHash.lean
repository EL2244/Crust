import Common.OracleGames.Proof.Move
import Graupel.Proof.Games.Base.Mean
import Graupel.Proof.Top.OutKeys
import Graupel.Proof.Top.Plan
open Common Common.Hop
/-! # Graupel: random functions in place of the PRF, and collisions of the hash -/
noncomputable section
namespace Graupel.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (play val raise)
open Common (Nothing)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (serve_kept serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed)
open scoped ENNReal
variable {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator}

/-- A host on the states s that acts as h on π s. -/
theorem serve_onto {H : (x : Q) → σ → Prog Z V (R x × σ)} {h : (x : Q) → τ → Prog Z V (R x × τ)} (π : σ → τ)
    (e : ∀ x s, (fun r => (r.1, π r.2)) <$> H x s = h x (π s)) (p : Prog Q R α) (s : σ) :
    (fun r => (r.1, π r.2)) <$> p.serve H s = p.serve h (π s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show _ <$> (H x s >>= _) = h x (π s) >>= _
    rw [← e, then_map, map_then]
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem lazy_side (ν : (x : Q) → PMF (R x)) (ν' : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    lazy ν (aside ν' p) (fun _ => none) = lazy (laws ν ν') p fun _ => none := by
  refine (_root_.Common.moved ..).trans ?_
  congr 1 <;> funext x <;> cases x <;> rfl
variable (F : Primitives E) (T N : ℕ) (mo : Moment) (C : Finset Party)
def cell (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
def tabled (c : PrfCall) : Prog Cell Cell.Ans c.Ans := call (Sum.inr c)
theorem prf_false (A : Adversary F T N) : (prf F false).chance (fun _ => (toPrf F T N mo C).run A ()) =
    (lazy Cell.dist (routed F T N mo C cell tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl
/-- The run up to the last step, with the list of hashed inputs. -/
def stage (hidden : (c : PrfCall) → Prog Cell Cell.Ans c.Ans) (A : Adversary F T N) :
    Prog Cell Cell.Ans (Forgery types × Conf F T N × Seen E) :=
  opening F T N C cell >>= fun y => (A y.1).serve (hosting F T N cell (listing F C cell hidden)) (y.2, [])
theorem run_stage (hidden) (last : Forgery types → Conf F T N × Seen E → Prog Cell Cell.Ans β) (A) :
    run F T N C cell (listing F C cell hidden) [] last A = stage F T N C hidden A >>= fun r => last r.1 r.2 := by
  simp only [run, play, stage, map_then, then_assoc]
theorem routed_stage (hidden A) :
    routed F T N mo C cell hidden A = stage F T N C hidden A >>= fun r => verdict F T N mo cell r.1 r.2.1 := by
  simp only [routed, run, play, stage, map_then, then_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [← serve_onto (H := hosting F T N cell (listing F C cell hidden)) (fun s => (s.1, ())) ?_ (A y.1) (y.2, []), map_then]
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · exact map_twice ..
  · rw [hosting_step, hosting_step]
    split_ifs
    · rw [← serve_onto (H := listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l, map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
theorem listed_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (ora hidden l)
    (last : Forgery types → Conf F T N × Seen E → Prog Z V β) (A) :
    (run F T N C ora (listing F C ora hidden) l last A).via r = run F T N C (fun z => (ora z).via r)
      (listing F C (fun z => (ora z).via r) fun c => (hidden c).via r) l (fun f g => (last f g).via r) A := by
  simp only [run_via, listing_via]
/-- The verdict, lost at a collision among the hashed inputs. -/
def checked (f : Forgery types) (g : Conf F T N × Seen E) : Prog Cell Cell.Ans Bool :=
  (· && decide (Apart F g.2)) <$> verdict F T N mo cell f g.1
theorem hashes (A : Adversary F T N) : (lazy Cell.dist (routed F T N mo C cell tabled A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (stage F T N C tabled A >>= fun r => checked F T N mo r.1 r.2) (fun _ => none) true).toReal +
      advCollision F T N C A := by
  have e : raise (run F T N C (fun z => call (Sum.inr (Sum.inl z))) (listing F C (fun z => call (Sum.inr (Sum.inl z)))
      fun c => call (Sum.inr (Sum.inr c))) [] (toCollision F T N C).last A) = stage F T N C tabled A >>= fun r =>
        pure ((r.2.2 ×ˢ r.2.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) := by
    exact (listed_via ..).trans (run_stage F T N C tabled _ A)
  rw [advCollision, collision, odds, fixed_map]
  erw [fixed_aside, e, ← lazy_map]
  rw [routed_stage, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  erw [then_map _ (stage F T N C tabled A)]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases h : Apart F r.2.2
  · simp only [checked, h, decide_true, Bool.and_true]
    exact le_add_right (congrArg (fixed g · true) (id_map _).symm).le
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem checked_le (A : Adversary F T N) :
    (lazy Cell.dist (stage F T N C freshly A >>= fun r => checked F T N mo r.1 r.2) (fun _ => none) true).toReal ≤
      (ideal F T N mo C false).chance A := by
  erw [ideal, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  refine Eq.trans ?_ (congrArg (fixed g · true) (run_stage F T N C freshly _ A)).symm
  simp only [fixed_bind, bind_true]
  refine congrArg _ (funext fun r => ?_)
  simp only [checked, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true]
  refine congrArg _ (funext fun b => ?_)
  cases (b && decide (Apart F r.2.2)) <;> simp [indB, fixed_pure]
end Graupel.Out
