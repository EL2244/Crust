import Graupel.Proof.Strong.Plan
import Graupel.Proof.Top.OutCoins
open Common.Hop Graupel.Proof.Text
/-! # Graupel: the outer hops for the test on marks -/
noncomputable section
namespace Graupel.Marked.Up
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (play val raise)
open Common (Nothing)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_map serve_then map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.OneMore (toPrfMarked)
open scoped ENNReal
variable {Z σ : Type} {V : Z → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The game's verdict. -/
def judge (ora : (z : Oracle) → Prog Z V z.Ans) (f : Forgery types) (g : Conf F T N) : Prog Z V Bool :=
  (fun b : Prop => decide b) <$> (unmarked F T N f g).via ora
theorem judge_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (ora f g) :
    (judge F T N ora f g).via r = judge F T N (fun z => (ora z).via r) f g := by
  simp only [judge, Hop.via_map, via_twice]
theorem judge_log (ora : (z : Oracle) → Prog Z V z.Ans) (f) {g g' : Conf F T N} (h : g.log = g'.log) :
    judge F T N ora f g = judge F T N ora f g' := by simp only [judge, unmarked, h]
def real (A : Adversary F T N) : Prog Oracle Oracle.Ans Bool :=
  run F T N C call (direct F) () (fun f g => judge F T N call f g.1) A
theorem fresh_le (A : Adversary F T N) :
    fresh F T N C A ≤ (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (model F T N).game C (unmarked F T N) A =
      play (opening F T N C call) (model F T N).answer (judge F T N call) A := by
    simp only [Model.game, Model.play, play, opening, judge, scheme, via_self, then_map, map_then, then_assoc]
  rw [e, real, run]
  refine lazy_of_fixed _ fun g => play_le g (fun s t => t = (s, ())) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [fixed_map g _ (opening ..), avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rw [answer_eq, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary F T N) :
    Prog Z V Bool :=
  run F T N C ora (fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) () (fun f g => judge F T N ora f g.1) A
theorem routed_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C ora hidden A).via r = routed F T N C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, run_via, judge_via, Hop.via_map]
  congr 1; funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary F T N) : (toPrfMarked F T N C).run A () =
    aside Oracle.dist (routed F T N C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  unfold Layer.run toPrfMarked Graupel.toPrf routed run play
  dsimp only
  congr 5
theorem real_le (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrfMarked F T N C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, own, id, deal⟩ := deal_eq F T N
  simp only [real, routed, run, play, opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t) (h : Keyed F T N C K s t) := (val_le_rel (Keyed F T N C K)
    (fun a s t h => (congrArg (fixed g · true) (judge_log F T N call a h.1)).le) (keyed_step F T N C K g) p s t h).trans_eq
    (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
theorem prf_false (A : Adversary F T N) : (prf F false).chance (fun _ => (toPrfMarked F T N C).run A ()) =
    (lazy Cell.dist (routed F T N C cell tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl
theorem routed_stage (hidden A) :
    routed F T N C cell hidden A = stage F T N C hidden A >>= fun r => judge F T N cell r.1 r.2.1 := by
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
def checked (f : Forgery types) (g : Conf F T N × Seen E) : Prog Cell Cell.Ans Bool :=
  (· && decide (Apart F g.2)) <$> judge F T N cell f g.1
theorem hashes (A : Adversary F T N) : (lazy Cell.dist (routed F T N C cell tabled A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (stage F T N C tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal +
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
    (lazy Cell.dist (stage F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (ideal F T N C false).chance A := by
  erw [ideal, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  refine Eq.trans ?_ (congrArg (fixed g · true) (run_stage F T N C freshly _ A)).symm
  simp only [fixed_bind, bind_true]
  refine congrArg _ (funext fun r => ?_)
  simp only [checked, judge, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true, PMF.map_comp]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Apart F r.2.2)) = PMF.pure (decide b && decide (Apart F r.2.2)) true
  cases (decide b && decide (Apart F r.2.2)) <;> simp [indB]
theorem freshen_run (A : Adversary F T N) :
    (stage F T N C tabled A >>= fun r => checked F T N r.1 r.2).via (freshen Cell.dist cellKey) =
      stage F T N C freshly A >>= fun r => checked F T N r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  rw [← run_stage, ← run_stage, listed_via, e₁, e₂]
  simp only [checked, Hop.via_map, judge_via, e₁]; rfl
theorem coins_le (A : Adversary F T N) :
    (lazy Cell.dist (stage F T N C tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (stage F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have plain : Prod.fst <$> (stage F T N C tabled A).serve (note cellKey) [] = stage F T N C tabled A := by
    have := serve_onto (H := note (V := Cell.Ans) cellKey) (h := fun z u => (·, u) <$> call z) (fun _ => ()) (fun _ _ => rfl)
      (stage F T N C tabled A) []
    rw [serve_kept (r := call) (s := ()) fun _ => rfl, via_self] at this
    simpa only [map_twice, id_map'] using congrArg (Prod.fst <$> ·) this
  have last (r : Forgery types × Conf F T N × Seen E) (l) :
      (checked F T N r.1 r.2).serve (note cellKey) l = (·, l) <$> checked F T N r.1 r.2 := by
    rw [checked, judge, Proof.Text.serve_map, Proof.Text.serve_map, note_cell]; simp only [map_twice]
  conv_lhs => rw [← plain, map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F C T N g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.Marked.Up
namespace Graupel.Marked
open Graupel.Marked.Up
open Graupel.OneMore (toPrfMarked)
theorem outer : Outer := fun _ F T N C A _ _ _ => by
  have real := (fresh_le F T N C A).trans (real_le F T N C A)
  have swap : (prf F true).chance (fun _ => (toPrfMarked F T N C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrfMarked F T N C).run A ()) + advPrf F T N C A :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false F T N C A
  have hash := hashes F T N C A
  have coins := coins_le F T N C A
  have last := checked_le F T N C A
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Marked
