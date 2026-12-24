import Graupel.Turns.Whole.Proof.OutCoins
import Graupel.Turns.Whole.Proof.Pass.Real
/-! # Graupel with tokens: the outer hop for the count at a pass -/
noncomputable section
namespace Graupel.Turns.Whole.Pass.Outside
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (serve_kept serve_then map_twice map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Out (serve_onto lazy_side note freshen read_once)
open Graupel.Turns.Whole.Coins (cellKey note_cell repeats)
open scoped ENNReal
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-! ## The keys of honest pairs -/
/-- The run with these answers to oracle calls and to the parties' calls, and the verdict of clean. -/
def judged (ora : (z : Oracle) → Prog Q R z.Ans) (answer : Answers E R) (A : Adversary F Z (Forgery types)) : Prog Q R Bool :=
  kept F Z C (fun z _ u => (·, u) <$> ora z) (stepping Z answer) (fun z => ora (.inl z)) () A >>= fun y =>
    judge F Z (clean F Z) ora y.1 y.2
theorem judged_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer A) : (judged F Z C ora answer A).via f =
    judged F Z C (fun z => (ora z).via f) (fun p x => (answer p x).via f) A := by
  simp only [judged, Hop.via_bind, kept_via, judge_via, Hop.via_map, stepping, Proof.Text.via_twice]; rfl
theorem toPairPrf_run (A : Adversary F Z (Forgery types)) : (toPairPrf F Z C).run A () =
    aside Oracle.dist (judged F Z C (fun z => call (Sum.inr z)) (routed F C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c))
      (approving F fun c => call (Sum.inl c))) A) := by
  refine Eq.trans ?_ (congrArg _ (play_kept F Z C _ _ _ () (judge F Z (clean F Z) _) A))
  unfold Layer.run toPairPrf Release.recorded Whole.toPairPrf playing Hop.play keeping
  dsimp only
  rw [map_twice]
  rfl
/-- The states agree but for the stored keys of honest parties, and the logs and records agree. -/
def Alike (K : Party × Party → Key) (s t : (Conf F Z × Unit) × List Entry) : Prop :=
  (s.1.1.log = t.1.1.log ∧ Rekeyed F Z C K s.1.1.log s.1.1.state s.1.2 t.1.1.state t.1.2) ∧
    (∀ j ∈ C, s.1.1.state j = t.1.1.state j) ∧ s.2 = t.2
theorem Alike.entries {K s t} (h : Alike F Z C K s t) (x r) : entries F Z s.1.1 x r = entries F Z t.1.1 x r := by
  have same (j) : ∃ k, s.1.1.state j = { (t.1.1.state j : State E) with
      secrets := { (t.1.1.state j : State E).secrets with keys := k } } := by
    by_cases m : j ∈ C
    · exact ⟨_, h.2.1 j m⟩
    · obtain ⟨p, k, s1, run, batch, et, es, -⟩ := h.1.2.2 j m
      exact ⟨k, by rw [es, et]⟩
  choose k e using same
  obtain ⟨⟨⟨w, st, _⟩, _⟩, _⟩ := s
  obtain rfl : st = _ := funext e
  unfold Pass.entries meeting
  split <;> rfl
theorem alike_step (K : Party × Party → Key) (g) (x : Move (scheme F Z)) (s t) (G G' : _ → ℝ≥0∞) (h : Alike F Z C K s t)
    (le : ∀ r s' t', Alike F Z C K s' t' → G (r, s') ≤ G' (r, t')) :
    avg (fixed g (keeping F Z (fun z _ u => (·, u) <$> call z) (stepping Z fun p => primitives F p.keys) x s)) G ≤
      avg (fixed g (keeping F Z (fun z _ u => (·, u) <$> call z) (stepping Z (withKeys F C K)) x t)) G' := by
  rw [keeping, keeping, fixed_map, fixed_map, avg_map, avg_map]
  refine (avg_le_avg fun y m => (if_pos fun j b => mem_fixed (hosting_keeps F Z _ _ x s.1.1 s.1.2) g y m j
    (h.1.2.1 j b)).ge).trans ((keyed_move F Z C K g x s.1 t.1 (fun y => if ∀ j ∈ C, y.2.1.state j = s.1.1.state j then _ else 0)
      (fun y => if ∀ j ∈ C, y.2.1.state j = t.1.1.state j then _ else ⊤) h.1 fun r s' t' k => ?_).trans (avg_le_avg fun y m =>
        (if_pos fun j b => mem_fixed (hosting_keeps F Z _ _ x t.1.1 t.1.2) g y m j (h.1.1 ▸ h.1.2.1 j b)).le))
  dsimp only
  split_ifs with a b
  exacts [le _ _ _ ⟨k, fun j m => (a j m).trans ((h.2.1 j m).trans (b j m).symm), by rw [h.entries, h.2.2]⟩,
    le_top, zero_le, zero_le]
theorem real_le (A : Adversary F Z (Forgery types)) :
    chance F Z (clean F Z) C A ≤ (pairPrf F true).chance fun _ => (toPairPrf F Z C).run A () := by
  rw [chance_arrived, pair_true, toPairPrf_run]
  simp only [Out.fixed_side, judged_via, routed_via, approving_via, via_call, Out.settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, own, s1, id, deal⟩ := deal_eq F Z fun z => g (.inl z)
  simp only [arrived, judged, kept, opening, map_then, then_assoc, fixed_bind, fixed_sample, fixed_inl, deal, bind_true,
    Hyb.avg_bind', avg_map]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  dsimp only [Function.comp]
  rw [Out.avg_serve, Out.avg_serve]
  have key {p p'} (e : p = p') (s t) (h : Alike F Z C K s t) := (val_le_rel (Alike F Z C K)
    (fun a s t h => (congrArg (fixed g · true) (show judge F Z (clean F Z) call a s = judge F Z (clean F Z) call a t by
      simp only [judge, clean, goal, Model.forged, barred, h.1.1, h.2.2])).le) (alike_step F Z C K g) p s t h).trans_eq
    (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, _, rfl, rfl, fun y => ?_⟩⟩,
      fun i h => ?_, rfl⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with (_ | _ | ⟨j, y⟩) | (_ | _ | ⟨j, y⟩ | ⟨j, y⟩) <;> try rfl
    all_goals
      simp only [primitives, withKeys, routed, keyed, approving, pair, id, h, false_or]
      split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
theorem pair_false (A : Adversary F Z (Forgery types)) : (pairPrf F false).chance (fun _ => (toPairPrf F Z C).run A ()) =
    (lazy Cell.dist (judged F Z C cell (routed F C cell tabled (approving F tabled)) A) (fun _ => none) true).toReal := by
  rw [pairPrf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPairPrf_run,
    lazy_side, ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _]
  simp only [judged_via, routed_via, approving_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
section
variable (ora : (z : Oracle) → Prog Q R z.Ans) (hidden : (c : PairCall) → Prog Q R c.Ans) (A : Adversary F Z (Forgery types))
/-- The run with the list of hashed inputs. -/
def staged := kept F Z C (fun z _ u => (·, u) <$> ora z) (fun r x s _ u => (step Z s r x).serve (listing F C ora hidden s.secrets) u)
  (fun z => ora (.inl z)) [] A
theorem staged_via (f : (x : Q) → Prog Q' R' (R x)) :
    (staged F Z C ora hidden A).via f = staged F Z C (fun z => (ora z).via f) (fun c => (hidden c).via f) A := by
  simp only [staged, kept_via, Hop.via_map, Hop.via_serve, listing_via]
theorem judged_staged : judged F Z C ora (routed F C ora hidden (approving F hidden)) A =
    staged F Z C ora hidden A >>= fun y => judge F Z (clean F Z) ora y.1 y.2 := by
  simp only [judged, staged, kept, then_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [← serve_onto (H := keeping F Z (fun z _ u => (·, u) <$> ora z) fun r x s _ u =>
    (step Z s r x).serve (listing F C ora hidden s.secrets) u) (fun s => ((s.1.1, ()), s.2)) ?_ (A y.1) ((y.2, []), []), map_then]
  · rfl
  rintro x ⟨⟨g, l⟩, k⟩
  have e : (fun r => (r.1, r.2.1, ())) <$> listed F Z C ora hidden x (g, l) =
      hosting F Z (fun z _ u => (·, u) <$> ora z) (stepping Z (routed F C ora hidden (approving F hidden))) x (g, ()) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · refine (map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_))
      exact map_twice ..
    · rw [listed, hosting_step, hosting_step]
      split_ifs
      · cases input Z (g.state i : State E).secrets x
        · rfl
        simp only [Option.elim, stepping]
        rw [← serve_kept (h := fun x u => (·, u) <$> routed F C ora hidden (approving F hidden) _ x) fun _ => rfl,
          ← serve_onto (H := listing F C ora hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l]
        · refine (map_twice ..).trans (Eq.symm ?_)
          exact map_twice ..
        exact fun _ _ => map_twice ..
      · rfl
    · rfl
    · exact x.elim
  rw [keeping, keeping, ← e, map_twice, map_twice]; rfl
end
theorem staged_stage (hidden A) : (fun y => (y.1, y.2.1)) <$> staged F Z C cell hidden A = stage F Z C hidden A := kept_drop ..
def checked (f : Forgery types) (s : (Conf F Z × Whole.Seen E) × List Entry) : Prog Cell Cell.Ans Bool :=
  (· && decide (Apart F s.1.2)) <$> judge F Z (clean F Z) cell f s
theorem hashes (A : Adversary F Z (Forgery types)) :
    (lazy Cell.dist (judged F Z C cell (routed F C cell tabled (approving F tabled)) A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (staged F Z C cell tabled A >>= fun r => checked F Z r.1 r.2) (fun _ => none) true).toReal +
      advCollision F Z C A := by
  have e : raise (Whole.recorded F Z C (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c)))
      (toCollision F Z C).last A) = staged F Z C cell tabled A >>= fun r =>
        pure ((r.2.1.2 ×ˢ r.2.1.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) :=
    (recorded_via ..).trans ((recorded_stage F Z C tabled _ A).trans
      ((congrArg (· >>= _) (staged_stage ..).symm).trans (map_then ..)))
  rw [advCollision, collision, odds, fixed_map]
  erw [fixed_aside, e, ← lazy_map]
  rw [judged_staged, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  erw [then_map _ (staged F Z C cell tabled A)]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases h : Apart F r.2.1.2
  · simp only [checked, h, decide_true, Bool.and_true]
    exact le_add_right (congrArg (fixed g · true) (id_map _).symm).le
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : Hashed E × Hashed E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem checked_le (A : Adversary F Z (Forgery types)) :
    (lazy Cell.dist (staged F Z C cell freshly A >>= fun r => checked F Z r.1 r.2) (fun _ => none) true).toReal ≤
      (ideal F Z C false).chance A := by
  erw [ideal, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  refine Eq.trans ?_ (congrArg (fixed g · true) (play_kept F Z C (fun z _ u => (·, u) <$> cell z)
    (fun r x s _ u => (step Z s r x).serve (listing F C cell freshly s.secrets) u) _ [] _ A)).symm
  simp only [fixed_bind, bind_true]
  refine congrArg _ (funext fun r => ?_)
  simp only [checked, judge, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true, avg_map]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Apart F r.2.1.2)) = PMF.pure (decide b && decide (Apart F r.2.1.2)) true
  cases (decide b && decide (Apart F r.2.1.2)) <;> simp [indB]
theorem freshen_run (A : Adversary F Z (Forgery types)) :
    (staged F Z C cell tabled A >>= fun r => checked F Z r.1 r.2).via (freshen Cell.dist cellKey) =
      staged F Z C cell freshly A >>= fun r => checked F Z r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, (_ | _ | _) | (_ | _ | _)⟩ <;> rfl)
  simp only [Hop.via_bind, staged_via, checked, Hop.via_map, judge_via, e₁, e₂]
theorem serve_note {α : Type} (p : Prog Cell Cell.Ans α) : Prod.fst <$> p.serve (note cellKey) [] = p := by
  have := serve_onto (H := note (V := Cell.Ans) cellKey) (h := fun z u => (·, u) <$> call z) (fun _ => ()) (fun _ _ => rfl) p []
  rw [serve_kept (r := call) (s := ()) fun _ => rfl, via_self] at this
  simpa only [map_twice, id_map'] using congrArg (Prod.fst <$> ·) this
theorem coins_le (A : Adversary F Z (Forgery types)) :
    (lazy Cell.dist (staged F Z C cell tabled A >>= fun r => checked F Z r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (staged F Z C cell freshly A >>= fun r => checked F Z r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have last (r : Forgery types × (Conf F Z × Whole.Seen E) × List Entry) (l) :
      (checked F Z r.1 r.2).serve (note cellKey) l = (·, l) <$> checked F Z r.1 r.2 := by
    rw [checked, judge, Proof.Text.serve_map, Proof.Text.serve_map, note_cell]; simp only [map_twice]
  have rare := repeats F C Z g A
  rw [← staged_stage, Proof.Text.serve_map, fixed_map, avg_map] at rare
  conv_lhs => rw [← serve_note (staged F Z C cell tabled A), map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left rare) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.Turns.Whole.Pass.Outside
namespace Graupel.Turns.Whole.Pass
open Common Outside
theorem outer_holds : Outer := fun _ F Z C A _ _ => by
  have real := real_le F Z C A
  have swap : (pairPrf F true).chance (fun _ => (toPairPrf F Z C).run A ()) ≤
      (pairPrf F false).chance (fun _ => (toPairPrf F Z C).run A ()) + advantage (pairPrf F) ((toPairPrf F Z C).run A ()) :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := pair_false F Z C A
  have hash := Outside.hashes F Z C A
  have coins := coins_le F Z C A
  have last := Outside.checked_le F Z C A
  show _ ≤ advantage (pairPrf F) ((toPairPrf F Z C).run A ()) + advCollision F Z C A + _ + _
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Turns.Whole.Pass
