import Graupel.Proof.IdealKeygen.Outer
import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.TopBase
open Common.Hop Graupel.Proof.Text
/-! # Graupel after the ideal key generation: the outer hop for the packed list -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Top
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_map Nothing Game Layer onSide)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Tamper (Change Named Short mm)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Release.Top (Noted hosted ended begun noting_eq hosted_via ended_via ended_lost ended_le Alike)
open Graupel.Tamper.Strong.Top (judge last1)
open Graupel.IdealKeygen.Top (choosing drawn_eq choosing_via choosing_step renew picked shown kept play_kept kept_via kept_onto Same
  same_step alike_renew staged toCollision_run repeats)
open Graupel.Release (Entry)
open Graupel.Release.Marks (beyondGoal)
open Graupel.Release.Up (serve_note)
open scoped ENNReal
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

theorem judge_via (r : (z : Z) → Prog Z' V' (V z)) (ora f) (s : (Conf F T N × σ) × List Entry) :
    (judge F T N ora f s).via r = judge F T N (fun z => (ora z).via r) f s := Graupel.Release.Marks.Up.judge_via ..
theorem changed_eq (strict) : Tamper.Strong.ideal F T N C strict = Game.on Cell.dist (begun F T N C cell [])
    (hosted F T N C (hosting F T N cell (Graupel.listing F C cell freshly))) (ended F T N (last1 F T N strict) false) := by
  refine (noting_eq F T N C _ _ _ _ _ _
    fun f s => (Graupel.Release.Marks.ideal F T N C strict).last f (s.1, Tamper.Strong.blank s.2)).trans ?_
  unfold Game.on
  congr 1
  · exact funext fun x => funext fun s => (hosted_via ..).symm
  · exact funext fun f => funext fun s => (ended_via ..).symm
theorem ideal_eq (strict) : ideal F T N C strict = Game.on Cell.dist (shown F T N C cell [])
    (picked F T N C (hosting F T N cell (Graupel.listing F C cell freshly)))
    fun a s => ended F T N (last1 F T N strict) false a s.2 := by
  have e := changed_eq F T N C strict
  unfold Tamper.Strong.ideal at e
  unfold ideal twice
  refine (drawn_eq _ _ (fun (c : Choice) s => c.draw s.2.1.1) (renew F T N) e hide (fun _ => ?_) ?_).trans ?_
  · refine (mm ..).trans (Eq.symm ?_); exact mm ..
  · exact .rfl
  unfold Game.on
  congr 1
  exact funext fun x => funext fun s => (choosing_via ..).symm

/-! ## The real game -/
def real (A : Adversary F T N) : Prog Oracle Oracle.Ans Bool :=
  kept F T N C call () (hosting F T N call (direct F)) A >>= fun y => ended F T N (judge F T N call) false y.1 y.2
theorem forge_le (A : Adversary F T N) :
    beyond F T N C A ≤ (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map, real, ← play_kept]
  refine le_of_eq_of_le (congrArg (lazy _ · _ true) (show _ = Hop.play
    ((fun y => (hide y.1, false, (false, y.2), [])) <$> Tamper.opening F T N C) (answer F T N C Opens)
    (fun f s => (fun b : Prop => decide ((s.2.1.1 ∧ Short s.2.1.2.1) ∧ b)) <$>
      beyondGoal F T N (Tamper.Strong.blank s.2.2) f s.2.1.2.2) A by
      simp only [Hop.play, course, then_map, map_then, map_twice]
      exact bind_congr fun _ => bind_congr fun _ => congrArg (· <$> _) (funext fun _ => by congr))) ?_
  refine lazy_of_fixed _ fun g => play_le g (fun s t => Same F T N s.2 t.2 ∧ t.1.isNone = s.1 ∧ (s.1 = false → s.2.1.1 = false ∧ s.2.2 = []))
    (fun G G' le => ?_) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · rw [IdealKeygen.Top.shown, begun, via_self, fixed_map, fixed_map, fixed_map, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨⟨rfl, rfl, rfl, by simp⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨b, s⟩ := s; obtain ⟨b', t⟩ := t; obtain ⟨e, rfl, early⟩ := e
    dsimp only at e early ⊢
    cases b'
    · rcases x with x | c
      · simp only [answer, choosing, Option.isNone_none, true_or, if_true]
        rw [fixed_map, fixed_map, avg_map, avg_map]
        exact same_step F T N C g x s t _ _ e fun r s' t' v => le r (true, s') (none, t') ⟨v, rfl, nofun⟩
      · exact (avg_pure ..).trans_le ((le _ (true, s) (none, t) ⟨e, rfl, nofun⟩).trans_eq (avg_pure ..).symm)
    obtain ⟨⟨b, κ, s⟩, n⟩ := s; obtain ⟨b', ⟨κ', _⟩, _⟩ := t; obtain ⟨rfl, en, -, e⟩ := e
    obtain ⟨rfl, rfl⟩ : b = false ∧ n = [] := early rfl
    obtain ⟨rfl, rfl⟩ : b' = none ∧ κ' = κ := e
    dsimp only at en; subst en
    have same : Same F T N ((false, κ', s), []) (none, (κ', s, ()), []) := ⟨rfl, rfl, rfl, by simp⟩
    rcases x with x | c
    swap
    · refine (congrArg (avg · G) (fixed_map ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') (fixed_map ..)).symm)
      rw [avg_map, avg_map]
      exact avg_le_avg fun k _ => le _ (true, (false, k, fillConfig F T N (bodies k) s), []) (none, none, (k, _, ()), [])
        ⟨⟨rfl, rfl, rfl, by simp⟩, rfl, nofun⟩
    rcases x with (z | _ | _ | _) | d
    all_goals simp only [answer, choosing, hosted, Tamper.Release.answer, Tamper.answer, Move.isOracle, Sum.elim_inl, Sum.elim_inr,
      Option.isNone_some, Bool.false_eq_true, or_true, or_false, if_true, if_false]
    all_goals exact (avg_pure ..).trans_le ((le _ (false, _) (some (), _) ⟨same, rfl, fun _ => ⟨rfl, rfl⟩⟩).trans_eq (avg_pure ..).symm)
  · obtain ⟨_, ⟨b, κ, s⟩, n⟩ := s; obtain ⟨_, b', ⟨κ', _⟩, _⟩ := t; obtain ⟨⟨rfl, en, -, e⟩, -⟩ := e
    dsimp only at en e; subst en
    by_cases ok : b = true ∧ Short κ
    · obtain ⟨rfl, ok⟩ := ok
      obtain rfl : b' = _ := e
      simp [ended, judge, Graupel.Release.Marks.Up.judge, via_self, ok]
    · refine le_of_eq_of_le ?_ zero_le
      rw [fixed_map, map_true]
      simp only [ok, false_and, decide_false, indB, Bool.false_eq_true, if_false, avg_const]

/-! ## The keys of honest pairs -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary F T N) : Prog Z V Bool :=
  kept F T N C ora () (hosting F T N ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) A >>=
    fun y => ended F T N (judge F T N ora) false y.1 y.2
theorem routed_via (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C ora hidden A).via r = routed F T N C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, Hop.via_bind, kept_via, ended_via, judge_via, hosting_via, Hop.via_map]
  refine congrArg (fun a => kept F T N C _ () (hosting F T N _ a) A >>= _) ?_
  funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary F T N) : (toPrf F T N C).run A () =
    aside Oracle.dist (routed F T N C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  have e : Tamper.Strong.toPrf F T N C = _ :=
    noting_eq F T N C _ _ _ _ _ _ (judge F T N fun z => call (Sum.inr z))
  unfold toPrf
  dsimp only
  rw [drawn_eq _ _ (fun (c : Choice) s => c.draw s.2.1.1) (renew F T N) e hide (fun _ => rfl) ?_]
  swap; · exact .rfl
  refine congrArg (aside _) ((play_kept F T N C _ _ _ (ended F T N (judge F T N _) false) A).trans ?_)
  unfold routed Graupel.toPrf
  dsimp only
  congr 3
theorem alike_le (K : Party × Party → Key) (g p) (s t : Option Unit × Noted F T N Unit) (h : s.1 = t.1 ∧ Alike F T N C K s.2 t.2) :
    val (fun x s => fixed g (picked F T N C (hosting F T N call (direct F)) x s))
      (fun a s => fixed g (ended F T N (judge F T N call) false a s.2) true) p s ≤
    val (fun x s => fixed g (picked F T N C (hosting F T N call fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x s))
      (fun a s => fixed g (ended F T N (judge F T N call) false a s.2) true) p t := by
  refine val_le_rel (fun s t => s.1 = t.1 ∧ Alike F T N C K s.2 t.2) (fun a s t h => ?_)
    (choosing_step _ _ g _ (Tamper.Release.Top.alike_step F T N C K g) fun c s t h => ?_) p s t h
  swap; · exact ⟨congrArg c.draw h.2.1, fun κ => ⟨rfl, alike_renew F T N C K κ s t h⟩⟩
  refine ended_le F T N g h.2.1 (le_of_eq ?_)
  simp only [judge, Graupel.Release.Marks.Up.judge, beyondGoal, h.2.2.2.1.1, h.2.2.2.2.2]
theorem real_le (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrf F T N C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, keys, own, id, deal⟩ := Tamper.Top.opening_eq F T N C
  simp only [real, routed, kept, begun, deal, via_self, map_then, then_map, then_assoc, map_twice, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t h) := (alike_le F T N C K g p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (hide ((keys x).table, f))) (funext fun i => ?_)) _ _ ⟨rfl, rfl, rfl,
    ⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩, fun i h => ?_, rfl⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
theorem prf_false (A : Adversary F T N) : (prf F false).chance (fun _ => (toPrf F T N C).run A ()) =
    (lazy Cell.dist (routed F T N C cell Out.tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Common.Hop.Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
abbrev checked := ended F T N (Tamper.Strong.Top.checked F T N) false
theorem routed_staged (hidden A) : routed F T N C cell hidden A =
    staged F T N C hidden A >>= fun y => ended F T N (judge F T N cell) false y.1 y.2 := by
  rw [routed, ← kept_onto F T N C (h := hosting F T N cell (Graupel.listing F C cell hidden)) (fun _ => ()) ?_ cell [] A, map_then]
  · rfl
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · exact map_twice ..
  · rw [hosting_step, hosting_step]
    split_ifs
    · rw [← serve_onto (H := Graupel.listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l, map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
theorem hashes (A : Adversary F T N) : (lazy Cell.dist (routed F T N C cell Out.tabled A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (staged F T N C Out.tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal +
      collision F ((toCollision F T N C).run A ()) := by
  rw [collision, odds, fixed_map, toCollision_run, fixed_aside, raise_lower, ← lazy_map, routed_staged,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  rw [then_map]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine Hyb.avg_mono _ fun r => ?_
  obtain ⟨f, _ | _ | _, ⟨κ, c, l⟩, n⟩ := r
  · exact le_self_add
  · exact (ended_lost ..).trans_le zero_le
  by_cases h : Apart F l
  · exact le_add_right (ended_le F T N g rfl (by
      simp only [Tamper.Strong.Top.checked, Graupel.Release.Marks.Up.checked, h, decide_true, Bool.and_true]
      exact (congrArg (fixed g · true) (id_map _).symm).le))
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem checked_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (ideal F T N C false).chance A := by
  rw [ideal_eq, chance_on, play_kept]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ended_le F T N g rfl (le_of_eq ?_)
  simp only [last1, Graupel.Release.Marks.Up.last1, Mu.closing, fixed_bind, bind_true]
  simp only [Tamper.Strong.Top.checked, Graupel.Release.Marks.Up.checked, Graupel.Release.Marks.Up.judge, Bool.false_eq_true,
    false_imp_iff, and_true, avg_const, fixed_map, map_true, PMF.map_comp]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Apart F r.2.2.1.2.2)) = PMF.pure (decide b && decide (Apart F r.2.2.1.2.2)) true
  cases (decide b && decide (Apart F r.2.2.1.2.2)) <;> simp [indB]
theorem freshen_run (A : Adversary F T N) :
    (staged F T N C Out.tabled A >>= fun r => checked F T N r.1 r.2).via (freshen Cell.dist cellKey) =
      staged F T N C freshly A >>= fun r => checked F T N r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (Out.tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  simp only [Hop.via_bind, kept_via, ended_via, hosting_via, listing_via, Tamper.Strong.Top.checked, Graupel.Release.Marks.Up.checked,
    Hop.via_map, Graupel.Release.Marks.Up.judge_via, e₁, e₂]
  rfl
theorem coins_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C Out.tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (staged F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have last (r : Forgery types × Noted F T N (Seen E)) (l) : (checked F T N r.1 r.2).serve (note cellKey) l =
      (·, l) <$> checked F T N r.1 r.2 := by
    obtain ⟨f, _ | b, s⟩ := r
    · rfl
    simp only [ended, Option.elim, Tamper.Strong.Top.checked, Graupel.Release.Marks.Up.checked, Graupel.Release.Marks.Up.judge,
      Proof.Text.serve_map, note_cell, map_twice]
  conv_lhs => rw [← serve_note (staged F T N C Out.tabled A), map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F T N C g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.IdealKeygen.Strong.Top
namespace Graupel.IdealKeygen.Strong
open Graupel.IdealKeygen.Strong.Top
theorem outer_le : Outer := fun _ F T N C A _ _ _ => by
  have real := (forge_le F T N C A).trans (real_le F T N C A)
  have swap : (prf F true).chance (fun _ => (toPrf F T N C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N C).run A ()) + advantage (prf F) ((toPrf F T N C).run A ()) :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false F T N C A
  have hash := hashes F T N C A
  have coins := coins_le F T N C A
  have last := checked_le F T N C A
  unfold outer
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.IdealKeygen.Strong
