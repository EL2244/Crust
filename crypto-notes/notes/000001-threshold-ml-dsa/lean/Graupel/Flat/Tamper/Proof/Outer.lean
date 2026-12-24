import Graupel.Flat.Tamper.Proof.OuterReal
open Common Common.Hop
/-! # Flat Graupel after a choice and a change: collisions of the hash, and fresh openers -/
noncomputable section
namespace Graupel.Flat.Tamper.Outward
open Classical Function Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Flat.Outside (Scene Hashed conf host host_step host_via verdict_via listing_via renewed ends closing cellKey risk
  risk_falls note_cell via_mapM)
open Graupel.Proof.Text (serve_kept serve_then map_twice map_then then_map lazy_of_fixed)
open Graupel.Out (note freshen read_once serve_onto avg_serve left_zero left_anti)
open Graupel.Tamper (Change Short)
open scoped ENNReal
attribute [local irreducible] Short
variable {β : Type} (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The run up to the last step, with the list of hashed inputs. -/
abbrev listed (hidden : (c : PrfCall) → Prog Cell Cell.Ans c.Ans) :=
  stage G F T N C Outside.cell (host F T N Outside.cell (listing F C Outside.cell hidden)) []
theorem routed_listed (hidden A) :
    routed G F T N C Outside.cell hidden A = listed G F T N C hidden A >>= fun r => judged F T N Outside.cell r.1 r.2 := by
  rw [routed, ← stage_onto G F T N C _ (host F T N Outside.cell (listing F C Outside.cell hidden)) (fun _ => ()) ?_ [] A, map_then]
  · rfl
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) g
  · exact map_twice ..
  · rw [host_step, host_step]
    split_ifs
    · rw [← serve_onto (H := listing F C Outside.cell hidden (g.1.2 i).secrets) (fun _ => ()) ?_ _ g.2.2, map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
abbrev checked := ended F T N (Outside.checked F T N) false
theorem listed_raise (hidden : (c : PrfCall) → Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) c.Ans) (A) :
    raise (stage G F T N C (fun z => call (Sum.inr (Sum.inl z))) (host F T N (fun z => call (Sum.inr (Sum.inl z)))
      (listing F C (fun z => call (Sum.inr (Sum.inl z))) hidden)) [] A) = listed G F T N C (fun c => raise (hidden c)) A := by
  simp only [raise, stage_via, host_via, listing_via]
  rfl
theorem hashes (A : Keygen.Adversary G F T N) :
    (lazy Cell.dist (routed G F T N C Outside.cell Outside.tabled A) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (listed G F T N C Outside.tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal +
        collision F ((toCollision G F T N C).run A ()) := by
  let find (l : Hashed E) := (l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2
  have e : fixed (fun e => e.elim) ((toCollision G F T N C).run A ()) = lazy Cell.dist (listed G F T N C Outside.tabled A >>= fun r =>
      ended F T N (fun _ g => pure (find g.2.2)) none r.1 r.2) fun _ => none := by
    unfold toCollision
    dsimp only
    rw [replaying_eq]
    refine (fixed_aside ..).trans (congrArg (lazy _ · _) ((congrArg raise (play_stage ..)).trans ((raise_bind ..).trans ?_)))
    exact congrArg₂ _ (listed_raise ..) (funext fun ⟨_, _, b, _⟩ => by cases b <;> rfl)
  rw [collision, odds, fixed_map]
  erw [e, ← lazy_map]
  rw [routed_listed, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  erw [then_map _ (listed G F T N C Outside.tabled A)]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases h : Apart F r.2.2.2.2.2
  · refine le_add_right (ended_le F T N g rfl ?_)
    simp only [Outside.checked, h, decide_true, Bool.and_true]
    exact (congrArg (fixed g · true) (id_map _).symm).le
  obtain ⟨a, c, _ | _ | _, s⟩ := r
  · exact le_add_right le_rfl
  · exact le_add_right (by simp [judged, ended])
  refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
  simp only [Apart, not_forall] at h
  obtain ⟨a, ha, b, hb, hit, ne⟩ := h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
    ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
  exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
    (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)

/-! ## Fresh openers -/
theorem repeats (g) (A : Keygen.Adversary G F T N) : avg (fixed g ((listed G F T N C Outside.tabled A).serve (note cellKey) []))
    (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  have first : (begun F T N C Outside.cell ([] : Hashed E)).serve (note cellKey) [] = (·, []) <$> begun F T N C Outside.cell [] := by
    rw [begun, Outside.opening, Proof.Text.serve_map, Proof.Text.serve_map, note_cell]; simp only [map_twice]
  rw [listed, stage, serve_then, first, map_then, fixed_bind, Hyb.avg_bind', begun, Outside.opening, map_twice, fixed_map, avg_map]
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e (p : Prog _ (Keygen.Reply G F T N) (Forgery types)) (s) := avg_serve g (Law.nest (both G F T N C Outside.cell (host F T N Outside.cell
    (listing F C Outside.cell Outside.tabled))) (note cellKey)) (fun r => indB !decide r.2.2.Nodup) p (s, [])
  simp only [Law.serve_serve, fixed_map, avg_map] at e
  refine (le_of_eq (e ..)).trans ((val_le_falls (fun s => risk F T N (s.1.2.2, s.2)) (fun a s => ?_) (fun x s => ?_) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · simp [h.1, indB]
    · exact Hyb.ind_le _
  · rcases x with (x | d) | c <;> simp only [Law.nest, both] <;> split_ifs
    any_goals exact (avg_pure ..).le
    · refine le_of_eq_of_le ?_ (risk_falls F C T N g x (s.1.2.2, s.2))
      simp only [Law.nest, Proof.Text.serve_map, fixed_map, avg_map]
      rfl
    · refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg fun _ _ => ?_).trans_eq (avg_const ..))
      exact ((avg_pure ..).trans rfl).le
  · exact (if_pos ⟨List.nodup_nil, Nat.zero_le _⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
theorem coins_le (A : Keygen.Adversary G F T N) :
    (lazy Cell.dist (listed G F T N C Outside.tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (listed G F T N C renewed A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have fresh : (listed G F T N C Outside.tabled A >>= fun r => checked F T N r.1 r.2).via (freshen Cell.dist cellKey) =
      listed G F T N C renewed A >>= fun r => checked F T N r.1 r.2 := by
    have e₁ : (fun z => (Outside.cell z).via (freshen Cell.dist cellKey)) = Outside.cell := funext fun z => via_call ..
    have e₂ : (fun c => (Outside.tabled c).via (freshen Cell.dist cellKey)) = renewed := funext fun c => (via_call ..).trans (by
      rcases c with ⟨_, _ | ⟨_, _, _ | _, _⟩⟩ <;> rfl)
    simp only [Hop.via_bind, stage_via, host_via, listing_via, ended_via, Outside.checked, Hop.via_map, verdict_via, e₁, e₂]
    rfl
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← fresh]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have plain : Prod.fst <$> (listed G F T N C Outside.tabled A).serve (note cellKey) [] = listed G F T N C Outside.tabled A := by
    have := serve_onto (H := note (V := Cell.Ans) cellKey) (h := fun z u => (·, u) <$> call z) (fun _ => ()) (fun _ _ => rfl)
      (listed G F T N C Outside.tabled A) []
    rw [serve_kept (r := call) (s := ()) fun _ => rfl, via_self] at this
    simpa only [map_twice, id_map'] using congrArg (Prod.fst <$> ·) this
  have last (r : Forgery types × Stage F T N (Hashed E)) (l) :
      (checked F T N r.1 r.2).serve (note cellKey) l = (·, l) <$> checked F T N r.1 r.2 := by
    obtain ⟨a, c, _ | b, s⟩ := r
    · rfl
    simp only [checked, ended, Option.elim, Outside.checked, verdict, Proof.Text.serve_map, note_cell, map_twice]
  conv_lhs => rw [← plain, map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats G F T N C g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))

/-! ## The game with random functions -/
def onCells (strict : Bool) : Game (Given E) (Keygen.Reply G F T N) (Forgery types) :=
  .on Cell.dist (begun F T N C Outside.cell []) (both G F T N C Outside.cell (host F T N Outside.cell (listing F C Outside.cell renewed)))
    (ended F T N (ends F T N strict) false)
theorem randomised_eq (strict : Bool) : randomised G F T N C strict = onCells G F T N C strict := by
  let r (z : Cell) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr z)
  have e₁ : (fun z => (Outside.cell z).via r) = fun z => call (Sum.inr (Sum.inl z)) := rfl
  have e₂ : (fun c => (renewed c).via r) = freshly := funext fun c => by rcases c with ⟨_, _ | ⟨_, _, _ | _, _⟩⟩ <;> rfl
  refine (replaying_eq ..).trans ?_
  unfold onCells Game.on lower
  congr 1
  · funext x s
    refine Eq.trans ?_ (both_via G F T N C _ _ r x s).symm
    simp only [host_via, listing_via, e₁, e₂]
  · funext f g
    refine Eq.trans ?_ (ended_via F T N r _ _ f g).symm
    simp only [ends, closing, Hop.via_bind, verdict_via, via_mapM, Hop.via_pure]
    rfl
theorem checked_le (A : Keygen.Adversary G F T N) :
    (lazy Cell.dist (listed G F T N C renewed A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (randomised G F T N C false).chance A := by
  rw [randomised_eq, onCells, chance_on, play_stage]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ended_le F T N g rfl (le_of_eq ?_)
  simp only [Outside.checked, ends, closing, fixed_bind, bind_true, Bool.false_eq_true, false_imp_iff, and_true, avg_const,
    fixed_map, map_true]
  refine congrArg _ (funext fun b => ?_)
  cases (b && decide (Apart F r.2.2.2.2.2))
  exacts [(PMF.pure_apply_of_ne false true nofun).symm, (PMF.pure_apply_self _).symm]
end Outward
open Outward in
theorem outer_holds : Outer := fun G _ F T N C A _ _ _ => by
  have real := (forge_le G F T N C A).trans (real_le G F T N C A)
  have swap : (prf F true).chance (fun _ => (toPrf G F T N C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf G F T N C).run A ()) + advantage (prf F) ((toPrf G F T N C).run A ()) :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false G F T N C A
  have hash := hashes G F T N C A
  have coins := coins_le G F T N C A
  have last := checked_le G F T N C A
  unfold outer collides
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Flat.Tamper
