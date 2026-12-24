import Graupel.Turns.Keys.Proof.FormZero.Random
import Graupel.Turns.Keys.Strong.Proof.Zero.Values
/-! # After key generation, the strong forms of form 0 by turns: random functions in place of the PRF -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero.Prf
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc lazy_of_fixed fixed_sample)
open Graupel.Proof.Hops.Tool
open Graupel.Turns.Crew (Sizes Answers Paired PairCall Approval Direction Point Cells withKeys pairPrf approvalPrf toPairs
  hosting_via routed_via chance_routed lazy_aside)
open Graupel.Turns.Crew.Pass (routedHost Alike)
open Graupel.Tamper.Release (Opens)
open FormZero (dealt noting)
open FormZero.Prf (alike_noting alike_filled alike_changed)
open scoped ENNReal
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin)
  (C : Finset Party) (win : Aim F Z α)

/-- The run of the game with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Crew.Oracle) → Prog Q R z.Ans) (answer : Answers E R) (A : Caller F Z o α) : Prog Q R Bool :=
  FormZero.Runs.run (dealt F Z C) o C ora () (routedHost F Z ora answer) (noting F Z Opens)
    (fun a l g => (fun b => decide b) <$> (win l a g.1).via ora) false (fun _ u => u) A
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer A) : (run F Z o C win ora answer A).via f =
    run F Z o C win (fun z => (ora z).via f) (fun p x => (answer p x).via f) A := by
  simp only [run, FormZero.Runs.run_via, Hop.via_map, hosting_via, via_twice, Crew.stepping]; rfl
theorem run_congr (ora : (z : Crew.Oracle) → Prog Q R z.Ans) {answer answer' : Answers E R}
    (h : ∀ p x, Paired p.id x → answer p x = answer' p x) (A) : run F Z o C win ora answer A = run F Z o C win ora answer' A := by
  refine congrArg (FormZero.Runs.run _ o C ora () · _ _ _ _ A) (funext fun x => funext fun ⟨g, u⟩ => ?_)
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · rw [routedHost, routedHost, Crew.hosting_step, Crew.hosting_step]
    cases e : Crew.input Z (g.state i : State E).secrets x with
    | none => rfl
    | some y =>
      have := (Crew.paired_step Z (g.state i) r (x := y) fun z u => Crew.input_noSign Z (u ▸ e)).via_eq (h _)
      simp only [Option.elim, Crew.stepping, this]; rfl
  · rfl
  · exact x.elim

/-! ## The real game, and the keys of honest pairs -/
theorem chance_le_run (A : Caller F Z o α) : chance F Z o C Opens win A ≤
    (lazy Crew.Oracle.dist (run F Z o C win call (fun p => Crew.primitives F p.keys) A) (fun _ => none) true).toReal := by
  rw [chance, FormZero.Runs.chance_eq, run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  rw [FormZero.Runs.fixed_run, FormZero.Runs.fixed_run]
  refine avg_le_avg fun y _ => FormZero.Runs.hosted_le o (Rel := Eq) (fun _ _ _ e => by rw [e]) ?_ (fun _ _ _ e => by rw [e])
    (fun _ _ _ _ e => by rw [e]) (fun _ _ _ _ e => by rw [e, via_self]) rfl _ _ _ rfl
  rintro x ⟨c, _⟩ _ G G' rfl le
  rw [Crew.answer_eq, fixed_map]
  exact avg_le_avg fun y _ => le _ _ _ rfl
theorem run_le_keys (log : ∀ l a (c c' : Crew.Conf F Z), c.log = c'.log → win l a c = win l a c') (A : Caller F Z o α) :
    lazy Crew.Oracle.dist (run F Z o C win call (fun p => Crew.primitives F p.keys) A) (fun _ => none) true ≤
      avg (unif (Party × Party → Key)) fun K => lazy Crew.Oracle.dist (run F Z o C win call (withKeys F C K) A) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Crew.Oracle Crew.Oracle.Ans Bool) :
      avg q (fun b => lazy Crew.Oracle.dist (f b) (fun _ => none) true) =
      lazy Crew.Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  obtain ⟨X, pre, keys, own, id, deal⟩ := FormZero.Runs.dealer_eq F.toPrimitives (Z.f + 1) Z.N
  have start : (dealt F Z C).deal = _ <$> Prog.via _ (Tamper.dealer ..) := rfl
  simp only [run, fixed_bind _ (sample _), fixed_sample, bind_true, FormZero.Runs.fixed_run]
  simp only [Dealt.opening, start, deal, Hop.via_bind, Hop.via_map, via_sample, via_self, fixed_map, fixed_bind _ (Prog.via _ pre),
    fixed_sample, avg_map, Hyb.avg_bind', Function.comp_def]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  refine FormZero.Runs.hosted_le o (Rel := Alike F Z C K) (fun _ _ _ h => alike_noting h _) (Crew.Pass.alike_move F Z C K g)
    (fun _ _ _ h => alike_filled h _) (fun _ _ _ _ h => alike_changed h ..)
    (fun a l s t h => by rw [log l a _ _ h.1.1])
    (congrArg (fun f => A ((dealt F Z C).hide ((keys x).table, f))) (funext fun i => ?_)) _ _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y u => ?_⟩⟩, fun i h => ?_⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with (_ | _ | ⟨j, y⟩) | (_ | ⟨j, y⟩) <;> try rfl
    · simp only [Crew.primitives, Graupel.primitives, withKeys, Crew.routed, Graupel.keyed, pair, id, h, false_or, Hop.via_pure]
      split_ifs <;> rfl
    · simp only [Crew.primitives, withKeys, Crew.routed, pair, id, h, false_or, show y.lo = _ from u.1, show y.hi = _ from u.2]
      split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl

/-! ## The two problems -/
theorem pair_run (A : Caller F Z o α) : (toPairPrf F Z o C win).run A () = aside Crew.Oracle.dist
    (run F Z o C win (fun z => call (Sum.inr z)) (Crew.routed F C (fun z => call (Sum.inr z))
      (fun c => call (Sum.inl ((c.1, .inl c.2) : PairCall))) fun x => (F.approve · x) <$>
        call (R := Two PairCall.Ans Crew.Oracle.Ans) (Sum.inl (((x.lo, x.hi), .inr x.toDirection) : PairCall))) A) :=
  FormZero.Runs.playing_run ..
theorem approval_run (A : Caller F Z o α) : (toApprovalPrf F Z o C win).run A () =
    aside (V' := Two Crew.Oracle.Ans PrfCall.Ans) (fun | .inl z => Crew.Oracle.dist z | .inr c => PrfInput.dist c.2)
    (run F Z o C win (R := Two (fun _ : Approval => Key) (Two Crew.Oracle.Ans PrfCall.Ans)) (fun z => call (Sum.inr (Sum.inl z)))
      (Crew.routed F C (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c))) fun x => call (Sum.inl x)) A) :=
  FormZero.Runs.playing_run ..
theorem le_pair (log : ∀ l a (c c' : Crew.Conf F Z), c.log = c'.log → win l a c = win l a c') (A : Caller F Z o α) :
    chance F Z o C Opens win A ≤ (pairPrf F true).chance fun _ => (toPairPrf F Z o C win).run A () := by
  refine (chance_le_run F Z o C win A).trans ?_
  rw [Crew.pair_true, pair_run]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)) ((run_le_keys F Z o C win log A).trans_eq ?_)
  simp only [Out.fixed_side, run_via, routed_via, Hop.via_map, via_call, Out.settle]
  rfl
theorem pair_false (A : Caller F Z o α) : (pairPrf F false).chance (fun _ => (toPairPrf F Z o C win).run A ()) =
    (approvalPrf F true).chance fun _ => (toApprovalPrf F Z o C win).run A () := by
  have e := chance_routed (R := fun _ : Approval => Key) (fun _ : Direction => unif Key)
    (fun x => (F.approve · x) <$> call x.toDirection) ((toApprovalPrf F Z o C win).run A ())
  simp only [map_twice] at e
  rw [approvalPrf, e, pairPrf, chance_routed, pair_run, approval_run, lazy_aside, lazy_aside,
    ← Moment.tables.1 _ _ _ (Two (fun _ => Key) (Two Crew.Oracle.Ans PrfCall.Ans)) (Two PairCall.Ans Crew.Oracle.Ans) _
      (laws PairCall.dist Crew.Oracle.dist) toPairs (fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id) _ ?_ ?_]
  · simp only [run_via, routed_via]; rfl
  · rintro (_ | _ | ⟨_, _⟩) (_ | _ | ⟨_, _⟩) h <;> simp_all [toPairs]
  · rintro (_ | _ | _) <;> exact PMF.map_id _
def pointed (A : Caller F Z o α) : Prog Point Point.Ans Bool :=
  run F Z o C win Point.ora (Crew.routed F C Point.ora Point.hidden fun x => call (Point.approval x)) A
theorem approval_false (A : Caller F Z o α) : (approvalPrf F false).chance (fun _ => (toApprovalPrf F Z o C win).run A ()) =
    (lazy Point.dist (pointed F Z o C win A) (fun _ => none) true).toReal := by
  rw [approvalPrf, chance_routed, approval_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two (fun _ => Key) (Two Crew.Oracle.Ans PrfCall.Ans)) Point.dist _ Point.problem
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z o C win A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z o C win _ (fun p x h => ?_) A)
      (congrArg (run F Z o C win · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _) <;> try rfl
    obtain ⟨rfl, rfl⟩ := h; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.problem]
  · intro c; cases c <;> exact PMF.map_id _
theorem pointed_tabled (A : Caller F Z o α) : (lazy Point.dist (pointed F Z o C win A) (fun _ => none) true).toReal =
    (tabled F Z o C win).chance A := by
  refine Eq.trans ?_ (FormZero.Runs.chance_gameOf ..).symm
  rw [← Moment.tables.1 _ _ _ Point.Ans Cells.Ans Point.dist Cells.dist Point.cell
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z o C win A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal)
      (Eq.trans (b := run F Z o C win Crew.oracles (Crew.answers F C false) A) ?_ rfl)
    congr 1
    · funext z; cases z <;> rfl
    · funext p x
      unfold Crew.answers
      congr 1
      · funext z; cases z <;> rfl
      · funext c; rcases c with ⟨_, _ | _ | ⟨_, _, u, _⟩⟩ <;> first | rfl | (cases u <;> rfl)
  · intro a b h; cases a <;> cases b <;> simp_all [Point.cell]
  · intro c; cases c <;> exact PMF.map_id _
end Prf
open Crew (pairPrf approvalPrf) in
theorem random_functions : Random := fun form _ F Z o C A => by
  have a := Prf.le_pair F Z o C (goal F Z form) (fun l a _ _ => goal_log F Z l form a) A
  have b := Prf.pair_false F Z o C (goal F Z form) A
  have c := (Prf.approval_false F Z o C (goal F Z form) A).trans (Prf.pointed_tabled F Z o C _ A)
  have d := le_abs_self ((pairPrf F true).chance (fun _ => (toPairPrf F Z o C (goal F Z form)).run A ()) -
    (pairPrf F false).chance fun _ => (toPairPrf F Z o C (goal F Z form)).run A ())
  have e := le_abs_self ((approvalPrf F true).chance (fun _ => (toApprovalPrf F Z o C (goal F Z form)).run A ()) -
    (approvalPrf F false).chance fun _ => (toApprovalPrf F Z o C (goal F Z form)).run A ())
  unfold advantage
  linarith
end Graupel.Turns.Keys.Strong.Zero
