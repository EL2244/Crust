import Graupel.Turns.Crew.Proof.Pass.Random
import Graupel.Turns.Keys.Proof.FormZero.Runs
/-! # After key generation, form 0 by turns: random functions in place of the PRF -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Prf
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc lazy_of_fixed fixed_sample)
open Graupel.Proof.Hops.Tool
open Graupel.Turns.Crew (Sizes Answers Paired PairCall Approval Direction Point Cells withKeys pairPrf approvalPrf toPairs
  hosting_via routed_via chance_routed lazy_aside)
open Graupel.Turns.Crew.Pass (routedHost Alike passing_goal)
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
variable {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin)
  (C : Finset Party)

/-- The run of the game with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Crew.Oracle) → Prog Q R z.Ans) (answer : Answers E R) (A : Forger F Z o) : Prog Q R Bool :=
  Runs.run (dealt F Z C) o C ora () (routedHost F Z ora answer) (noting F Z Opens)
    (fun f l g => (fun b => decide b) <$> (Crew.Pass.goal F Z l f g.1).via ora) false (fun _ u => u) A
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer A) : (run F Z o C ora answer A).via f =
    run F Z o C (fun z => (ora z).via f) (fun p x => (answer p x).via f) A := by
  simp only [run, Runs.run_via, Hop.via_map, hosting_via, via_twice, Crew.stepping]; rfl
theorem run_congr (ora : (z : Crew.Oracle) → Prog Q R z.Ans) {answer answer' : Answers E R}
    (h : ∀ p x, Paired p.id x → answer p x = answer' p x) (A) : run F Z o C ora answer A = run F Z o C ora answer' A := by
  refine congrArg (Runs.run _ o C ora () · _ _ _ _ A) (funext fun x => funext fun ⟨g, u⟩ => ?_)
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
theorem forge_le_run (A : Forger F Z o) : forge F Z o C Opens A ≤
    (lazy Crew.Oracle.dist (run F Z o C call (fun p => Crew.primitives F p.keys) A) (fun _ => none) true).toReal := by
  rw [forge, Runs.chance_eq, run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  rw [Runs.fixed_run, Runs.fixed_run]
  refine avg_le_avg fun y _ => Runs.hosted_le o (Rel := Eq) (fun _ _ _ e => by rw [e]) ?_ (fun _ _ _ e => by rw [e])
    (fun _ _ _ _ e => by rw [e]) (fun _ _ _ _ e => by rw [e, via_self]) rfl _ _ _ rfl
  rintro x ⟨c, _⟩ _ G G' rfl le
  rw [Crew.answer_eq, fixed_map]
  exact avg_le_avg fun y _ => le _ _ _ rfl
variable {F Z C} {K : Party × Party → Key} {c c' : Crew.Conf F Z × Unit} (h : Alike F Z C K c c')
include h
theorem alike_noting (κ) : noting F Z Opens κ c.1 = noting F Z Opens κ c'.1 := by
  have same (j) : ∃ k, c.1.state j = { (c'.1.state j : State E) with
      secrets := { (c'.1.state j : State E).secrets with keys := k } } := by
    by_cases m : j ∈ C
    · exact ⟨_, h.2 j m⟩
    · obtain ⟨p, k, run, batch, et, es, -⟩ := h.1.2.2 j m
      exact ⟨k, by rw [es, et]⟩
  exact Runs.noting_congr (fun j => (same j).imp fun _ e => by rw [e]) (fun j _ _ _ _ _ => by obtain ⟨k, e⟩ := same j; rw [e]) κ
theorem alike_filled (b) : Alike F Z C K ((dealt F Z C).filled b c.1, c.2) ((dealt F Z C).filled b c'.1, c'.2) := by
  refine ⟨⟨congrArg (fun w : Log (Crew.scheme F Z) => { w with pub := IdealKeygen.fill b w.pub }) h.1.1, h.1.2.1, fun i m => ?_⟩,
    fun j m => congrArg (IdealKeygen.fillState b) (h.2 j m)⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := h.1.2.2 i m
  refine ⟨{ p with table := IdealKeygen.fill b p.table }, k, run, batch, congrArg (IdealKeygen.fillState _) et,
    congrArg (IdealKeygen.fillState _) es, fun y u => (ans y u).trans ?_⟩
  rcases y with (_ | _ | _) | (_ | _) <;> rfl
theorem alike_changed (d κ) : Alike F Z C K ((dealt F Z C).changed d κ c.1, c.2) ((dealt F Z C).changed d κ c'.1, c'.2) := by
  refine ⟨⟨congrArg (fun w : Log (Crew.scheme F Z) => { w with pub := d.table w.pub }) h.1.1, h.1.2.1, fun i m => ?_⟩,
    fun j m => congrArg ((dealt F Z C).change d κ j) (h.2 j m)⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := h.1.2.2 i m
  let new := d.state F.toPrimitives (Z.f + 1) Z.N C (ringElement κ.ok) i
  refine ⟨(new ⟨p, run, batch⟩).secrets, fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else k j, run, batch,
    congrArg new et, congrArg new es, fun y u => ?_⟩
  have := ans y u
  rcases y with (_ | _ | ⟨j, y⟩) | (_ | ⟨j, y⟩) <;> try rfl
  all_goals simp only [new, Crew.primitives, Graupel.primitives, withKeys, Crew.routed, keyed, Tamper.Change.state, m, false_or,
    Hop.via_pure] at this ⊢
  all_goals split_ifs at this ⊢
  exacts [rfl, this, rfl, this]
omit h
variable (F Z C)
theorem run_le_keys (A : Forger F Z o) :
    lazy Crew.Oracle.dist (run F Z o C call (fun p => Crew.primitives F p.keys) A) (fun _ => none) true ≤
      avg (unif (Party × Party → Key)) fun K => lazy Crew.Oracle.dist (run F Z o C call (withKeys F C K) A) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Crew.Oracle Crew.Oracle.Ans Bool) :
      avg q (fun b => lazy Crew.Oracle.dist (f b) (fun _ => none) true) =
      lazy Crew.Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  obtain ⟨X, pre, keys, own, id, deal⟩ := Runs.dealer_eq F.toPrimitives (Z.f + 1) Z.N
  have start : (dealt F Z C).deal = _ <$> Prog.via _ (Tamper.dealer ..) := rfl
  simp only [run, fixed_bind _ (sample _), fixed_sample, bind_true, Runs.fixed_run]
  simp only [Dealt.opening, start, deal, Hop.via_bind, Hop.via_map, via_sample, via_self, fixed_map, fixed_bind _ (Prog.via _ pre),
    fixed_sample, avg_map, Hyb.avg_bind', Function.comp_def]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  refine Runs.hosted_le o (Rel := Alike F Z C K) (fun _ _ _ h => alike_noting h _) (Crew.Pass.alike_move F Z C K g)
    (fun _ _ _ h => alike_filled h _) (fun _ _ _ _ h => alike_changed h ..)
    (fun a l s t h => by simp only [Crew.Pass.goal, Model.forged, h.1.1, le_refl])
    (congrArg (fun f => A ((dealt F Z C).hide ((keys x).table, f))) (funext fun i => ?_)) _ _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y u => ?_⟩⟩, fun i h => ?_⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with (_ | _ | ⟨j, y⟩) | (_ | ⟨j, y⟩) <;> try rfl
    · simp only [Crew.primitives, Graupel.primitives, withKeys, Crew.routed, keyed, pair, id, h, false_or, Hop.via_pure]
      split_ifs <;> rfl
    · simp only [Crew.primitives, withKeys, Crew.routed, pair, id, h, false_or, show y.lo = _ from u.1, show y.hi = _ from u.2]
      split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl

/-! ## The two problems -/
theorem pair_run (A : Forger F Z o) : (toPairPrf F Z o C).run A () = aside Crew.Oracle.dist
    (run F Z o C (fun z => call (Sum.inr z)) (Crew.routed F C (fun z => call (Sum.inr z))
      (fun c => call (Sum.inl ((c.1, .inl c.2) : PairCall))) fun x => (F.approve · x) <$>
        call (R := Two PairCall.Ans Crew.Oracle.Ans) (Sum.inl (((x.lo, x.hi), .inr x.toDirection) : PairCall))) A) :=
  Runs.playing_run ..
theorem approval_run (A : Forger F Z o) : (toApprovalPrf F Z o C).run A () =
    aside (V' := Two Crew.Oracle.Ans PrfCall.Ans) (fun | .inl z => Crew.Oracle.dist z | .inr c => PrfInput.dist c.2)
    (run F Z o C (R := Two (fun _ : Approval => Key) (Two Crew.Oracle.Ans PrfCall.Ans)) (fun z => call (Sum.inr (Sum.inl z)))
      (Crew.routed F C (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c))) fun x => call (Sum.inl x)) A) :=
  Runs.playing_run ..
theorem le_pair (A : Forger F Z o) : forge F Z o C Opens A ≤ (pairPrf F true).chance fun _ => (toPairPrf F Z o C).run A () := by
  refine (forge_le_run F Z o C A).trans ?_
  rw [Crew.pair_true, pair_run]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)) ((run_le_keys F Z o C A).trans_eq ?_)
  simp only [Out.fixed_side, run_via, routed_via, Hop.via_map, via_call, Out.settle]
  rfl
theorem pair_false (A : Forger F Z o) : (pairPrf F false).chance (fun _ => (toPairPrf F Z o C).run A ()) =
    (approvalPrf F true).chance fun _ => (toApprovalPrf F Z o C).run A () := by
  have e := chance_routed (R := fun _ : Approval => Key) (fun _ : Direction => unif Key)
    (fun x => (F.approve · x) <$> call x.toDirection) ((toApprovalPrf F Z o C).run A ())
  simp only [map_twice] at e
  rw [approvalPrf, e, pairPrf, chance_routed, pair_run, approval_run, lazy_aside, lazy_aside,
    ← Moment.tables.1 _ _ _ (Two (fun _ => Key) (Two Crew.Oracle.Ans PrfCall.Ans)) (Two PairCall.Ans Crew.Oracle.Ans) _
      (laws PairCall.dist Crew.Oracle.dist) toPairs (fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id) _ ?_ ?_]
  · simp only [run_via, routed_via]; rfl
  · rintro (_ | _ | ⟨_, _⟩) (_ | _ | ⟨_, _⟩) h <;> simp_all [toPairs]
  · rintro (_ | _ | _) <;> exact PMF.map_id _
def pointed (A : Forger F Z o) : Prog Point Point.Ans Bool :=
  run F Z o C Point.ora (Crew.routed F C Point.ora Point.hidden fun x => call (Point.approval x)) A
theorem approval_false (A : Forger F Z o) : (approvalPrf F false).chance (fun _ => (toApprovalPrf F Z o C).run A ()) =
    (lazy Point.dist (pointed F Z o C A) (fun _ => none) true).toReal := by
  rw [approvalPrf, chance_routed, approval_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two (fun _ => Key) (Two Crew.Oracle.Ans PrfCall.Ans)) Point.dist _ Point.problem
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z o C A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z o C _ (fun p x h => ?_) A)
      (congrArg (run F Z o C · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _) <;> try rfl
    obtain ⟨rfl, rfl⟩ := h; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.problem]
  · intro c; cases c <;> exact PMF.map_id _
theorem pointed_tabled (A : Forger F Z o) : (lazy Point.dist (pointed F Z o C A) (fun _ => none) true).toReal =
    (tabled F Z o C (Crew.Pass.passing F Z) false).chance A := by
  refine Eq.trans ?_ (Runs.chance_gameOf ..).symm
  rw [← Moment.tables.1 _ _ _ Point.Ans Cells.Ans Point.dist Cells.dist Point.cell
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z o C A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal)
      (Eq.trans (b := run F Z o C Crew.oracles (Crew.answers F C false) A) ?_ ?_)
    · congr 1
      · funext z; cases z <;> rfl
      · funext p x
        unfold Crew.answers
        congr 1
        · funext z; cases z <;> rfl
        · funext c; rcases c with ⟨_, _ | _ | ⟨_, _, u, _⟩⟩ <;> first | rfl | (cases u <;> rfl)
    · refine congrArg (Runs.run _ o C _ () _ _ · _ _ A) (funext fun f => funext fun l => funext fun g => ?_)
      simp only [passing_goal, via_twice, via_call]; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.cell]
  · intro c; cases c <;> exact PMF.map_id _
end Prf
open Crew (pairPrf approvalPrf) in
theorem random_functions : Random := fun _ F Z o C A => by
  have a := Prf.le_pair F Z o C A
  have b := Prf.pair_false F Z o C A
  have c := (Prf.approval_false F Z o C A).trans (Prf.pointed_tabled F Z o C A)
  have d := le_abs_self ((pairPrf F true).chance (fun _ => (toPairPrf F Z o C).run A ()) -
    (pairPrf F false).chance fun _ => (toPairPrf F Z o C).run A ())
  have e := le_abs_self ((approvalPrf F true).chance (fun _ => (toApprovalPrf F Z o C).run A ()) -
    (approvalPrf F false).chance fun _ => (toApprovalPrf F Z o C).run A ())
  unfold advPrfs advantage
  linarith
end Graupel.Turns.Keys.FormZero
