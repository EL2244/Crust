import Graupel.Turns.Crew.Proof.Pass.Base
import Graupel.Turns.Crew.Proof.Random
/-! # Graupel by turns, the count at a pass: random functions in place of the PRF -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

abbrev routedHost (ora : (z : Oracle) → Prog Q R z.Ans) (answer : Answers E R) : Host F Z R Unit :=
  hosting F Z (fun z _ u => (·, u) <$> ora z) (stepping Z answer)
def judge (ora : (z : Oracle) → Prog Q R z.Ans) (f : Forgery types) (g : (Conf F Z × Unit) × Noted) : Prog Q R Bool :=
  (fun b => decide b) <$> (goal F Z g.2 f g.1.1).via ora
/-- The run of the game with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Oracle) → Prog Q R z.Ans) (answer : Answers E R) (A : Adversary F Z (Forgery types)) : Prog Q R Bool :=
  Hop.play ((fun y => (y.1, (y.2, ()), [])) <$> opening F Z C fun z => ora (.inl z)) (keeping (routedHost F Z ora answer))
    (judge F Z ora) A
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer A) : (run F Z C ora answer A).via f =
    run F Z C (fun z => (ora z).via f) (fun p x => (answer p x).via f) A := by
  simp only [run, via_play, Hop.via_map, opening_via, keeping_via, hosting_via, via_twice, stepping, judge]; rfl
theorem run_congr (ora : (z : Oracle) → Prog Q R z.Ans) {answer answer' : Answers E R}
    (h : ∀ p x, Paired p.id x → answer p x = answer' p x) (A) : run F Z C ora answer A = run F Z C ora answer' A := by
  refine congrArg (fun h => Hop.play _ (keeping h) _ A) (funext fun x => funext fun ⟨g, u⟩ => ?_)
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · rw [routedHost, routedHost, hosting_step, hosting_step]
    cases e : input Z (g.state i : State E).secrets x with
    | none => rfl
    | some y =>
      have := (paired_step Z (g.state i) r (x := y) fun z u => input_noSign Z (u ▸ e)).via_eq (h _)
      simp only [Option.elim, stepping, this]; rfl
  · rfl
  · exact x.elim
theorem recorded_run {P : Type} {V : P → Type} (ν : (z : P) → PMF (V z)) (ora hidden approval) (A : Adversary F Z (Forgery types)) :
    (Release.recorded (playing F Z C (barred F Z) (R := R) ν ora hidden approval) []
      (fun x s r l => entries F Z s.1.state x r.1 ++ l) fun f s l => (fun b => decide b) <$> (goal F Z l f s.1).via ora).run A () =
      aside ν (run F Z C ora (routed F C ora hidden approval) A) :=
  congrArg (fun p => aside ν (Hop.play p _ _ A)) (map_twice ..)

/-! ## The real game, and the keys of honest pairs -/
theorem forge_le_run (A : Adversary F Z (Forgery types)) : forge F Z C A ≤
    (lazy Oracle.dist (run F Z C call (fun p => primitives F p.keys) A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Out.law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map]
  refine le_of_eq_of_le (congrArg (lazy Oracle.dist · (fun _ => none) true) (a₂ := Hop.play
    ((fun y => (y.1, y.2, [])) <$> opening F Z C fun z => call (Sum.inl z)) (answer F Z)
    (fun a g => judge F Z call a ((g.1, ()), g.2)) A) ?_) ?_
  · simp only [play, Hop.play, opening, scheme, judge, via_self, then_map, map_then, then_assoc]
  refine lazy_of_fixed _ fun g => Out.play_le g (fun s t => t = ((s.1, ()), s.2)) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [fixed_map g _ (opening ..), fixed_map g _ (opening ..), Hop.avg_map, Hop.avg_map]
    exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e
    rw [keeping, answer, fixed_map, fixed_map, answer_eq, Hop.avg_map, Hop.avg_map, Hop.avg_map]
    exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl
/-- The states agree but for the stored keys of honest parties. -/
def Alike (K : Party × Party → Key) (c c' : Conf F Z × Unit) : Prop :=
  (c.1.log = c'.1.log ∧ Keyed F Z C K c.1.log c.1.state c.2 c'.1.state c'.2) ∧ ∀ j ∈ C, c.1.state j = c'.1.state j
theorem Alike.entries {K c c'} (h : Alike F Z C K c c') : entries F Z c.1.state = entries F Z c'.1.state := by
  have same (j) : ∃ k, c.1.state j = { (c'.1.state j : State E) with
      secrets := { (c'.1.state j : State E).secrets with keys := k } } := by
    by_cases m : j ∈ C
    · exact ⟨_, h.2 j m⟩
    · obtain ⟨p, k, run, batch, et, es, -⟩ := h.1.2.2 j m
      exact ⟨k, by rw [es, et]⟩
  exact entries_congr (fun j => (same j).imp fun _ e => by rw [e]) fun j _ _ _ _ _ => by obtain ⟨k, e⟩ := same j; rw [e]
theorem alike_move (K : Party × Party → Key) (g) (x c c') (G G' : _ → ℝ≥0∞) (h : Alike F Z C K c c')
    (le : ∀ r d d', Alike F Z C K d d' → G (r, d) ≤ G' (r, d')) :
    avg (fixed g (routedHost F Z call (fun p => primitives F p.keys) x c)) G ≤
      avg (fixed g (routedHost F Z call (withKeys F C K) x c')) G' := by
  refine avg_within (mem_fixed (hosting_keeps _ _ x c) g) (mem_fixed (hosting_keeps _ _ x c') g)
    (keyed_move F Z C K g x c c' _ _ h.1 fun r d d' k => ?_)
  dsimp only
  split_ifs with a b
  exacts [le _ _ _ ⟨k, fun j m => (a j (h.1.2.1 j m)).trans ((h.2 j m).trans (b j (h.1.1 ▸ h.1.2.1 j m)).symm)⟩,
    le_top, zero_le, zero_le]
theorem run_le_keys (A : Adversary F Z (Forgery types)) :
    lazy Oracle.dist (run F Z C call (fun p => primitives F p.keys) A) (fun _ => none) true ≤
      avg (unif (Party × Party → Key)) fun K => lazy Oracle.dist (run F Z C call (withKeys F C K) A) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  obtain ⟨X, pre, table, own, id, deal⟩ := Out.deal_eq F.toPrimitives (Z.f + 1) Z.N
  simp only [run, Hop.play, opening, deal, Hop.via_bind, Hop.via_map, via_sample, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [Out.avg_serve, Out.avg_serve]
  have key {p p'} (e : p = p') (s t) (h) := (val_le_rel
    (fun c c' : (Conf F Z × Unit) × Noted => Alike F Z C K c.1 c'.1 ∧ c.2 = c'.2)
    (fin := fun a s => fixed g (judge F Z call a s) true) (fin' := fun a s => fixed g (judge F Z call a s) true)
    (fun a s t h => by simp only [judge, goal, Model.forged, h.1.1.1, h.2, le_refl])
    (keeping_le (fun _ _ h => h.entries) (alike_move F Z C K g)) p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y u => ?_⟩⟩,
      fun i h => ?_⟩, rfl⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with (_ | _ | ⟨j, y⟩) | (_ | ⟨j, y⟩) <;> try rfl
    · simp only [primitives, Graupel.primitives, withKeys, routed, keyed, pair, id, h, false_or, Hop.via_pure]
      split_ifs <;> rfl
    · simp only [primitives, withKeys, routed, pair, id, h, false_or, show y.lo = _ from u.1, show y.hi = _ from u.2]
      split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl

/-! ## The two problems -/
theorem pair_run (A : Adversary F Z (Forgery types)) : (toPairPrf F Z C).run A () = aside Oracle.dist
    (run F Z C (fun z => call (Sum.inr z)) (routed F C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl ((c.1, .inl c.2) : PairCall)))
      fun x => (F.approve · x) <$> call (R := Two PairCall.Ans Oracle.Ans) (Sum.inl (((x.lo, x.hi), .inr x.toDirection) : PairCall))) A) :=
  recorded_run ..
theorem approval_run (A : Adversary F Z (Forgery types)) : (toApprovalPrf F Z C).run A () =
    aside (V' := Two Oracle.Ans PrfCall.Ans) (fun | .inl z => Oracle.dist z | .inr c => PrfInput.dist c.2)
    (run F Z C (R := Two (fun _ : Approval => Key) (Two Oracle.Ans PrfCall.Ans)) (fun z => call (Sum.inr (Sum.inl z))) (routed F C (fun z => call (Sum.inr (Sum.inl z)))
      (fun c => call (Sum.inr (Sum.inr c))) fun x => call (Sum.inl x)) A) := recorded_run ..
theorem le_pair (A : Adversary F Z (Forgery types)) :
    forge F Z C A ≤ (pairPrf F true).chance fun _ => (toPairPrf F Z C).run A () := by
  refine (forge_le_run F Z C A).trans ?_
  rw [pair_true, pair_run]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)) ((run_le_keys F Z C A).trans_eq ?_)
  simp only [Out.fixed_side, run_via, routed_via, Hop.via_map, via_call, Out.settle]
  rfl
theorem pair_false (A : Adversary F Z (Forgery types)) : (pairPrf F false).chance (fun _ => (toPairPrf F Z C).run A ()) =
    (approvalPrf F true).chance fun _ => (toApprovalPrf F Z C).run A () := by
  have e := chance_routed (R := fun _ : Approval => Key) (fun _ : Direction => unif Key)
    (fun x => (F.approve · x) <$> call x.toDirection) ((toApprovalPrf F Z C).run A ())
  simp only [map_twice] at e
  rw [approvalPrf, e, pairPrf, chance_routed, pair_run, approval_run, lazy_aside, lazy_aside,
    ← Moment.tables.1 _ _ _ (Two (fun _ => Key) (Two Oracle.Ans PrfCall.Ans)) (Two PairCall.Ans Oracle.Ans) _
      (laws PairCall.dist Oracle.dist) toPairs (fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id) _ ?_ ?_]
  · simp only [run_via, routed_via]; rfl
  · rintro (_ | _ | ⟨_, _⟩) (_ | _ | ⟨_, _⟩) h <;> simp_all [toPairs]
  · rintro (_ | _ | _) <;> exact PMF.map_id _
def pointed (A : Adversary F Z (Forgery types)) : Prog Point Point.Ans Bool :=
  run F Z C Point.ora (routed F C Point.ora Point.hidden fun x => call (Point.approval x)) A
theorem approval_false (A : Adversary F Z (Forgery types)) :
    (approvalPrf F false).chance (fun _ => (toApprovalPrf F Z C).run A ()) =
      (lazy Point.dist (pointed F Z C A) (fun _ => none) true).toReal := by
  rw [approvalPrf, chance_routed, approval_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two (fun _ => Key) (Two Oracle.Ans PrfCall.Ans)) Point.dist _ Point.problem
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z C A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z C _ (fun p x h => ?_) A)
      (congrArg (run F Z C · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _) <;> try rfl
    obtain ⟨rfl, rfl⟩ := h; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.problem]
  · intro c; cases c <;> exact PMF.map_id _
theorem passing_goal (l f g) : goal F Z l f g = (passing F Z (f, l) g.log).via fun y => call (Sum.inl (Graupel.Oracle.H y)) := by
  simp only [passing, goal, Model.forged, Model.valid, Common.via_bind, Common.via_pure, via_accepts', Common.via_call,
    LawfulMonad.bind_assoc, pure_bind, and_assoc]
  rfl
theorem pointed_tabled (A : Adversary F Z (Forgery types)) :
    (lazy Point.dist (pointed F Z C A) (fun _ => none) true).toReal = (tabled F Z C (passing F Z) false).chance A := by
  erw [tabled, gameOf, chance_on]
  rw [← Moment.tables.1 _ _ _ Point.Ans Cells.Ans Point.dist Cells.dist Point.cell
      (fun | .approval _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. => id) (pointed F Z C A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (b := run F Z C oracles (answers F C false) A) ?_ ?_)
    · congr 1
      · funext z; cases z <;> rfl
      · funext p x
        unfold answers
        congr 1
        · funext z; cases z <;> rfl
        · funext c; rcases c with ⟨_, _ | _ | ⟨_, _, u, _⟩⟩ <;> first | rfl | (cases u <;> rfl)
    · refine congrArg (Hop.play _ _ · A) (funext fun f => funext fun g => ?_)
      simp only [judge, passing_goal, via_twice, via_call]; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.cell]
  · intro c; cases c <;> exact PMF.map_id _
theorem random_functions (A : Adversary F Z (Forgery types)) :
    forge F Z C A ≤ (tabled F Z C (passing F Z) false).chance A + advPrfs F Z C A := by
  have a := le_pair F Z C A
  have b := pair_false F Z C A
  have c := (approval_false F Z C A).trans (pointed_tabled F Z C A)
  have d := le_abs_self ((pairPrf F true).chance (fun _ => (toPairPrf F Z C).run A ()) -
    (pairPrf F false).chance fun _ => (toPairPrf F Z C).run A ())
  have e := le_abs_self ((approvalPrf F true).chance (fun _ => (toApprovalPrf F Z C).run A ()) -
    (approvalPrf F false).chance fun _ => (toApprovalPrf F Z C).run A ())
  unfold advPrfs advantage
  linarith
end Graupel.Turns.Crew.Pass
