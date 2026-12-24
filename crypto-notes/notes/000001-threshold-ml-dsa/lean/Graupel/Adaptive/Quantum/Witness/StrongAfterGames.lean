import Graupel.Adaptive.Keys.Witness.Claims
import Graupel.Adaptive.Quantum.Proof.Strong.MoreTied
import Graupel.Adaptive.Quantum.Witness.StrongAfterSpec
import Graupel.Adaptive.Quantum.Witness.StrongHonest
import Graupel.Witness.Tamper.Every
/-! # The strong form after an altered dealer: the goal decides in both directions -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Control
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Adaptive.After.Control
open Graupel.Adaptive.Control (down prfOf oraOf move_down step_down)
open Graupel.Adaptive.Strong (Mark pointGoal forgePoints fromKeys ReleasedOn)
open Graupel.Adaptive.Strong.Control (goal_le either sure_point sure_valid step_up started_up)
open Graupel.Adaptive.Strong.Split (clean answer_clean Off pickedVal eventPoints First)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Control (pr_split)
open Graupel.Tamper.Release (Test)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Query) → z.Ans} {α β : Type}
attribute [local irreducible] Tamper.Short Proof.Signer.least offsetPoint firstGood

/-! ## Runs -/
variable (F T N) in
/-- The run of the game in three stages. -/
def run (test : Test E) (A : Given E → Player S F T N α) : Prog Query Query.Ans (α × Play F T N) :=
  opening F T N >>= fun y => (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩
theorem success_run (test) (win : List Mark → Goal (scheme F T N) α) (A : Given E → Player S F T N α) :
    success F T N test win A = (Env.random Query.law).Pr (run F T N test A >>= fun r =>
      (fun won => r.2.changed ∧ Short r.2.κ ∧ won) <$> win (r.2.record.map (·, none)) r.1 r.2.g) := by
  simp only [success, run, LawfulMonad.bind_assoc]
theorem run_map (test) (f : α → β) (A : Given E → Player S F T N α) :
    run F T N test (fun y => f <$> A y) = (fun r => (f r.1, r.2)) <$> run F T N test A := by
  simp only [run, _root_.map_bind, Proof.Text.serve_map]
variable (g) in
/-- Each run starts once, and a party opens its commitments only on a request that names it. -/
def Orderly (c : Adaptive.Control.Conf F T N) : Prop := Graupel.Control.Named (down (prfOf g) (clean F T N c))
theorem Orderly.move {c} (h : Orderly g c) (x : Move (scheme F T N)) : Sure g ((model F T N).answer x c) fun r => Orderly g r.2 := by
  cases x with
  | oracle z => exact h
  | corrupt i => refine sure_pure.2 ?_; split_ifs <;> exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap
    · rw [Model.answer, if_neg ok]; exact h
    have u := sure_bind.1 (move_down (.step i run x) (clean F T N c) _ (Graupel.Control.Named.step h i run x))
    erw [answer_clean ok] at u
    exact (sure_map.1 u).mono fun _ v => v
theorem orderly_step (test) (x) (s : Play F T N) (h : Orderly g s.g) : Sure g (answer S F T N test x s) fun r => Orderly g r.2.g := by
  obtain ⟨a, b, κ, c, l⟩ := s
  rcases x with (x | d) | y
  · cases b
    · refine sure_map.2 ?_
      rcases x with z | _ | i | ⟨_, x⟩
      exacts [h.move (.oracle z), h, sure_map.2 (h.move (.corrupt i)), x.elim]
    · exact sure_map.2 (h.move x)
  · refine sure_pure.2 ?_
    dsimp only
    split_ifs
    swap; · exact h
    exact ⟨fun i => ⟨(h.inside i).1, (h.inside i).2.1, (h.inside i).2.2, (h.inside i).2.3, (h.inside i).2.4⟩, h.once, h.noted⟩
  · cases a
    exacts [fun _ _ => h, h]
theorem sure_orderly (test) (A : Given E → Player S F T N α) : Sure g (run F T N test A) fun r => Orderly g r.2.g := by
  have all (p : Player S F T N α) : ∀ s : Play F T N, Orderly g s.g → Sure g (p.serve (answer S F T N test) s) fun r => Orderly g r.2.g := by
    induction p with
    | ret a => exact fun _ => id
    | draw _ k ih => exact fun s u b _ => ih b s u
    | ask x k ih => exact fun s u => (orderly_step test x s u).bind fun r e => ih _ _ e
  rw [run, opening_eq]
  refine sure_bind.2 (sure_skip fun κ => sure_skip fun a => sure_skip fun K => sure_pure.2 (all _ _ ?_))
  exact ⟨fun _ => ⟨rfl, nofun, nofun, nofun, nofun⟩, fun _ _ _ _ ⟨_, _, m⟩ => (nomatch m), fun _ _ _ ⟨_, _, _, m, _⟩ => nomatch m⟩
theorem released_of {w : Log (scheme F T N)} {k h msg y} (m : y ∈ pickedVal F T N g w k h msg) :
    ∃ r o a z, r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N w k r o a z := by
  obtain ⟨_, a₀, b⟩ := List.mem_flatten.1 m
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 a₀
  unfold eventPoints at b
  split at b
  swap; · cases b
  next i run o _ _ =>
  cases q : Adaptive.Strong.requestOf F T N w i run <;> rw [q] at b
  · cases b
  next r =>
  obtain ⟨r, rid⟩ := r
  cases q' : Adaptive.Strong.bodiesOf F T N w i rid <;> simp only [q', Option.elim] at b
  · cases b
  obtain ⟨a, -, pt⟩ := List.mem_filterMap.1 b
  split_ifs at pt with v
  obtain ⟨u, u', ⟨z, rel⟩, -⟩ := v
  exact ⟨_, _, _, z, u, u', rel⟩
theorem sure_and {p : Prog Query Query.Ans Prop} {P a b : Prop} (h : Sure g p (· = P)) :
    Sure g ((fun won => a ∧ b ∧ won) <$> p) (· = (a ∧ b ∧ P)) := h.image

/-! ## Wins -/
theorem plainWins : PlainWins := fun S _ F T N test A => by
  have e : forgeBy S F T N test A = (Env.random Query.law).Pr (run F T N test A >>= fun r =>
      (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$> (model F T N).forged 4
        (fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.record w y z) true 4 f) r.1 r.2.g) := by
    simp only [forgeBy, chance, run, LawfulMonad.bind_assoc]
  unfold copies
  rw [e, forge, success_run, run_map, bind_map_left]
  refine goal_le fun g => (sure_orderly test A).mono fun r w => either (sure_and ((sure_valid _).next rfl)) (sure_and (sure_point _))
    (.imp_right (.imp_right fun ⟨⟨a, d⟩, new⟩ => ⟨d, .inl ⟨_, List.mem_singleton_self _, a, fun m => ?_⟩⟩))
  obtain ⟨q, o, _, z, a, b, view, v, -, enough, all⟩ := released_of m
  rw [List.map_map, show ((·.1) ∘ (·, none) : Release.Entry → _) = id from rfl, List.map_id] at enough all
  dsimp only at a b
  refine new (view, o, v) z _ .first ⟨q, ⟨a, b⟩, a ▸ enough, a ▸ all, fun _ _ _ ⟨_, _, e, run, s, _, _, _, ev, n⟩ => ?_⟩
  obtain ⟨_, s', m⟩ := w.noted _ _ _ ⟨_, _, _, step_up.2 ev, n⟩
  cases w.once _ _ _ _ (started_up.2 s) s'
  exact ⟨e ▸ m, nofun⟩
theorem twiceLoses : TwiceLoses := fun S _ F T N test A => by
  unfold copies
  simp only [forge, success_run, run_map, bind_map_left]
  have one {n m : ℕ} (g) (r : Forgery types × Play F T N) (l) :
      Off F T N g l (r.1.origin, r.1.msg, .replicate n r.1.sig) r.2.g.log →
      Off F T N g l (r.1.origin, r.1.msg, .replicate (m + 1) r.1.sig) r.2.g.log := .imp_right fun
    | .inl ⟨_, a, b⟩ => .inl ⟨_, .head _, List.eq_of_mem_replicate a ▸ b⟩
    | .inr ⟨_, a, _, b, _, _, ne, _⟩ => (ne ((List.eq_of_mem_replicate a).trans (List.eq_of_mem_replicate b).symm)).elim
  refine ⟨chance_zero _ fun _ => sure_skip fun _ => (sure_and (sure_point _)).mono fun _ e u => ?_, le_antisymm
    (goal_le fun g => sure_all _ fun r => either (sure_and (sure_point _)) (sure_and (sure_point _)) (.imp_right (.imp_right (one g r _))))
    (goal_le fun g => sure_all _ fun r => either (sure_and (sure_point _)) (sure_and (sure_point _)) (.imp_right (.imp_right (one g r _))))⟩
  obtain ⟨-, -, -, ⟨_, a, -⟩ | ⟨_, a, -⟩⟩ := e ▸ u <;> cases a

/-! ## The change that moves nothing -/
open Graupel.Adaptive.Strong.More (goes marking listing forget news keyed_eq)
theorem unmoved_eq (test) {win : List Mark → Goal (scheme F T N) α} (blind : ∀ l, win l = win (l.map fun e => (e.1, none))) (A) :
    success F T N test win (unmoved F T N A) =
      (Env.random Query.law).Pr (dealing >>= fun κ => (Short κ ∧ ·) <$> goes F T N (entries F T N test κ) win A κ) := by
  have nil (w : Adaptive.Control.Conf F T N) : fell (model F T N) (∅ : Finset Party).toList w = (fun _ => none, w) := by
    have := (falls_pure (model F T N) (∅ : Finset Party).toList w).choose_spec.1
    rw [fell]; generalize (falls_pure (model F T N) (∅ : Finset Party).toList w).choose = r at this ⊢
    rw [toList_empty] at this
    exact (Prog.ret.inj this).symm
  unfold success unmoved
  simp only [answer_eq, opening_eq, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, nil, bm]
  rw [Env.Pr, Env.Pr, Tamper.Control.law_bind, Tamper.Control.law_bind]
  refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun ⟨κ, t⟩ => congrArg _ ?_))
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun K => (PMF.pure_bind ..).trans ?_))
  have step (k : Keys) (e : k = κ) (u : Table) (e' : u = κ.table) (w) (e'' : w = first F T N κ a K) :
      ((A (u, fun _ => none)).serve (After.Control.reading (model F T N) (entries F T N test) k) (w, []) >>= fun r =>
        (fun won => True ∧ Short k ∧ won) <$> win (r.2.2.map (·, none)) r.1 r.2.1) =
      (Short κ ∧ ·) <$> ((A (κ.table, fun _ => none)).serve (marking F T N (entries F T N test κ)) (first F T N κ a K, []) >>=
        fun r => win r.2.2 r.1 r.2.1) := by
    subst e e' e''
    simp only [true_and, mb]
    refine (congrArg (· >>= _) (forget F T N (entries F T N test k) _ _ []).symm).trans ((bm ..).trans (bind_congr fun r => ?_))
    rw [blind r.2.2, List.map_map]; rfl
  exact congrArg (lawWith _ · t) (step _ (moved_nothing κ) _ (congrArg (·.table) (moved_nothing κ)) _ (changed_nothing κ a K))
theorem short_near (f : Keys → Prog Query Query.Ans Prop) : let new := (Env.random Query.law).Pr (dealing >>= fun κ => (Short κ ∧ ·) <$> f κ)
    new ≤ (Env.random Query.law).Pr (dealing >>= f) ∧ (Env.random Query.law).Pr (dealing >>= f) ≤ new + 2 ^ (-993 : ℝ) := by
  refine ⟨?_, ?_⟩
  · let both := dealing >>= fun κ => (κ, ·) <$> f κ
    rw [show dealing >>= f = Prod.snd <$> both from ((mb ..).trans (bind_congr fun a => (mm ..).trans (id_map' _))).symm,
      show (dealing >>= fun κ => (Short κ ∧ ·) <$> f κ) = (fun r => Short r.1 ∧ r.2) <$> both from
        Eq.symm (by exact (mb ..).trans (bind_congr fun a => mm ..))]
    exact Env.pr_mono_map _ _ fun _ _ => And.right
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 ^ (-993 : ℝ) by positivity),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    ((pr_split _ _ f Short).trans (add_le_add_right ?_ _))
  rw [Out.law_random, law_dealing]; exact Tamper.Premise.dealt
theorem goes_opens (one : 1 ≤ T) (win : List Mark → Goal (scheme F T N) α) (A κ) :
    goes F T N (entries F T N Tamper.Release.Opens κ) win A κ = goes F T N (Adaptive.entries F T N) win A κ := by
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun K => congrArg (· >>= _) ?_))
  refine Release.serve_eq (I := fun w => ∀ i, Release.Reached (Release.dealt F T N κ a K i) (w.1.state i).1) (fun x w u => ?_)
    (fun x w u => Leaves.map _ (stays F T N x w.1 u)) _ _ fun _ => .start
  exact congrArg (· <$> _) (funext fun r => congrArg (fun l => (r.1, r.2, List.map _ l ++ w.2)) (opens_entries one a K w.1 u x r.1))
theorem point_blind (l) : pointGoal F T N l = pointGoal F T N (l.map fun e => (e.1, none)) := by
  have e : (l.map fun e => ((e.1, none) : Mark)).map (·.1) = l.map (·.1) := List.map_map
  unfold pointGoal Adaptive.Strong.picked ReleasedOn
  rw [e]
theorem unmoved_near : Unmoved := fun E F T N => by
  refine ⟨fun α win A blind => ⟨?_, fun one => ?_⟩, point_blind⟩
  · have e := keyed_eq F T N true win A
    rw [unmoved_eq _ blind]
    have n := short_near fun κ => goes F T N (entries F T N Tamper.Release.Clear κ) win A κ
    exact ⟨n.1.trans_eq e.symm, e.trans_le n.2⟩
  · rw [unmoved_eq _ blind, Adaptive.Strong.More.success_eq]
    simp only [goes_opens one]; exact short_near _

/-! ## The direct test of the excuse -/
theorem excused_blind (msg l) : validExcused F T N msg l = validExcused F T N msg (l.map fun e => (e.1, none)) := by
  unfold validExcused; rw [← point_blind]
theorem excused_of_both {msg l y c} (h : Sure g (Adaptive.Strong.Control.validExcused F T N msg l y c) id) :
    Sure g (validExcused F T N msg l y c) id := by
  let P (a : Attempt) : Prop := ∃ s, y.1 a = some s ∧ First F T N g (⟨⟨c.log.pub.pk, committee T N⟩, msg, s⟩, s) c ∧
    ¬ Off F T N g l (⟨c.log.pub.pk, committee T N⟩, msg, [s]) c.log
  obtain ⟨_, ⟨⟨served, a, ok⟩, u⟩, -⟩ := ((sure_map.1 h).and (sure_each (P := fun a (ok : Prop) => ok → P a) fun a => by
    cases e : y.1 a with
    | none => exact False.elim
    | some s => exact (sure_valid _).next ((sure_point _).next ((Adaptive.Strong.Control.sure_hash _).next fun v => ⟨s, e, v.1, v.2.1⟩)))).may.exists
  refine sure_map.2 ((sure_each (P := fun a (ok : Prop) => P a → ok) fun a => ?_).mono fun _ v => ⟨served, a, v a (u a ok)⟩)
  cases e : y.1 a with
  | none => exact fun ⟨_, e', _⟩ => nomatch e.symm.trans e'
  | some s => exact (sure_valid _).next ((sure_point _).next fun ⟨_, e', v⟩ => by cases e.symm.trans e'; exact v)
open Graupel.Live Graupel.Adaptive.Control Graupel.Adaptive.Strong.Control Graupel.Adaptive.Strong.Split in
set_option exponentiation.threshold 1000 in
theorem excuses : Control.Excuses := by
  have right := Tamper.Search.searching_dealt
  have alike := Tamper.Search.searching_alike
  refine ⟨_, Tamper.Search.searching_wide, fun F T N C t I msg few many most good any has => lt_of_le_of_ne ENNReal.toReal_nonneg fun zero => ?_⟩
  generalize hE : Tamper.Search.searching = E at F right alike zero
  have all : ∀ b, E.passes b := hE ▸ fun _ => trivial
  have one : 0 < T := by omega
  replace zero := (unmoved_eq _ (excused_blind msg) _).symm.trans zero.symm
  simp only [goes_opens one] at zero
  obtain ⟨prf, lucky⟩ := Luck.some_luck all right F.hash T N ∅ t I msg one many most (fun j m => ⟨good j m, notMem_empty j⟩) any has
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m)))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  let bad (κ : Graupel.Keys) : Prop := ¬ Proof.Two.Up.Setup.Exact (setup E T N ∅) κ.below ∨ ¬ Short κ
  have never (g₀ : (z : Oracle) → z.Ans) : Sure g₀ (Live.opening (Adaptive.Control.keyed F prf) T N ∅ t I msg) fun y =>
      (∃ a, Lucky (Adaptive.Control.keyed F prf) g₀ y.1 t y.2.1 y.2.2 a) → bad y.1 := by
    let g : (z : Query) → z.Ans := fun | .inl z => g₀ z | .inr (k, x) => prf k x
    have full (z : Query) : g z ∈ z.law.support := by
      rcases z with z | ⟨_, ⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;>
        first | exact law_full g₀ z | exact PMF.mem_support_uniformOfFintype _
    have lost := (Adaptive.Control.sure_via (g := g₀) fun _ _ _ _ => .rfl).1 (sure_bind.1 (sure_of_zero _ full zero))
    refine (lost.and sure_key).bind fun κ ⟨u, key⟩ a ma K mK => sure_map.2 ?_
    replace u := sure_map.1 u a ma K mK
    change Sure g (Prog.serve (Adaptive.Strong.answer F T N) _ _ >>= _) _ at u
    replace u := sure_bind.1 u
    let D := dealtBy (Adaptive.Control.keyed F prf) T N κ a K
    have start : below g (begun F T N (D.table, D.state E T N), []) = (D.start _ ∅, []) := congrArg (·, []) (down_start D)
    have signed := sure_signed (g := g₀) (F := Adaptive.Control.keyed F prf) (msg := msg) one many good any has most alike key a K
    erw [← start] at signed
    simp only [Adaptive.Control.lifted, Hop.via_bind, LawfulMonad.bind_assoc] at u
    replace u := sure_serve_bind.1 u
    erw [← show _ = Prog.via _ _ from relay_first (prf := prf) _] at u
    have back := (relay_iff (g := g) _ _ fun y => (∃ a, Lucky (Adaptive.Control.keyed F prf) g₀ κ t y.1 y.2.1 a) → bad κ).2
      (((u.and ((relay_iff (g := g) ..).1 signed)).and (Traced.serve _ _ (traced_start D))).mono ?_)
    · erw [start] at back
      exact (congrArg (Sure g₀ · _) (Trace.onto (H := (Graupel.model _ T N).answer) Prod.fst
        (fun _ _ => (Proof.Text.map_twice ..).trans (id_map _)) _ (D.start _ ∅, []))).mp (sure_map.2 back)
    rintro ⟨r, s⟩ ⟨⟨u, signed⟩, whole⟩ luck
    refine or_iff_not_imp_left.2 fun exact short => ?_
    replace u := sure_serve_bind.1 u
    erw [← show _ = Prog.via _ _ from relay_last (prf := prf) _ _] at u
    obtain ⟨⟨σ, c, l⟩, ⟨⟨u, h⟩, whole⟩, -⟩ :=
      ((u.and ((relay_iff (g := g) ..).1 (signed luck (not_not.1 exact)))).and (Traced.serve _ _ whole)).may.exists
    obtain ⟨_, ⟨u, h⟩, -⟩ := ((sure_serve_bind.1 u).and (excused_after few many good whole h)).may.exists
    obtain ⟨_, ⟨u, h⟩, -⟩ := (Sure.and (excused_of_both h) (P' := fun x => ¬ (Short κ ∧ x)) u).may.exists
    exact h ⟨short, u⟩
  have a : luck (Adaptive.Control.keyed F prf) T N ∅ t I msg ≤ (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) := by
    rw [luck_eq]
    refine (Trace.goal_le (f' := fun y => pure (bad y.1)) fun g => (never g).mono fun y u => (Classical.em (bad y.1)).symm.imp
      (fun e => (sure_some ..).mono fun _ v w => e (u (v.1 w))) id).trans ?_
    rw [Live.opening, LawfulMonad.bind_assoc]
    exact Trace.goal_le fun g => sure_all _ fun κ => (Classical.em (bad κ)).symm.imp
      (fun e => sure_bind.2 fun _ _ _ _ => sure_map.2 (sure_all _ fun _ => e)) id
  have b : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ 2 ^ (-990 : ℝ) + 2 ^ (-193 : ℝ) + 2 ^ (-993 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    have form (P : Graupel.Keys → Prop) : (keyGenDist.map P) True = keyGenDist.toOuterMeasure {κ | P κ} := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      exact congrArg _ (Set.ext fun κ => eq_iff_iff.trans (iff_true _).to_iff)
    refine (form bad).trans_le ((MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ Tamper.Premise.dealt))
    exact (form _).symm.trans_le (inexact_le room most one (by positivity) right)
  have small {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have c := small (e := -990) (by norm_num); have d := small (e := -193) (by norm_num); have d' := small (e := -993) (by norm_num)
  have e := lucky.trans (a.trans (b.trans (add_le_add (add_le_add c d) d')))
  norm_num at e
end Graupel.Adaptive.After.Strong.Control
