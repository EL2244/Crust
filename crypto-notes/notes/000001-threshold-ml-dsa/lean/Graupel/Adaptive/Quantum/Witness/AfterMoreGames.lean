import Graupel.Adaptive.Quantum.Proof.AfterMore.Hash
import Graupel.Adaptive.Quantum.Witness.AfterMoreSpec
import Graupel.Adaptive.Quantum.Witness.StrongAfterGames
/-! # After an altered dealer, by hashes and on seeds: the goals decide in both directions -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Adaptive.After.Control Graupel.KeySeed
open Graupel.Adaptive.After.Strong.Control (unmoved short_near goes_opens sure_and)
open Graupel.Adaptive.Strong (Mark hashGoal plainGoal)
open Graupel.Adaptive.Strong.Control (goal_le either sure_valid sure_hash step_up started_up once_of)
open Graupel.Adaptive.Strong.More (goes)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type}
attribute [local irreducible] Tamper.Short Proof.Signer.least offsetPoint firstGood
theorem seeded_wins (G : KeySeed.Keyed Query.Ans (Reply S F T N) (Given E) α) (A) (k : ℕ) :
    G.chance A - loss 0 k ≤ G.seeded k fun i => (A i).via fun x => call (Sum.inl x) := by
  have none (p : Player S F T N α) : Law.Calls Sum.isRight (p.via fun x => call (R := Two (Reply S F T N) Expand.Ans) (Sum.inl x)) 0 := by
    induction p with
    | ret _ => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask x _ ih => exact ⟨le_rfl, fun r => ih r⟩
  obtain ⟨c, c'⟩ := converse _ _ _ _ _ _ G (fun i => (A i).via fun x => call (Sum.inl x)) 0 k fun i => none _
  have e : unseeded (R := Reply S F T N) (fun i => (A i).via fun x => call (Sum.inl x)) = A := funext fun _ => Standard.aside_up _ _
  erw [e] at c
  exact c.trans c'
theorem run_eq (test) (win : List Mark → Goal (scheme F T N) α) (A : Given E → Player S F T N α) :
    (fromKeys S F T N test win).chance A = (Env.random Query.law).Pr (Hash.run F T N test A >>= fun r =>
      (fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won) <$> win r.2.2 r.1 r.2.1.g) := by
  rw [Hash.keyed_eq, Hash.run, LawfulMonad.bind_assoc]
theorem wins : Wins := fun S E F T N test => by
  refine ⟨fun α win => ⟨Seeds.pointwise test, seeded_wins _⟩, fun A => ?_⟩
  have e : Hash.run F T N test (fun y => (fun f : Forgery types => (f, f.sig)) <$> A y) =
      (fun r => ((r.1, r.1.sig), r.2)) <$> Hash.run F T N test A := by
    simp only [Hash.run, _root_.map_bind, Proof.Text.serve_map]
  rw [← ((tied S E F T N test).1 A).2, run_eq, run_eq, e, bind_map_left]
  refine goal_le fun g => (Hash.sure_along test A).mono fun r w => either (sure_and ((sure_valid _).next rfl)) (sure_and (sure_hash _))
    fun ⟨ch, ok, a, new⟩ => ⟨ch, ok, a, .inl ?_⟩
  replace w := (if_pos ch).mp w
  rintro ⟨q, o, _, z, a, b, ⟨view, v, -, enough, all⟩, -⟩
  refine new (view, o, v) z _ .first ⟨q, ⟨a, b⟩, a ▸ enough, a ▸ all, fun _ _ _ ⟨_, _, e, run, s, _, _, _, ev, n⟩ => ?_⟩
  obtain ⟨⟨_, -, -, named⟩, -⟩ := id w
  obtain ⟨_, s', m⟩ := named.noted _ _ _ ⟨_, _, _, step_up.2 ev, n⟩
  cases once_of w _ _ _ _ s (started_up.1 s')
  exact ⟨e ▸ m, nofun⟩

/-! ## The change that moves nothing -/
theorem later (test : Test E) (κ) (p : Adaptive.Control.Player F T N α) : ∀ c (m : List Mark),
    (moves S F T N p).serve (Hash.marking S F T N test) (⟨true, true, κ, c, m.map (·.1)⟩, m) =
      (fun r => (r.1, ⟨true, true, κ, r.2.1, r.2.2.map (·.1)⟩, r.2.2)) <$>
        p.serve (Adaptive.Strong.More.marking F T N (entries F T N test κ)) (c, m) := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun c m => congrArg (Prog.draw q) (funext fun b => ih b c m)
  | ask x k ih =>
    intro c m
    refine Eq.trans ?_ ((mb ..).trans (bm ..)).symm
    refine (bm ..).trans ((bm ..).trans (bind_congr fun r => Eq.trans ?_ (ih r.1 r.2 _)))
    simp only [List.length_append, Nat.add_sub_cancel, List.take_left', List.map_append, List.map_map, comp_def, List.map_id']
    rfl
theorem unmoved_eq (test) (win : List Mark → Goal (scheme F T N) α) (A) : (fromKeys dealer F T N test win).chance (unmoved F T N A) =
    (Env.random Query.law).Pr (dealing >>= fun κ => (Short κ ∧ ·) <$> goes F T N (entries F T N test κ) win A κ) := by
  rw [Hash.keyed_eq]
  simp only [unmoved, around, toList_empty, opening_eq, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [Env.Pr, Env.Pr, Tamper.Control.law_bind, Tamper.Control.law_bind]
  refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun ⟨κ, t⟩ => congrArg _ ?_))
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun K => (PMF.pure_bind ..).trans ?_))
  have step (k : Keys) (e : k = κ) (u : Table) (e' : u = κ.table) (w) (e'' : w = first F T N κ a K) :
      ((moves dealer F T N (A (u, fun _ => none))).serve (Hash.marking dealer F T N test) (⟨true, true, k, w, []⟩, []) >>= fun r =>
        (fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won) <$> win r.2.2 r.1 r.2.1.g) =
      (Short κ ∧ ·) <$> ((A (κ.table, fun _ => none)).serve (Adaptive.Strong.More.marking F T N (entries F T N test κ)) (first F T N κ a K, []) >>=
        fun r => win r.2.2 r.1 r.2.1) := by
    subst e e' e''
    refine (congrArg (· >>= _) (later test k _ _ [])).trans ((bm ..).trans (Eq.trans (bind_congr fun r => ?_) (mb ..).symm))
    simp only [true_and]
  exact congrArg (lawWith _ · t) (step _ (moved_nothing κ) _ (congrArg (·.table) (moved_nothing κ)) _ (changed_nothing κ a K))
theorem unmoved_near : Unmoved := fun E F T N α win A => by
  refine ⟨?_, fun one => ?_⟩
  · have e := Adaptive.Strong.More.keyed_eq F T N true win A
    rw [unmoved_eq]
    have n := short_near fun κ => goes F T N (entries F T N Tamper.Release.Clear κ) win A κ
    exact ⟨n.1.trans_eq e.symm, e.trans_le n.2⟩
  · rw [unmoved_eq, Adaptive.Strong.More.success_eq]
    simp only [goes_opens one]; exact short_near _

/-! ## The direct test of the excuse -/
open Graupel.Live Graupel.Adaptive.Control Graupel.Adaptive.Strong.Control Graupel.Adaptive.Strong.Split in
set_option exponentiation.threshold 1000 in
theorem excuses : More.Excuses := by
  have right := Tamper.Search.searching_dealt
  have alike := Tamper.Search.searching_alike
  refine ⟨_, Tamper.Search.searching_wide, fun F T N C t I msg few many most good any has => lt_of_le_of_ne ENNReal.toReal_nonneg fun zero => ?_⟩
  generalize hE : Tamper.Search.searching = E at F right alike zero
  have all : ∀ b, E.passes b := hE ▸ fun _ => trivial
  have one : 0 < T := by omega
  replace zero := (unmoved_eq _ _ _).symm.trans zero.symm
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
    obtain ⟨_, ⟨u, h⟩, -⟩ := (Sure.and h (P' := fun x => ¬ (Short κ ∧ x)) u).may.exists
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
end Graupel.Adaptive.After.More
