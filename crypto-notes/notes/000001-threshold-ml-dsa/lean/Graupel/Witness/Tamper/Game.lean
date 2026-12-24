import Common.Tools.Law
import Graupel.Proof.Tamper.Release.Tied
import Graupel.Proof.Top.OutBase
import Graupel.Witness.Release.Inside
import Graupel.Witness.Tamper.Every
import Graupel.Witness.Tamper.GameSpec
/-! # Graupel after a tampered key generation: the game can be played and won, proved -/
noncomputable section
namespace Graupel.Tamper.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Out (law_random)
open scoped ENNReal
attribute [local irreducible] Short
section
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem law_map (f : α → β) (p : Prog Z V α) : (Env.random ν).law (f <$> p) = ((Env.random ν).law p).map f := by
  rw [law_random, law_random, lazy_map]
theorem law_bind (p : Prog Z V α) (f : α → Prog Z V β) : (Env.random ν).law (p >>= f) =
    (lawWith (Env.random ν).answer p fun _ => none).bind fun r => (lawWith (Env.random ν).answer (f r.1) r.2).map Prod.fst :=
  (PMF.pure_bind ..).trans ((congrArg _ (lawWith_bind ..)).trans (PMF.map_bind ..))
theorem law_eq (p : Prog Z V α) : (Env.random ν).law p = (lawWith (Env.random ν).answer p fun _ => none).map Prod.fst :=
  PMF.pure_bind ..
theorem law_drop (p : Prog Z V α) (q : α → Prog Z V β) : (Env.random ν).law (p >>= fun a => (fun _ => a) <$> q a) = (Env.random ν).law p := by
  rw [law_bind]
  refine Eq.trans (congrArg _ (funext fun r => ?_)) ((PMF.bind_pure_comp Prod.fst _).trans (law_eq ν p).symm)
  refine (congrArg _ (lawWith_bind ..)).trans ((PMF.map_bind ..).trans ?_)
  exact (congrArg _ (funext fun _ => PMF.pure_map ..)).trans (PMF.bind_const _ (PMF.pure r.1))
/-- If the first part decides the result, the chance is read from the first part. -/
theorem pr_first (p : Prog Z V α) (q : α → Prog Z V Prop) (c : α → Prop) (h : ∀ g, Sure g p fun a => Sure g (q a) (· ↔ c a)) :
    (Env.random ν).Pr (p >>= q) = (((Env.random ν).law p).toOuterMeasure {a | c a}).toReal := by
  let both := p >>= fun a => (a, ·) <$> q a
  have one : p >>= q = Prod.snd <$> both := ((mb ..).trans (bind_congr fun a => (mm ..).trans (id_map' _))).symm
  have fst : Prod.fst <$> both = p >>= fun a => (fun _ => a) <$> q a := (mb ..).trans (bind_congr fun a => mm ..)
  have two : (Env.random ν).law p = ((Env.random ν).law both).map Prod.fst := by rw [← law_map, fst, law_drop]
  have sure := law_sure ν (p := both) (P := fun r => r.2 ↔ c r.1) fun g => sure_bind.2 ((h g).mono fun _ u => sure_map.2 u)
  rw [Env.Pr, one, law_map, two, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine congrArg _ (PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ (Set.ext fun r => and_congr_left fun m => ?_))
  simpa using sure r m
theorem bind_leaves {P : α → Prop} {p : Prog Z V α} {f g : α → Prog Z V β} (h : Leaves P p) (e : ∀ a, P a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem pr_split (p : Prog Z V α) (q : α → Prog Z V Prop) (c : α → Prop) : (Env.random ν).law (p >>= q) True ≤
    (Env.random ν).law (p >>= fun a => (c a ∧ ·) <$> q a) True + ((Env.random ν).law p).toOuterMeasure {a | ¬ c a} := by
  rw [law_bind, law_bind, law_eq ν p, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases u : c r.1
  · simp [u]
  · exact le_add_left ((mul_le_of_le_one_right' (PMF.coe_le_one ..)).trans_eq (by simp [u]))
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
theorem serve_after (p : Player F T N α) (κ g) : (p.via fun x => call (Sum.inl x)).serve (answer F T N C) (true, κ, g) =
    (fun r => (r.1, true, κ, r.2)) <$> p.serve (model F T N).answer g := by
  induction p generalizing g with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b g)
  | ask x f ih =>
    refine (bm ..).trans (Eq.trans ?_ (mb ..).symm)
    exact bind_congr fun r => ih _ _
theorem forge_after (mo) (d : Given E → Change) (p : Given E → Player F T N (Forgery types)) :
    forge F T N C mo (fun y => after F T N (d y) (p y)) = (Env.random Oracle.dist).Pr (opening F T N C >>= fun y =>
      (Short ((d y.1).moved y.2.1) ∧ ·) <$> ((p y.1).serve (model F T N).answer ((d y.1).config F T N C y.2.1 y.2.2) >>= fun r =>
        goal F T N mo r.1 r.2)) := by
  refine congrArg (Env.random Oracle.dist).Pr (bind_congr fun y => ?_)
  refine (congrArg (· >>= _) (serve_after F T N C (p y.1) ((d y.1).moved y.2.1) ((d y.1).config F T N C y.2.1 y.2.2))).trans
    ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
  exact bind_congr fun r => congrArg (· <$> goal F T N mo r.1 r.2) (funext fun _ => propext (and_iff_right rfl))
/-- What the dealer gives. -/
def dealt (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) : Dealt :=
  ⟨κ.table, F.hash (.sharing κ.table.toPublished T N), fun i => ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, K⟩
theorem opening_eq : opening F T N C = keyGen >>= fun κ => sample (unif _) >>= fun a => sample (unif _) >>= fun K =>
    pure ((κ.table, fun i => if i ∈ C then some ((dealt F T N κ a K).state E T N i) else none), κ, (dealt F T N κ a K).start F C) := by
  simp only [opening, dealer, mb]; rfl
theorem law_keys : ((Env.random Oracle.dist).law (opening F T N C)).map (·.2.1) = keyGenDist := by
  rw [← law_map, opening_eq]
  refine Eq.trans (congrArg _ ?_) ((law_drop _ keyGen fun _ => sample (unif (Fin (T - 1) → RQ)) >>= fun _ =>
    sample (unif (Party × Party → Key))).trans (law_random ..))
  simp only [mb]; rfl
theorem measure_keys (c : Keys → Prop) : ((Env.random Oracle.dist).law (opening F T N C)).toOuterMeasure {y | c y.2.1} =
    keyGenDist.toOuterMeasure {κ | c κ} := by rw [← law_keys F T N C, PMF.toOuterMeasure_map_apply]; rfl
/-- The dealt values after the change. -/
def changed (d : Change) (κ : Keys) (D : Dealt) : Dealt := ⟨d.table D.table,
  d.handle.getD (F.hash (.sharing (d.table D.table).toPublished T N)), fun i => d.share C (ringElement κ.ok) i (D.share i),
  fun p => if p.1 ∈ C ∨ p.2 ∈ C then d.keys p else D.K p⟩
theorem config_start (d : Change) (κ) (D : Dealt) : d.config F T N C κ (D.start F C) = (changed F T N C d κ D).start F C := by
  refine congrArg (fun s => (⟨_, s, ()⟩ : Conf F T N)) (funext fun i => congrArg (fun k => (⟨⟨_, _, _, _, _, _, k⟩, _, _⟩ : State E))
    (funext fun j => if_congr ?_ rfl rfl))
  rcases le_total i j with h | h <;> simp [h, or_comm]
theorem after_sure (d : Change) (p : PK → Player F T N (Forgery types)) (P : Prop)
    (h : ∀ g (D : Dealt), (∃ s, Opens D.table.pk s) → Plays g (p D.table.pk) (D.start F C) fun r =>
      Sure g (goal F T N .opened r.1 r.2) (· ↔ P)) : forge F T N C .opened (fun y => after F T N d (p y.1.pk)) =
    (keyGenDist.toOuterMeasure {κ | Short (d.moved κ) ∧ P}).toReal := by
  rw [forge_after, ← measure_keys F T N C]
  refine pr_first _ _ _ _ fun g => ?_
  rw [opening_eq]
  have keys : Sure g keyGen fun κ => ∃ s, Opens κ.table.pk s := fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
  refine keys.bind fun κ opens a _ K _ => ?_
  have := sure_bind.2 (h g (changed F T N C d κ (dealt F T N κ a K)) opens)
  rw [← config_start] at this
  show Sure g ((Short (d.moved κ) ∧ ·) <$> _) (· ↔ Short (d.moved κ) ∧ P)
  exact sure_map.2 (this.mono fun _ v => and_congr_right' v)
theorem same : Same := fun _ F T N => Eq.symm <| by
  unfold dealer deal
  refine (mb ..).trans (bind_congr fun κ => ?_)
  refine (mb ..).trans (bind_congr fun a => ?_)
  refine (mb ..).trans (bind_congr fun K => ?_)
  rfl
theorem moved_nothing (y : Given E) (κ : Keys) : (nothing C y).moved κ = κ := by
  simp [nothing, Change.moved, Change.table]
theorem table_nothing (y : Given E) (t : Table) : (nothing C y).table t = t := by simp [nothing, Change.table]
/-- A change with the keys and the handle of the change that moves nothing. -/
theorem config_moved (κ a K) (d : Change) (whole : d.whole = false) (shares : d.shares = 0) (handle : d.handle = none)
    (keys : d.keys = (nothing C (κ.table, fun i => if i ∈ C then some ((dealt F T N κ a K).state E T N i) else none)).keys) :
    d.config F T N C κ ((dealt F T N κ a K).start F C) = (dealt F T N (d.moved κ) a K).start F C := by
  refine (config_start ..).trans ?_
  unfold changed Dealt.start Dealt.state Change.share
  rw [whole, shares, handle, keys]
  refine congrArg (fun s => (⟨_, s, ()⟩ : Conf F T N)) (funext fun i => congrArg₂ (fun x k => (⟨⟨_, _, _, _, _, x, k⟩, _, _⟩ : State E))
    (add_zero _) (funext fun j => ?_))
  by_cases u : min i j ∈ C <;> by_cases v : max i j ∈ C <;> simp [nothing, dealt, Dealt.state, u, v]
/-- A change with the table, the keys and the handle of the change that moves nothing sets the shares alone. -/
theorem config_shares (κ a K) (whole shares) : let D := dealt F T N κ a K
    let d := { nothing C (κ.table, fun i => if i ∈ C then some (D.state E T N i) else none) with whole := whole, shares := shares }
    d.config F T N C κ (D.start F C) = ({ D with share i := d.share C (ringElement κ.ok) i (D.share i) } : Dealt).start F C := by
  refine (config_start ..).trans ?_
  unfold changed Dealt.start Dealt.state
  erw [table_nothing C (κ.table, fun i => if i ∈ C then some ((dealt F T N κ a K).state E T N i) else none)]
  refine congrArg (fun s => (⟨_, s, ()⟩ : Conf F T N)) (funext fun i => congrArg (fun k => (⟨⟨_, _, _, _, _, _, k⟩, _, _⟩ : State E))
    (funext fun j => ?_))
  by_cases u : min i j ∈ C <;> by_cases v : max i j ∈ C <;> simp [nothing, dealt, u, v]
theorem config_nothing : Leaves (fun y => (nothing C y.1).config F T N C y.2.1 y.2.2 = y.2.2) (opening F T N C) := by
  rw [opening_eq]
  exact Hop.leaves_bind (Hop.leaves_true _) fun κ _ a K => (config_shares F T N C κ a K false 0).trans
    (congrArg (fun x => ({ dealt F T N κ a K with share := x } : Dealt).start F C) (funext fun _ => add_zero _))
theorem contains : Contains := fun E F T N C mo A => by
  let rest (y : Given E × Keys × Conf F T N) := (A y.1).serve (model F T N).answer y.2.2 >>= fun r => goal F T N mo r.1 r.2
  have old : Graupel.forge F T N mo C A = ((Env.random Oracle.dist).law (opening F T N C >>= rest) True).toReal := by
    refine congrArg (fun p => ((Env.random Oracle.dist).law p True).toReal) ?_
    simp only [Model.game, Model.play, scheme, same E F T N, opening, bm]; rfl
  have new : forge F T N C mo (plain F T N C A) =
      ((Env.random Oracle.dist).law (opening F T N C >>= fun y => (Short y.2.1 ∧ ·) <$> rest y) True).toReal := by
    refine (forge_after F T N C mo (nothing C) A).trans (congrArg (fun p => ((Env.random Oracle.dist).law p True).toReal) ?_)
    refine bind_leaves (config_nothing F T N C) fun y e => ?_
    rw [e, moved_nothing]
  rw [old, new, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 ^ (-993 : ℝ) by positivity),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    ((pr_split _ _ rest fun y => Short y.2.1).trans (add_le_add_right ?_ _))
  exact (measure_keys F T N C fun κ => ¬ Short κ).trans_le Premise.dealt
theorem won : Won := fun _ F T N C d msg few =>
  ⟨fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1,
      fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩,
    (after_sure F T N C d (breaker F T N · msg) True fun _ D opens => Sure.mono (plays_breaker _) (by
      rintro _ ⟨e, e'⟩; rw [e, e']
      exact (sure_wins (shape_start D) few opens (fun _ _ _ _ _ => id) nofun).mono fun _ => (iff_true _).mpr)).trans (by simp [passes])⟩
theorem counts : Counts := fun E F T N C t I msg few many good any has pass d => by
  refine ⟨(after_sure F T N C d (fun pk => requested F T N pk t I msg t.signers.toList >>= fun _ => breaker F T N pk msg) False
      fun g D _ => (plays_requested D (fun _ => pass ..) few many good any has).bind ?_).trans (by simp),
    fun j m => (after_sure F T N C d (fun pk => requested F T N pk t I msg (t.signers.erase j).toList >>= fun _ =>
      breaker F T N pk msg) True fun g D opens => (requested_shape D (fun _ => pass ..) few many good _).bind ?_).trans
      (by simp [passes])⟩
  · rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨sh, -, view, h⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine sure_map.2 (sure_all _ fun _ => (iff_false _).mpr fun u => u.2 view _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl ?_⟩), fun i n _ => ?_,
      fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩)
    iterate 2 exact (h i n).elim fun _ u => u.released
    rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    · cases u
    · exact e ▸ m
  · rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨n, sh⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine (sure_wins sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_).mono fun _ => (iff_true _).mpr
    rintro _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
    exact ⟨j, m, (good j m).2, fun _ u => u.elim (fun u => by cases u.2) fun u => notMem_erase _ _ u.1⟩
theorem passes_mild {d : Change} (mild : Premise.Mild d) : 1 - 2 ^ (-993 : ℝ) ≤ passes d := by
  have all : 1 ≤ keyGenDist.toOuterMeasure {κ | Short (d.moved κ)} +
      keyGenDist.toOuterMeasure {κ | ∃ d, Premise.Mild d ∧ ¬ Short (d.moved κ)} := by
    refine le_trans ?_ (MeasureTheory.measure_union_le ..)
    exact ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun κ _ => (Classical.em (Short (d.moved κ))).imp_right (⟨d, mild, ·⟩)).ge
  have top (s) : keyGenDist.toOuterMeasure s ≠ ⊤ := ((keyGenDist.toOuterMeasure.mono (Set.subset_univ s)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))).trans_lt ENNReal.one_lt_top |>.ne
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, ENNReal.ofReal_ne_top⟩) (all.trans (add_le_add_right Premise.adds _))
  rw [ENNReal.toReal_add (top _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
  exact sub_le_iff_le_add.2 this
theorem often : Often := fun _ _ _ _ _ _ _ seed short => passes_mild (Premise.mild_of rfl rfl seed short short)

/-! ## The counts at a true release -/
open Graupel.Release (fromKeys Entry Reached)
/-- The answers of the game with a dealt key, with a record that reads the test on the keys κ. -/
def reading (test : Release.Test E) (κ : Keys) (x : Move (scheme F T N)) (g : Conf F T N × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Conf F T N × List Entry) :=
  (fun r => (r.1, r.2, Release.entries F T N test κ g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
theorem serve_reading (test) (p : Player F T N α) (κ g l) : (p.via fun x => call (Sum.inl x)).serve (Release.answer F T N C test)
    ((true, κ, g), l) = (fun r => (r.1, (true, κ, r.2.1), r.2.2)) <$> p.serve (reading F T N test κ) (g, l) := by
  induction p generalizing g l with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b g l)
  | ask x f ih =>
    refine (bm ..).trans ((bm ..).trans (Eq.trans ?_ ((mb ..).trans (bm ..)).symm))
    exact bind_congr fun r => ih _ _ _
/-- The run after the dealer, in the game with a dealt key. -/
def later (test : Release.Test E) (A : Graupel.Adversary F T N) (y : Given E × Keys × Conf F T N) : Prog Oracle Oracle.Ans Prop :=
  (A y.1).serve (reading F T N test y.2.1) (y.2.2, []) >>= fun r => Graupel.Release.goal F T N r.2.2 r.1 r.2.1
theorem dealt_form (test A) : (keyGen >>= fun κ => fromKeys F T N (reading F T N test κ) C A κ) =
    opening F T N C >>= later F T N test A := Eq.symm ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc keyGen _ _).trans rfl))
theorem plain_form (test A) : (opening F T N C >>= fun y => (plain F T N C A y.1).serve (Release.answer F T N C test)
      ((false, y.2), []) >>= fun r => (fun forged => r.2.1.1 ∧ Short r.2.1.2.1 ∧ forged) <$>
        Graupel.Release.goal F T N r.2.2 r.1 r.2.1.2.2) = opening F T N C >>= fun y => (Short y.2.1 ∧ ·) <$> later F T N test A y := by
  refine bind_leaves (config_nothing F T N C) fun y e => ?_
  refine (congrArg (· >>= _) (serve_reading F T N C test (A y.1) ((nothing C y.1).moved y.2.1)
    ((nothing C y.1).config F T N C y.2.1 y.2.2) [])).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
  rw [e, moved_nothing]
  exact bind_congr fun r => congrArg (· <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1) (funext fun _ => propext (and_iff_right rfl))
theorem short_near (rest : Given E × Keys × Conf F T N → Prog Oracle Oracle.Ans Prop) :
    let p := (Env.random Oracle.dist).Pr (opening F T N C >>= rest)
    let q := (Env.random Oracle.dist).Pr (opening F T N C >>= fun y => (Short y.2.1 ∧ ·) <$> rest y)
    q ≤ p ∧ p ≤ q + 2 ^ (-993 : ℝ) := by
  constructor
  · let both := opening F T N C >>= fun y => (y, ·) <$> rest y
    rw [show opening F T N C >>= rest = Prod.snd <$> both from ((mb ..).trans (bind_congr fun a => (mm ..).trans (id_map' _))).symm,
      show (opening F T N C >>= fun y => (Short y.2.1 ∧ ·) <$> rest y) = (fun r => Short r.1.2.1 ∧ r.2) <$> both from
        Eq.symm (by exact (mb ..).trans (bind_congr fun a => mm ..))]
    exact Env.pr_mono_map _ _ fun _ _ => And.right
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 ^ (-993 : ℝ) by positivity),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    ((pr_split _ _ rest fun y => Short y.2.1).trans (add_le_add_right ?_ _))
  exact (measure_keys F T N C fun κ => ¬ Short κ).trans_le Premise.dealt
theorem tie (test) (A : Graupel.Adversary F T N) :
    let p := (Env.random Oracle.dist).Pr (keyGen >>= fun κ => fromKeys F T N (reading F T N test κ) C A κ)
    Release.forge F T N C test (plain F T N C A) ≤ p ∧ p ≤ Release.forge F T N C test (plain F T N C A) + 2 ^ (-993 : ℝ) := by
  rw [dealt_form, show Release.forge F T N C test (plain F T N C A) = _ from
    congrArg (Env.random Oracle.dist).Pr (plain_form F T N C test A)]
  exact short_near F T N C _
/-- On the dealer's shares, the opening key reads what the shares of all signers read. -/
theorem opens_entries {κ : Keys} (pos : 0 < T) (a K) (g : Conf F T N)
    (h : ∀ i, Reached (Graupel.Release.dealt F T N κ a K i) (g.state i)) (x r) :
    Release.entries F T N Release.Opens κ g x r = Graupel.Release.entries F T N g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold Release.entries Graupel.Release.entries
  dsimp only
  cases told : State.run (g.state i) run with
  | told t rid view live =>
    have now := (h i).sound.run run
    rw [told] at now
    have sum := Graupel.Release.phase_sum (state := g.state) (c := a) (ok := κ.ok) pos now.1
      fun j _ => (h j).sound.secrets ▸ ⟨rfl, rfl⟩
    refine List.filterMap_congr fun b _ => congrArg _ (funext fun k => congrArg _ (funext fun l => if_congr ?_ rfl rfl))
    simp only [Release.Opens, Graupel.Release.Opens, Graupel.Release.plaintext, sum]
  | _ => rfl
theorem opens_form (pos : 0 < T) (A κ) :
    fromKeys F T N (reading F T N Release.Opens κ) C A κ = fromKeys F T N (Graupel.Release.answer F T N) C A κ := by
  refine congrArg _ (funext fun a => congrArg _ (funext fun K => congrArg (· >>= _) ?_))
  refine Graupel.Release.serve_eq (I := fun g => ∀ i, Reached (Graupel.Release.dealt F T N κ a K i) (g.1.state i)) (fun x g u => ?_)
    (fun x g u => Leaves.map _ (Graupel.Release.stays F T N x g.1 u)) _ _ fun _ => .start
  exact congrArg (· <$> _) (funext fun r => by rw [opens_entries F T N pos a K g.1 u])
theorem releases : Releases := fun E F T N C A => ⟨tie F T N C Release.Clear A, fun pos => by
  have := tie F T N C Release.Opens A
  rwa [funext (opens_form F T N C pos A), ← Graupel.Release.forge_eq] at this⟩
theorem inside : Inside := by
  have all (b) : Search.searching.passes b := trivial
  have right := Search.searching_dealt
  refine ⟨_, Search.searching_wide, Search.searching_alike, all, fun hash T N C t I msg few many most good any has =>
    (Luck.some_luck all right hash T N C t I msg few many most good any has).imp fun prf luck => ?_⟩
  have tiny {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have a := tiny (e := -990) (by norm_num); have b := tiny (e := -193) (by norm_num); have c := tiny (e := -993) (by norm_num)
  have pos : 0 < T := by omega
  intro F p
  have one := excuses _ F T N C t I msg few many good any has _ most (by positivity) right Search.searching_alike all
  obtain ⟨v', two⟩ := falseValue _ F T N C t I msg few many good any has all
  replace two := two.trans ((releases _ F T N C _).2 pos).2
  generalize (2 : ℝ) ^ (-990 : ℝ) = x, (2 : ℝ) ^ (-993 : ℝ) = y, (2 : ℝ) ^ (-193 : ℝ) = z at a b c one two
  refine ⟨((releases _ F T N C _).2 pos).1.trans (by linarith), v', ?_⟩
  have : (1 : ℝ) / 2 ^ 40 ≤ 57 / P4 - 56 / P4 := by norm_num [P4, P]
  linarith

/-! ## Offsets that are named whole -/
section
variable (rest : Keys → Given E → Conf F T N → Prog Oracle Oracle.Ans Prop)
/-- The rest of a game after the change, where the adversary sees the shares x and the parties hold the shares x'. -/
def onShares (κ : Keys) (K : Party × Party → Key) (x x' : Party → RQ) : Prog Oracle Oracle.Ans Prop :=
  let D (x) : Dealt := { dealt F T N κ 0 K with share := x }
  (Short κ ∧ ·) <$> rest κ (κ.table, fun i => if i ∈ C then some ((D x).state E T N i) else none) ((D x').start F C)
/-- A sharing of 0. -/
def zeros (a : Fin (T - 1) → RQ) (i : Party) : RQ := ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k
theorem seen_eq (κ K) {x y x' : Party → RQ} (h : ∀ i ∈ C, x i = y i) : onShares F T N C rest κ K x x' = onShares F T N C rest κ K y x' := by
  unfold onShares
  refine congrArg (fun v => (Short κ ∧ ·) <$> rest κ (κ.table, v) _) (funext fun i => ?_)
  exact if_ctx_congr Iff.rfl (fun u => congrArg (fun x : RQ => some (State.mk (Secrets.mk _ _ _ _ _ x _) _ _)) (h i u)) fun _ => rfl
theorem named_alike (few : #C < T) : (Env.random Oracle.dist).Pr (keyGen >>= fun κ =>
    sample (unif (Fin (T - 1) → RQ)) >>= fun _ => sample (unif _) >>= fun K => sample (unif _) >>= fun a =>
      onShares F T N C rest κ K (zeros T a) fun i => away C i • ringElement κ.ok + zeros T a i) =
    (Env.random Oracle.dist).Pr (opening F T N C >>= fun y => (Short y.2.1 ∧ ·) <$> rest y.2.1 y.1 y.2.2) := by
  rw [opening_eq]
  refine Eq.trans (b := (Env.random Oracle.dist).Pr (keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
    sample (unif _) >>= fun K => onShares F T N C rest κ K (fun i => ringElement κ.ok + zeros T a i) fun i =>
      ringElement κ.ok + zeros T a i)) ?_ (Eq.symm (congrArg _ ((Law.bind_assoc ..).trans rfl)))
  rw [Env.Pr, Env.Pr, law_bind, law_bind]
  refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun ⟨κ, s⟩ => congrArg _ ?_))
  obtain ⟨c, share, zero⟩ := Release.shift few (ringElement κ.ok)
  have same (K a) : onShares F T N C rest κ K (zeros T a) (fun i => away C i • ringElement κ.ok + zeros T a i) =
      onShares F T N C rest κ K (fun i => ringElement κ.ok + zeros T (a + c) i) fun i => ringElement κ.ok + zeros T (a + c) i := by
    rw [show (fun i => ringElement κ.ok + zeros T (a + c) i) = _ from funext (share a)]
    exact seen_eq F T N C rest κ K fun i u => ((congrArg (· + _) (zero i u)).trans (zero_add _)).symm
  simp only [same]
  generalize onShares F T N C rest κ = f
  let g (K a) := lawWith (Env.random Oracle.dist).answer
    (f K (fun i => ringElement κ.ok + zeros T a i) fun i => ringElement κ.ok + zeros T a i) s
  show (unif _).bind (fun _ => (unif _).bind fun K => (unif _).bind fun a => g K (a + c)) = (unif _).bind fun a => (unif _).bind (g · a)
  rw [PMF.bind_const, PMF.bind_comm]
  exact (PMF.bind_map _ (Equiv.addRight c) fun a => (unif _).bind (g · a)).symm.trans (congrArg (PMF.bind · _) (Graupel.unif_equiv _))
end
theorem shown_zeros (κ a₀ K) (a : Fin (T - 1) → RQ) : (fun i => (if i ∈ C then some ((dealt F T N κ a₀ K).state E T N i) else none).map
    fun s : State E => { s with secrets := { s.secrets with share := zeros T a i } }) = fun i =>
      if i ∈ C then some (({ dealt F T N κ 0 K with share := zeros T a } : Dealt).state E T N i) else none := funext fun i => by
  by_cases u : i ∈ C
  exacts [(congrArg (Option.map _) (if_pos u)).trans (if_pos u).symm, (congrArg (Option.map _) (if_neg u)).trans (if_neg u).symm]
theorem whole : Whole := fun E F T N C A few => by
  have still (κ : Keys) := moved_nothing (E := E) C (κ.table, fun _ => none) κ
  refine ⟨fun mo => Eq.trans ?_ ((named_alike F T N C (fun _ y w => (A y).serve (model F T N).answer w >>= fun r => goal F T N mo r.1 r.2)
    few).trans (Eq.symm ((forge_after F T N C mo (nothing C) A).trans (congrArg _ (bind_leaves (config_nothing F T N C)
      fun y u => by rw [u, moved_nothing]))))), fun test => Eq.trans ?_ ((named_alike F T N C (fun κ y w => later F T N test A (y, κ, w))
    few).trans (congrArg (Env.random Oracle.dist).Pr (plain_form F T N C test A)).symm)⟩
  all_goals
    first | unfold forge | unfold Release.forge
    rw [opening_eq]
    refine congrArg _ ((Law.bind_assoc ..).trans (bind_congr fun κ => congrArg (Prog.draw _) (funext fun a₀ =>
      congrArg (Prog.draw _) (funext fun K => congrArg (Prog.draw _) (funext fun a => ?_)))))
  · refine (congrArg (· >>= _) (serve_after F T N C _ _ _)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
    refine (congrArg₂ (fun y w => (A (κ.table, y)).serve (model F T N).answer w >>= _) (shown_zeros F T N C κ a₀ K a)
      (config_shares F T N C κ a₀ K true (zeros T a))).trans (bind_congr fun _ => congrArg (· <$> _) (funext fun _ => propext ?_))
    exact (and_iff_right rfl).trans (and_congr_left' (iff_of_eq (congrArg Short (still κ))))
  refine (congrArg (· >>= _) (serve_reading F T N C test _ _ _ [])).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
  have step (k : Keys) (e : k = κ) (y y' w w') (hy : y = y') (hw : w = w') :
      ((A (κ.table, y)).serve (reading F T N test k) (w, []) >>= fun r =>
        (fun forged => (true : Prop) ∧ Short k ∧ forged) <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1) =
      ((A (κ.table, y')).serve (reading F T N test κ) (w', []) >>= fun r => (Short κ ∧ ·) <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1) := by
    subst e hy hw
    exact bind_congr fun _ => congrArg (· <$> _) (funext fun _ => propext (and_iff_right rfl))
  exact step _ (still κ) _ _ _ _ (shown_zeros F T N C κ a₀ K a) (config_shares F T N C κ a₀ K true (zeros T a))
end Graupel.Tamper.Control
