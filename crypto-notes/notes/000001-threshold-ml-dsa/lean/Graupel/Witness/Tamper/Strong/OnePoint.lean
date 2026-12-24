import Graupel.Witness.IdealKeygen.Strong.Spec
import Graupel.Witness.Tamper.Strong.After
/-! # Graupel after a steered key generation: a released attempt excuses one point at most -/
noncomputable section
namespace Graupel.Tamper.Strong.Single
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Control.More (Good)
open Graupel.Control.Trace (Whole good_move sure_value)
open Graupel.Release (Entry)
open Graupel.Release.Marks (Mark ReleasedOn picked)
open Graupel.Release.Marks.Up (pointsVal pickedVal pointVal eventPoints fixed_picked)
open Graupel.Tamper.Control (opening_eq config_start)
open Graupel.Tamper.Release (Test)
open Graupel.Tamper.Strong.Control (manyPoints)
attribute [local irreducible] Short Proof.Signer.least offsetPoint firstGood
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {c : Conf F T N} {k : List Mark} {h : Threshold.Holding types} {msg : Bytes}
variable (g c h msg) in
def At (r : Request types) (a : Attempt) (y : Bytes) : Prop := ∃ i run o z n rid I v x a₀,
  Event.step (S := scheme F T N) i run (.inr (Input.openers o)) (Output.valueShares z) n ∈ c.log.events ∧
  More.Opened c.log i run r v ∧ r.aux = .inr (rid, I) ∧ a₀ ∈ I ∧ bodiesOf F T N c.log i rid = some x ∧
  IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest c.log h j} i ∧
  pointVal g c.log.pub.A (Proof.Hops.Core.muOf (fun y => g (.H y)) c.log.pub.pk msg) r.signers rid x o a = some y
theorem At.one (w : ∃ l, Good (c, l)) {r a y y'} (u : At g c h msg r a y) (u' : At g c h msg r a y') : y = y' := by
  obtain ⟨l, tied, -, -⟩ := w
  obtain ⟨i, run, o, z, n, rid, I, v, x, a₀, ev, op, aux, held, b, least, pt⟩ := u
  obtain ⟨i', run', o', z', n', rid', I', v', x', _, ev', op', aux', -, b', least', pt'⟩ := u'
  obtain rfl := least.unique least'
  cases aux.symm.trans aux'
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ op op' aux aux held held
  cases (tied.second _ _ _ _ _ ev).2.2 _ _ _ ev'
  cases b.symm.trans b'
  exact Option.some.inj (pt.symm.trans pt')
theorem at_of (w : ∃ l, Good (c, l)) {y} (m : y ∈ pickedVal F T N g c.log msg k h) :
    ∃ r o a, r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N k c.log r o a ∧ At g c h msg r a y := by
  have ⟨_, tied, _, named⟩ := w
  obtain ⟨_, a₀, b⟩ := List.mem_flatten.1 m
  obtain ⟨e, ev, rfl⟩ := List.mem_map.1 a₀
  unfold eventPoints at b
  split at b
  swap; · cases b
  next i run o _ _ =>
  cases q : requestOf F T N c.log i run <;> rw [q] at b
  · cases b
  next r =>
  obtain ⟨r, rid⟩ := r
  cases q' : bodiesOf F T N c.log i rid <;> simp only [q', Option.elim] at b
  · cases b
  obtain ⟨a, -, pt⟩ := List.mem_filterMap.1 b
  split_ifs at pt with v
  obtain ⟨rfl, rfl, rel, least⟩ := v
  obtain ⟨view, v', z, rfl, enough, all⟩ := id rel
  obtain ⟨e, ev', u⟩ := List.exists_of_findSome?_eq_some q
  split at u
  swap; · cases u
  split_ifs at u with same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨⟨_, I⟩, aux, e⟩ := Option.map_eq_some_iff.1 u
  cases e
  replace aux := Sum.getRight?_eq_some_iff.1 aux
  obtain ⟨⟨⟨a₁, live⟩, ρ, _, _, began, -, -, third⟩, -⟩ := all _ least.1.1 least.1.2
  obtain ⟨_, _, _, _, opened, aux', held⟩ := tied.third _ _ _ _ _ third
  obtain ⟨_, _, _, ev₃⟩ := id opened
  cases named.once _ _ _ _ began ⟨_, _, ev₃⟩
  cases aux.symm.trans aux'
  obtain ⟨⟨_, view', _, _, _, first⟩, -, -⟩ := tied.second _ _ _ _ _ ev
  cases named.once _ _ _ _ ⟨_, _, ev'⟩ ⟨_, _, first⟩
  exact ⟨_, _, _, rfl, rfl, rel, _, _, _, _, _, _, I, view', _, a₁, ev, ⟨_, _, _, first⟩, aux, held _ live, q', least, pt⟩
theorem sure_few (w : ∃ l, Good (c, l)) (x) : Sure g (manyPoints F T N k x c) Not :=
  sure_map.2 ((sure_value (fixed_picked ..)).mono fun _ e no => no (e ▸ ⟨fun q a => epsilon (At g c x.1 x.2 q a), fun _ m =>
    let ⟨q, o, a, u, u', rel, at'⟩ := at_of (c := c) (k := k) w m
    ⟨q, o, a, u, u', rel, At.one w at' (epsilon_spec ⟨_, at'⟩)⟩⟩))
theorem few_of {Q : Type} {R : Q → Type} (G : Course F T N R) (I : G.σ → Prop)
    (start : ∀ i κ (D : Dealt), I (G.start (i, κ, D.start F C)).2)
    (move : ∀ g x s, I s → Sure g (G.answer x s) fun r => I r.2) (good : ∀ s, I s → ∃ l, Good (G.config s, l))
    (A : Given E → Prog Q R (Threshold.Holding types × Bytes)) : G.success C (manyPoints F T N) A = 0 := by
  have run (g) (p : Prog Q R (Threshold.Holding types × Bytes)) : ∀ s, I s → Sure g (p.serve G.answer s) fun r => I r.2 := by
    induction p with
    | ret a => exact fun _ => id
    | draw _ k ih => exact fun s u b _ => ih b s u
    | ask x k ih => exact fun s u => (move g x s u).bind fun r e => ih _ _ e
  refine chance_zero _ fun g => sure_bind.2 (sure_map.2 ?_)
  rw [opening_eq]
  exact sure_skip fun κ _ _ _ _ => (run g _ _ (start ..)).bind fun r u =>
    sure_map.2 ((sure_few (good _ u) _).mono fun _ v w => v w.2)
variable (C) in
def Held (s : Bool × Keys × Conf F T N) : Prop := (s.1 = false → ∃ D : Dealt, s.2.2 = D.start F C) ∧ ∃ l, Good (s.2.2, l)
theorem Held.start (κ) (D : Dealt) (b) : Held C (b, κ, (D.start F C : Conf F T N)) :=
  ⟨fun _ => ⟨D, rfl⟩, (Whole.start (g := fun z => z.dist.support_nonempty.some) D).1⟩
theorem Held.move {test : Test E} {s} (u : Held C s.1) (x) : Sure g (Release.answer F T N C test x s) fun r =>
    Held C r.2.1 ∧ (onBelow Move.isOracle x → r.2.1.1 = s.1.1) := by
  obtain ⟨⟨b, κ, c⟩, l⟩ := s
  rcases x with x | d <;> refine sure_map.2 ?_ <;> rw [Tamper.answer]
  · split_ifs with go
    swap; · exact ⟨u, fun _ => rfl⟩
    refine sure_map.2 ?_
    cases x with
    | oracle z => exact ⟨u, fun _ => rfl⟩
    | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨u, fun _ => rfl⟩)
    | ideal _ x => exact x.elim
    | step i run x =>
      obtain rfl : b = true := go.resolve_right nofun
      obtain ⟨l', w⟩ := u.2
      exact (good_move w (.step i run x)).mono fun _ v => ⟨⟨nofun, v⟩, fun _ => rfl⟩
  · cases b
    swap; · exact ⟨u, nofun⟩
    obtain ⟨D, e⟩ := u.1 rfl
    obtain rfl : c = D.start F C := e
    refine ⟨?_, nofun⟩
    show Held C (true, d.moved κ, d.config F T N C κ (D.start F C))
    rw [config_start]
    exact .start ..
theorem onePoint_tamper (E : Evaluator) (F : Primitives E) (T N C test) (A) :
    (course F T N C test).success C (manyPoints F T N) A = 0 :=
  few_of (course F T N C test) (fun s => Held C s.1) (fun _ _ _ => .start ..) (fun _ x _ u => (u.move x).mono fun _ v => v.1)
    (fun _ u => u.2) A
variable (C) in
def Drawing (s : Bool × (Bool × Keys × Conf F T N) × List Entry) : Prop := Held C s.2.1 ∧ (s.1 = false → s.2.1.1 = false)
theorem Drawing.move {test s} (u : Drawing C s) (x) : Sure g (IdealKeygen.answer F T N C test x s) fun r => Drawing C r.2 := by
  obtain ⟨b, ⟨b', κ, w⟩, l⟩ := s
  rcases x with x | c <;> rw [IdealKeygen.answer] <;> split_ifs with go
  · exact sure_map.2 ((Held.move (s := ((b', κ, w), l)) u.1 x).mono fun _ v => ⟨v.1, fun e =>
      (v.2 (go.resolve_left (Bool.eq_false_iff.1 e))).trans (u.2 e)⟩)
  · exact u
  · exact u
  obtain ⟨D, e⟩ := u.1.1 (u.2 (Bool.eq_false_iff.2 go))
  obtain rfl : w = D.start F C := e
  exact fun κ' _ => ⟨.start κ' { D with table := IdealKeygen.fill (κ'.table.bodiesSk, κ'.table.bodiesOk) D.table } false, nofun⟩
theorem onePoint_ideal (E : Evaluator) (F : Primitives E) (T N C test) (A) :
    (IdealKeygen.Strong.course F T N C test).success C (manyPoints F T N) A = 0 :=
  few_of (IdealKeygen.Strong.course F T N C test) (Drawing C) (fun _ _ _ => ⟨.start .., fun _ => rfl⟩) (fun _ x _ u => u.move x)
    (fun _ u => u.1.2) A
open Graupel.Control.Trace (goal_le either sure_valid sure_point) in
theorem off_wins {Q : Type} {R : Q → Type} (G : Course F T N R) (A : Given E → Prog Q R (Forgery types)) :
    G.success C (Control.offPick F T N) A ≤
      G.success C (Graupel.Release.Marks.pointGoal F T N) fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y := by
  simp only [Course.success, Proof.Text.serve_map, bm, ← LawfulMonad.bind_assoc]
  refine goal_le fun g => sure_all _ fun r => either
    (Sure.image ((sure_valid ..).next ((sure_value (Graupel.Release.Marks.Up.fixed_spots ..)).next ((sure_value (fixed_picked ..)).next rfl))))
    (Sure.image (sure_point _)) (.imp_right fun u => ⟨u.1.2, .inl ⟨_, List.mem_singleton_self _, u.1.1, u.2 _ (List.mem_singleton_self _)⟩⟩)
end Graupel.Tamper.Strong.Single
