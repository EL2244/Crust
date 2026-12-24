import Graupel.Keygen.Joins.Proof.Staged.Held
import Graupel.Keygen.Joins.Statement.Signing
import Graupel.Turns.Keys.Main
import Graupel.Turns.Keys.Strong.Main
/-! # Graupel with no dealer: the forms fit, and the bounds carry over -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold
open Tamper (Change)
open Tamper.Release (Test entries)
open Turns.Keys (graupel Noting)
open Links.Trim (Calm Near Inside cut scheme_cut scheme_inside)
open IdealKeygen (Blind)
open IdealKeygen.Seeding (liftState Plain)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (blind : Blind E)
namespace Signing

/-! ## Steps -/
theorem calm_only {α : Type} {p : Code E α} (u : Luck.Some.Only Plain p) : Calm Plain p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem calm_primitives (k) (x : Call E) (u : Plain x) : Calm NoHalves (primitives F k x) := by
  rcases x with z | _ | _
  · cases z <;> first | exact ⟨trivial, fun _ => trivial⟩ | cases u
  all_goals trivial
include blind in
theorem scheme_seed (s : Key) (i r x c) (u : State E) : (scheme F T N).step i r x c (liftState s none u) =
    (fun y => (y.1, liftState s none y.2)) <$> (scheme F T N).step i r x c u := by
  obtain ⟨p, run, batch⟩ := u
  refine (congrArg Threshold.onOracles ?_).trans (via_map ..)
  show (input p x).elim _ (fun x => _ <$> (step ⟨{ p with table := IdealKeygen.seeded s p.table }, run, batch⟩ r x).via (primitives F p.keys)) =
    _ <$> (input p x).elim _ fun x => _ <$> (step ⟨p, run, batch⟩ r x).via (primitives F p.keys)
  cases input p x
  · rfl
  simp only [Option.elim]
  rw [IdealKeygen.Seeding.step_seed blind, via_map, IdealKeygen.Seeding.step_secrets p, via_map]
  exact (Functor.map_map ..).trans ((Functor.map_map ..).trans (Eq.symm ((Functor.map_map ..).trans (Functor.map_map ..))))
theorem calm_step (i r x c) (u : State E) : Calm (Sum.elim NoHalves fun _ => True) ((scheme F T N).step i r x c u) := by
  refine calm_via (G := NoHalves) (p := (input u.secrets x).elim _ _) ?_ fun _ q => ⟨q, fun _ => trivial⟩
  cases input u.secrets x
  exacts [trivial, Near.map (calm_via (calm_only (IdealKeygen.Seeding.plain_step ..)) (calm_primitives F _)) fun _ => trivial]

/-! ## The record -/
include blind in
theorem entries_eq (t t' : Test E) (κ κ' s) (g g' : Config (scheme F T N)) (i run x r) (e : ∀ p, t κ (recut N s p) = t' κ' p)
    (st : g.state i = cut N (liftState s none (g'.state i))) :
    entries F T N t κ g (.step i run x) r = entries F T N t' κ' g' (.step i run x) r := by
  rcases x with c | (_ | _ | _ | _ | _ | _ | v')
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  simp only [entries, st]
  show (match State.run (g'.state i) run with | .told _ _ view live => _ | _ => _) = _
  cases State.run (g'.state i) run <;> try rfl
  obtain ⟨-, rest⟩ := blind s (State.secrets (g'.state i)).table
  obtain ⟨va, re, sw⟩ := rest (State.secrets (g'.state i)).id
  refine List.filterMap_congr fun a _ => congrArg _ (funext fun k => congrArg _ (funext fun l => if_congr (iff_of_eq ?_) ?_ rfl))
  · exact congrFun (congrFun (congrFun (e _) a) k) l
  · unfold Release.padInputs Evaluator.lockInput
    simp only [cut, liftState, va, re, sw]; rfl
theorem entries_party {t : Test E} {κ} {g : Config (scheme F T N)} {i run x r} : ∀ y ∈ entries F T N t κ g (.step i run x) r, y.1 = i := by
  intro y m
  rcases x with c | (_ | _ | _ | _ | _ | _ | v')
  any_goals exact absurd m List.not_mem_nil
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals exact absurd m List.not_mem_nil
  simp only [entries] at m
  split at m
  · obtain ⟨a, -, m⟩ := List.mem_filterMap.1 m
    obtain ⟨k, -, m⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨l, -, m⟩ := Option.bind_eq_some_iff.1 m
    split_ifs at m
    cases m; rfl
  · exact nomatch m

/-! ## The goals -/
section
variable (s : Key) (w : Log (scheme F T N))
theorem reach_seed (b k k') : (model F T N).Reach (reseed s w) b k k' ↔ (model F T N).Reach w b k k' :=
  ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a,
    fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a⟩
theorem line_seed (b k k') : (model F T N).Line (reseed s w) b k k' ↔ (model F T N).Line w b k k' :=
  ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v,
    fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v⟩
end
theorem calm_hash (y : Bytes) : Calm NoHalves (call (R := Oracle.Ans) (Oracle.H y)) := ⟨trivial, fun _ => trivial⟩
theorem calm_picked (l w h msg) : Calm NoHalves (Release.Marks.picked F T N l w h msg) := by
  have shake (y) : Calm Plain (shake (E := E) y) := ⟨trivial, fun _ => trivial⟩
  have point (A μ S rid x o a) : Calm Plain (Release.Marks.pointOf (E := E) A μ S rid x o a) := by
    refine Near.seq (Near.map (Near.each fun j => Near.ite (fun _ => Near.map ⟨trivial, fun _ => trivial⟩ fun _ => trivial) fun _ => trivial)
      fun _ => trivial) fun y => ?_
    cases y
    exacts [trivial, Near.seq (Near.each fun _ => shake _) fun _ => Near.seq (Near.each fun _ => Near.map (shake _) fun _ => trivial) fun _ => trivial]
  refine calm_via (G := Plain) (Near.seq (calm_digest shake ..) fun μ => Near.map (Near.mapM (fun y => ?_) _) fun _ => trivial) (calm_primitives F _)
  split
  · rename_i c run o _ _
    cases requestOf F T N w c run with
    | none => trivial
    | some r =>
      simp only [Option.elim]
      cases bodiesOf F T N w c r.2
      exacts [trivial, Near.map (Near.each fun _ => Near.ite (fun _ => point ..) fun _ => trivial) fun _ => trivial]
  · trivial

/-! ## The forms fit -/
/-- A form on Graupel's own scheme fits if its record and its goal do. -/
def fits (blind : Blind E) {Y α : Type} {note : Test E → Noting (scheme F T N) Y} {win : List Y → Goal (scheme F T N) α} {out : α → α}
    (a : ∀ (t t' : Test E) κ κ' s (g g' : Config (scheme F T N)) i run x r, (∀ p, t κ (recut N s p) = t' κ' p) →
      g.state i = cut N (liftState s none (g'.state i)) → note t κ g (.step i run x) r = note t' κ' g' (.step i run x) r)
    (b : ∀ t κ g z r, note t κ g (.oracle z) r = []) (c : ∀ l y s w u u', win l y ⟨reseed s w, u, ()⟩ = win l y ⟨w, u', ()⟩)
    (d : ∀ l y g, Calm NoHalves (win l y g)) :
    Form.Fits (⟨graupel F T N C, model F T N, .alone, fresh, (), id, note, win, out⟩ : Form E (scheme F T N) Change Y α) T N C where
  sound := Routing.alone_sound
  β := Fin (T - 1) → RQ
  μ := unif _
  first κ K x i := (⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩ : State E)
  Inv := Inside N
  noAsk := inferInstanceAs (IsEmpty Empty)
  deal := by
    refine .trans (.of_eq ?_) (.right _ fun κ => Prog.Same.sample_swap _ _ _)
    simp only [graupel, Tamper.dealer, _root_.map_bind, map_pure, Routing.alone, via_self]
  base _ := rfl
  change κ K e b κ' d h i m whole handle := by
    simp only [graupel, Change.state, Change.share, fresh, id, whole, handle, m, false_or, if_true, Option.getD_some]; rfl
  load _ _ := rfl
  fresh p e := ⟨rfl, e, fun _ => trivial, fun _ _ e => nomatch e⟩
  step i run x c st hi inv := ⟨fun s => (scheme_cut F T (s := liftState s none st) ⟨inv.id, inv.size, inv.run, inv.batch⟩ hi run x c).trans
    ((congrArg _ (scheme_seed F T N blind ..)).trans (Functor.map_map ..)), scheme_inside F T inv hi run x c, calm_step F T N ..⟩
  allows _ _ _ _ _ := Iff.rfl
  note t t' κ κ' s g g' i run x r e _ st := a t t' κ κ' s g g' i run x r e st
  silent := b
  win l y s g g' log := by
    obtain ⟨w, u, ⟨⟩⟩ := g; obtain ⟨w', u', ⟨⟩⟩ := g'
    cases log; exact c ..
  quiet := d
def plainFits : (plain F T N C).Fits T N C := fits F T N C blind (entries_eq F T N blind) (fun _ _ _ _ _ => rfl)
  (fun _ _ _ _ _ _ => by simp only [Release.goal, Model.forged, Model.valid, Model.Protects, Model.New, reach_seed, line_seed]; rfl)
  fun _ _ _ => Near.seq (Near.seq (calm_accepts calm_hash ..) fun _ => trivial) fun _ => trivial
def listsFits (form n) : (lists F T N C form n).Fits T N C := fits F T N C blind
  (fun t t' κ κ' s g g' i run x r e st => by
    rw [Turns.Keys.Strong.Plain.noting, Turns.Keys.Strong.Plain.noting, entries_eq F T N blind t t' κ κ' s g g' i run x r e st]
    exact List.map_congr_left fun y m => by rw [entries_party F T N y m, st]; rfl)
  (fun _ _ _ _ _ => rfl)
  (fun _ ⟨_, _, _⟩ _ _ _ _ => by
    cases form <;> simp only [Turns.Keys.Strong.Plain.goal, Release.Marks.pointGoal, Release.Marks.moreGoal, Model.oneMore, Model.Protects,
      reach_seed] <;> rfl)
  fun _ ⟨_, _, _⟩ _ => by
    cases form
    · refine Near.seq (Near.mapM (fun _ => Near.seq (calm_accepts calm_hash ..) fun _ => Near.seq (calm_recompute calm_hash ..) fun _ => ?_) _)
        fun _ => Near.seq (calm_picked F T N ..) fun _ => trivial
      trivial
    · exact Near.seq (Near.mapM (fun _ => calm_accepts calm_hash ..) _) fun _ => trivial

/-! ## The claims -/
theorem staged : Signing.Staged := fun c _ F T N C blind fit =>
  ⟨(plainFits F T N C blind).staged c blind fit, ((plainFits F T N C blind).held _).staged c blind fit, fun form n =>
    ⟨(listsFits F T N C blind form n).staged c blind fit, ((listsFits F T N C blind form n).held _).staged c blind fit⟩⟩
end Signing
theorem Count.error_eq (c : Count) (ε : ℝ) : c.ideal.error ε = ε := by cases c <;> rfl
/-- Requests for a share may count as messages. -/
theorem bounded_held {Aux Mark O X α : Type} {RO : O → Type} {S : Scheme (Turns.Keys.terms Aux Mark) O RO} {W : OnRequest.Rule S}
    {A : Turns.Keys.Player .ideal W.scheme X α} {qH M} (b : Turns.Keys.Bounded .ideal A qH M) : Turns.Keys.BoundedHeld .ideal W A qH M := by
  refine fun y => ⟨(b y).1, ?_⟩
  have := (b y).2
  clear b
  generalize A y = p at this
  induction p generalizing M with
  | ret a => trivial
  | draw q k ih => exact fun v m => ih v (this v m)
  | ask x k ih =>
    have le : (Sum.elim (Sum.elim W.isMessage fun _ => true) (fun _ => true) x).toNat ≤ (!Turns.Keys.isOracle .ideal x).toNat := by
      rcases x with ((_ | _ | _ | _) | _) | _ <;> first | exact le_rfl | exact Bool.toNat_le _
    exact ⟨le.trans this.1, fun r => Law.calls_mono (ih r (this.2 r)) (Nat.sub_le_sub_left le _)⟩
theorem leaves_first {H : Type} (n : ℕ) (a : H × Bytes × List Sig) : (first n a).2.2.length ≤ n := List.length_take_le ..
namespace Signing
theorem unforgeable (carries : Links.Joins.Own.Carries) : Signing.Unforgeable := fun c E F T N C blind fit x hx y hy ε e r =>
  have step := staged c E F T N C blind fit
  ⟨Form.secure_of c carries step.1 fun z _ _ _ _ b => (Turns.Keys.counts E F T N .ideal C c.ideal ε _ e r).trans
      ((add_le_add (Turns.Keys.forge_le (o := .ideal) hx z.2.1 z.2.2.1 z.2.2.2 e r hy b) (by rw [c.error_eq, sub_self])).trans_eq (add_zero _)),
    Form.secure_of c carries step.2.1 fun z _ _ qH M b => c.error_eq ε ▸
      Turns.Keys.on_request .ideal c.ideal x hx y hy E F T N C ε _ qH M z.2.1 z.2.2.1 z.2.2.2 e r (bounded_held b)⟩
theorem lists (carries : Links.Joins.Own.Carries) : Signing.Lists := fun c E F T N C blind fit x hx y hy ε e r form n =>
  have step := (staged c E F T N C blind fit).2.2 form n
  have bound (z : Program.Sized T N C) (qH M) := Turns.Keys.strong form .ideal c.ideal x hx y hy E F T N C ε qH M n z.2.1 z.2.2.1 z.2.2.2 e r
  ⟨Form.secure_of c carries step.1 fun z _ B qH M b => c.error_eq ε ▸ (bound z qH M).1 _ b (Form.leaves_staged c (leaves_first n) B),
    Form.secure_of c carries step.2 fun z _ B qH M b => c.error_eq ε ▸ (bound z qH M).2 _ (bounded_held b) (Form.leaves_staged c (leaves_first n) B)⟩
end Signing
end Graupel.Keygen.Joins
