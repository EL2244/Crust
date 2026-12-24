import Graupel.Keygen.Joins.Proof.Resharing.Machine
import Graupel.Reshare.Strong.Proof.Picks
/-! # Resharing after key generation: the model, the records and the goals do not read the seed -/
noncomputable section
namespace Graupel.Reshare.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Keygen.Links.Trim
open IdealKeygen (Blind)
open IdealKeygen.Seeding (liftState Plain)
open AfterKeygen (relog reevent entries handles)
open Strong (Win pointGoal points picked baseOracle)
open Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} (s : Key) {α : Type}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

def reseeded (w : Log (scheme F)) : Log (scheme F) := ⟨(IdealKeygen.seeded s w.pub.1, w.pub.2), w.events⟩
variable (w : Log (scheme F))
theorem reach_seed : (model F).Reach (reseeded s w) = (model F).Reach w := by
  funext b h₀ h
  refine propext ⟨fun m => ?_, fun m => ?_⟩ <;> induction m with
  | first => exact .first
  | next _ a ih => exact .next ih a
theorem line_seed : (model F).Line (reseeded s w) = (model F).Line w := by
  funext b h₀ h
  refine propext ⟨fun m => ?_, fun m => ?_⟩ <;> induction m with
  | first => exact .first
  | next _ a n k ih => exact .next ih a n k
theorem protects_seed : (model F).Protects (reseeded s w) = (model F).Protects w := by
  funext b h
  simp only [Model.Protects, reach_seed]; rfl
/-- The goal has one value on a log under either hash and seed, and it calls no oracle for halves. -/
def Blank (win : Win E L kem α) : Prop := ∀ (F : Prims E L kem.CT) l a, (∀ F' s (w : Log (scheme F')),
  win F l a (reseeded s (relog F w)) = win F' l a w) ∧ ∀ w, Calm (Sum.elim NoHalves fun _ => True) (win F l a w)
theorem calm_accepts {Q : Type} {R : Q → Type} {G : Q → Prop} {H : Bytes → Prog Q R Out} (h : ∀ x, Calm G (H x)) (k m σ) :
    Calm G (recompute H k m σ) ∧ Calm G (accepts H 55 k m σ) := by
  have a : Calm G (recompute H k m σ) := Near.seq (Near.seq (h _) fun _ => Near.seq (h _) fun _ => trivial) fun _ =>
    Near.seq (h _) fun _ => trivial
  exact ⟨a, Near.seq (Near.seq a fun _ => Near.seq (h _) fun _ => trivial) fun _ => trivial⟩
theorem blank_plain : Blank (plainGoal (E := E) (L := L) (kem := kem)) := fun F l a => by
  refine ⟨fun F' s w => ?_, fun w => Near.seq (Near.seq (calm_accepts (fun _ => Near.call trivial) ..).2 fun _ => trivial) fun _ => trivial⟩
  have : Release.Unsigned F l (reseeded s (relog F w)) a = Release.Unsigned F l (relog F w) a := by
    simp only [Release.Unsigned, Model.New, line_seed]; rfl
  simp only [plainGoal, Model.valid, protects_seed, this, AfterKeygen.unsigned_relog, AfterKeygen.protects_relog]; rfl
theorem calm_points (msg P) : Calm Plain (points w msg P) := by
  have one (A μ S rid x o a) : Calm Plain (Release.Marks.pointOf (E := E) A μ S rid x o a) := by
    refine Near.seq (Near.map (Near.each fun j => Near.ite (fun _ => Near.map (Near.call trivial) fun _ => trivial) fun _ => trivial)
      fun _ => trivial) fun y => ?_
    cases y
    · trivial
    · exact Near.seq (Near.each fun _ => Near.call trivial) fun _ =>
        Near.seq (Near.each fun _ => Near.map (Near.call trivial) fun _ => trivial) fun _ => trivial
  refine Near.seq (Near.seq (Near.call trivial) fun _ => Near.seq (Near.call trivial) fun _ => trivial) fun μ =>
    Near.map (Near.mapM (fun e => ?_) _) fun _ => trivial
  split
  swap; · trivial
  next c run o _ _ =>
  rcases Strong.requestOf w c run with _ | ⟨q, rid⟩
  · trivial
  show Calm _ ((Strong.bodiesOf w c rid).elim _ _)
  cases Strong.bodiesOf w c rid
  · trivial
  · exact Near.map (Near.each fun a => Near.ite (fun _ => one ..) fun _ => trivial) fun _ => trivial
theorem blank_points : Blank (pointGoal (E := E) (L := L) (kem := kem)) := fun F l ⟨h, msg, S⟩ => by
  refine ⟨fun F' s w => Eq.trans ?_ (Strong.pointGoal_relog l w F (h, msg, S)), fun w => ?_⟩
  · have : picked l (reseeded s (relog F w)) h msg = picked l (relog F w) h msg := by
      unfold picked; rw [line_seed]; rfl
    simp only [pointGoal, this, protects_seed]; rfl
  refine Near.seq (Near.mapM (fun σ => Near.seq (calm_accepts (fun _ => Near.call trivial) ..).2 fun _ =>
    Near.seq (calm_accepts (fun _ => Near.call trivial) ..).1 fun _ => Near.pure trivial) _) fun _ => Near.seq ?_ fun _ => trivial
  refine near_via (near_via (H := NoHalves) (calm_points w msg _) ?_) fun z a => Near.call a
  rintro (z | _ | _) a
  exacts [Near.call (by cases z <;> trivial), trivial, trivial]

/-! ## The records -/
variable {s} {core core' : Seat L → Core E L} {m : Seat L}
theorem entries_lift (blind : Blind E) {t t' : Test E} {κ κ'} (fit : ∀ p, t κ { p with table := IdealKeygen.seeded s p.table } = t' κ' p)
    (e : core m = liftCore s (core' m)) (r x y) :
    entries F t κ core (.step m r x) y = entries (rehashed F) t' κ' core' (.step m r x) y := by
  unfold entries
  rcases x with _ | (_ | _ | _ | _ | _ | _ | _) | _
  iterate 7 rfl
  swap; · rfl
  rcases y with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  iterate 9 rfl
  swap; · rfl
  dsimp only
  rw [e]
  rcases core' m with ⟨_, _, _, _ | ⟨p, run, batch⟩, _⟩
  · rfl
  show (match run r with | .told _ _ view live => _ | _ => _) = match run r with | .told _ _ view live => _ | _ => _
  cases run r <;> try rfl
  obtain ⟨-, rest⟩ := blind s p.table
  obtain ⟨va, re, sw⟩ := rest p.id
  refine List.filterMap_congr fun a _ => congrArg _ (funext fun k => congrArg _ (funext fun l => if_congr (iff_of_eq ?_) ?_ rfl))
  · exact congrFun (congrFun (congrFun (fit p) a) k) l
  · unfold Graupel.Release.padInputs Evaluator.lockInput
    simp only [liftState, va, re, sw]; rfl
theorem handles_lift (e : core m = liftCore s (core' m)) (r x y) : handles (rehashed F) core' (.step m r x) y =
    (handled F core (.step m r x) y).map fun v => F.hash (.inr (.handle v.1 v.2)) := by
  rcases x with _ | _ | (_ | _ | _ | _ | _)
  iterate 6 rfl
  rcases y with _ | ⟨_ | (_ | _ | _ | _ | _ | _ | _ | _), _⟩
  iterate 9 rfl
  unfold handles handled
  dsimp only
  rw [e, show (liftCore s (core' m)).runs = (core' m).runs from rfl]
  cases (core' m).runs r <;> rfl

/-! ## Keys and tests -/
section
open IdealKeygen.Written (keysAt)
open IdealKeygen.Seeding (liftKeys)
theorem keys_turn (ρ s u : Key) : (keysAt ρ s).via (turn s u) = liftKeys s <$> keysAt ρ u := by
  have a : turn s u (.halvesSk s) = call (Oracle.halvesSk u) := by rw [turn, Equiv.swap_apply_left]
  have b : turn s u (.halvesOk s) = call (Oracle.halvesOk u) := by rw [turn, Equiv.swap_apply_left]
  simp only [keysAt, via_bind, via_call, via_sample, via_pure, a, b, _root_.map_bind, map_pure]; rfl
theorem keys_seeds (ρ u : Key) : Leaves (fun κ => κ.table.ρ = ρ ∧ κ.table.seed = u) (keysAt ρ u) :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
theorem draw_lift (s : Key) (c : IdealKeygen.Choice) (κ : Keys) : c.draw (liftKeys s κ) = (c.draw κ).map (liftKeys s) := by
  simp only [IdealKeygen.Choice.draw, bind, pure, PMF.map_bind, PMF.pure_map]; rfl
theorem carrying_ok (x : RQ) : ringElement (carrying x).ok = x := by
  show RQ.ofCoefficients (coefficients x) = x
  have e (v) : coefficients.symm v = coefficientElement v := by rw [coefficients, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
  rw [← coefficientElement_eq, ← e, LinearEquiv.symm_apply_apply]
/-- If the named shares give the opening key, the test on the record of shares is the test under this key. -/
theorem test_eq (blind : Blind E) {T N C D} {c : Count} (fit : c.Fits T N C) {d : Naming D} {κ κ₀ κ' : Keys} (ok : κ'.ok = κ.ok)
    (key : ∀ x ∈ (d.formed N C κ).key T N C, x = ringElement κ.ok) (p : Secrets) :
    c.test (E := E) T N C (d.formed N C κ) κ₀ { p with table := IdealKeygen.seeded s p.table } = c.ideal.test κ' p := by
  cases c
  · rfl
  have all : ∀ j ∈ least T N C, (d.formed N C κ j).isSome := fun j m => by rw [Naming.formed, if_pos (mem_filter.1 m).1]; rfl
  obtain ⟨x, e⟩ : ∃ x, (d.formed N C κ).key T N C = some x := ⟨_, if_pos ⟨fit, all⟩⟩
  obtain ⟨-, rest⟩ := blind s p.table
  obtain ⟨va, re, -⟩ := rest p.id
  funext a k v
  simp only [Count.test, Count.ideal, Turns.Keys.Count.test, e, Option.mem_def, Option.some.injEq, exists_eq_left', Tamper.Release.Opens, phase,
    carrying_ok, key x e, ok, va, re]
end

/-! ## A step in the game -/
theorem answer_step (g : Config (scheme F)) (m r x) : (model F).answer (.step m r x) g = if Allowed F g.log m r x then
    sample (PMF.pure ()) >>= fun _ => (fun y => (some y.1, ⟨g.log.add (.step m r x y.1.1 y.1.2), update g.state m y.2, g.shared⟩)) <$>
      running F r x (g.state m) else pure (none, g) := by
  refine if_congr Iff.rfl (bind_congr fun _ => ?_) rfl
  have link {β : Type} (p : Prog Oracles Oracles.Ans β) (bad) :
      (onOracles p).serve ((scheme F).link bad m) g.shared = (·, g.shared) <$> p := by
    rw [onOracles, serve_via, ← via_self p, ← serve_still, via_self]
    exact congrArg (Prog.serve · _ _) (funext₂ fun _ _ => serve_call ..)
  show ((onOracles _).serve _ _ >>= _) = _
  erw [link, bind_map_left, ← bind_pure_comp _ (running F r x (g.state m))]
  exact bind_congr fun a => congrArg (fun v => pure (some a.1, (⟨_, v, _⟩ : Config (scheme F)))) (by congr; exact Subsingleton.elim ..)
theorem allowed_lift {F' : Prims E L kem.CT} (w : Log (scheme F')) (m r x) : Allowed F (reseeded s (relog F w)) m r x ↔ Allowed F' w m r x := by
  show Allowed F (relog F w) m r x ↔ _
  unfold Allowed
  rw [AfterKeygen.corrupt_relog, AfterKeygen.started_relog, AfterKeygen.allows_relog]; rfl
end Graupel.Reshare.Joins
