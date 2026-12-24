import ExactSeeds.Statement.RoundsViewsRuns
import ExactSeeds.Proof.BatchLate
import ExactSeeds.Proof.KeysCalls
/-! # The honest coordinator under the simulator -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function Common ExactSeeds.Protocol ExactSeeds.Batch
open Completes (toAll forAttempts)
open LowerBounds.Exact (plainWorld)
open ManyKeys (calls_then calls_each calls_fold calls_challenges)

variable {Γ : Profile} {α β : Type}

/-! ## Programs that name, start and spoil no batch -/

section Quiet
variable {ρ : Rule} {C : Finset (Fin Γ.N)}
/-- The asks that the steps of a batch do not simply pass on. -/
def special : Empty ⊕ Ask Γ.N ρ → Bool | .inr (.go ..) | .inr (.spoil _) | .inr (.name _) => true | _ => false
theorem quiet_toAll (P : Finset (Fin Γ.N)) {x : Fin Γ.N → Ask Γ.N ρ} (h : ∀ j, special (.inr (x j)) = false) :
    (toAll Γ ρ C P x).Calls special 0 := calls_fold (k := 0) (fun _ j => .call_zero (h j) _) _ _
theorem quiet_forAttempts [Zero α] (r : RunReq Γ.N) {x : ℕ → Ask Γ.N ρ} (h : ∀ j, special (.inr (x j)) = false)
    (get : Answer ρ → α) : (forAttempts Γ ρ r x get).Calls special 0 := (calls_each fun j => .call_zero (h j) _).map
theorem quiet_rounds (H pk) (r : RunReq Γ.N) (n left v last) : (Completes.rounds H Γ ρ C pk r n left v last).Calls special 0 := by
  induction left generalizing v last with
  | zero => trivial
  | succ left ih =>
    have next (x : Reply) : (toAll Γ ρ C r.O (.reply · n x) >>= Completes.rounds H Γ ρ C pk r n left (v ++ [x])).Calls special 0 :=
      calls_then (quiet_toAll _ fun _ => rfl) fun _ => ih ..
    rw [Completes.rounds]
    refine calls_then (calls_challenges (hash := fun x => pure (H x)) (fun _ => trivial) r v) fun c => ?_
    dsimp only
    split
    all_goals first | exact next _ | exact calls_then (quiet_forAttempts r (fun _ => rfl) _) fun _ => next _ | trivial
theorem quiet_run (H pk) (r : RunReq Γ.N) (n) : (Completes.run H Γ ρ C pk r n).Calls special 0 :=
  calls_then (quiet_toAll _ fun _ => rfl) fun _ => .ite (calls_then (quiet_toAll _ fun _ => rfl) fun _ => quiet_rounds ..)
    (quiet_rounds ..)
end Quiet

variable {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} (H : Bytes → Out) (A : Mat)
/-- The steps over the simulator. -/
abbrev simSteps := steps A (simulator (plainWorld H fun _ => A) Γ Δ)
theorem sim_outer {P : Completes.Driver Γ Δ.rule α} (h : P.Calls special 0) (u) :
    (outer P).serve (simSteps H A) u = (·, u) <$> P := by
  induction P using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | hc x k ih =>
    rcases x with y | x
    · exact y.elim
    have e : simSteps H A (.inr (.outer x)) u = (fun a => (.inl a, u)) <$> Completes.ask Γ Δ.rule x := by
      have := h.1
      cases x <;> first | rfl | exact absurd this (Nat.not_succ_le_zero 0)
    have k' (r) := ih r ((h.2 r).mono (Nat.sub_le ..))
    simp only [outer, via_bind, via_call, serve_seq, move, serve_call, bind_map_left, map_bind] at k' ⊢
    erw [e, bind_map_left]
    exact congrArg _ (funext k')
theorem sim_outer_seq {P : Completes.Driver Γ Δ.rule α} (h : P.Calls special 0) (f : α → Driver Δ β) (u) :
    (outer P >>= f).serve (simSteps H A) u = P >>= fun a => (f a).serve (simSteps H A) u := by
  rw [serve_seq, sim_outer H A h, bind_map_left]

/-! ## A batch with true entries -/

/-- The note after a family is entered, if `o` is all that opens. -/
def entered (e : Entering Δ) (o : Opened) (z : Note Δ) (F : Family) : Note Δ :=
  let z' : Note Δ := { z with named := update z.named F (some (e.named F z.seen)) }
  { z' with seen := o.upTo z'.Has }
theorem sim_enter {e : Entering Δ} {o : Opened} {z : Note Δ} {b : ℕ} {F : Family} {reqs gone note os} (hb : z.b = b)
    (hg : gone b = false) (ho : os b = some o) (new : ¬ z.Has F) (order : F = .round → z.Has .nonce) (ties : e.True z.r)
    (hp : z.pieces = e.pieces) : simSteps H A (.inr (.enter b F (e.named F z.seen) z.seen)) (⟨reqs, gone, update note b (some z)⟩, os) =
      pure (.inr (entered e o z F).seen, ⟨reqs, gone, update note b (some (entered e o z F))⟩, os) := by
  subst hb
  have : ¬ (z.Has F ∨ F = .round ∧ ¬ z.Has .nonce) := fun c => c.elim new fun c => c.2 (order c.1)
  simp only [simSteps, steps, hg, update_self, Option.elim_some, Bool.false_eq_true, if_false, if_neg this, hp, ties F z.seen, and_self,
    if_true, simulator, ho, Option.getD_some, update_idem]
  simp only [entered, hp]
/-- The notes of a batch that has begun, and of one that has taken all families. -/
def begun (b : ℕ) (q : BatchReq Γ.N) (e : Entering Δ) (o : Opened) : Note Δ :=
  let z : Note Δ := ⟨A, b, q, e.pieces, fun _ => none, .blank⟩
  { z with seen := o.upTo z.Has }
def ended (b : ℕ) (q : BatchReq Γ.N) (e : Entering Δ) (o : Opened) : Note Δ :=
  entered e o (entered e o (entered e o (entered e o (begun A b q e o) .nonce) .round) .digit) .mask
theorem ended_has (b q) (e : Entering Δ) (o F) : (ended A b q e o).Has F := by
  cases F <;> simp [ended, entered, begun, Note.Has]
theorem ended_seen (b q) (e : Entering Δ) (o : Opened) : (ended A b q e o).seen = o := upTo_all o (ended_has A b q e o)
theorem ended_gives (b q) (e : Entering Δ) (o : Opened) : (ended A b q e o).Gives = o.Gives G b q :=
  funext fun P => funext fun i => propext (by rw [Note.Gives, ended_seen, and_iff_right (ended_has A b q e o)]; rfl)
/-- The record of batches lets batch `b` be named and begin on the request `q`. -/
structure Open (d : Desk Δ) (b : ℕ) (q : BatchReq Γ.N) : Prop where
  (index : d.reqs.length = b) (note : d.note b = none) (gone : d.gone b = false)
  (carried : ∀ k, ∀ x ∈ partsOf q k, x.1 ≠ b → d.gone x.1)
/-- The state of the simulator after the batch, from the answer to its last step. -/
def later (d : Desk Δ) (os : ℕ → Option Opened) (b : ℕ) (q : BatchReq Γ.N) (e : Entering Δ) (o : Opened) (y : Answer Δ.rule) :
    Desk Δ × (ℕ → Option Opened) :=
  (⟨d.reqs ++ [q], if y = .done then update d.gone b true else d.gone, update d.note b (some (ended A b q e o))⟩, update os b (some o))
theorem sim_name (d : Desk Δ) (os q) : simSteps H A (.inr (.outer (.name q))) (d, os) =
    Completes.ask Γ Δ.rule (.name q) >>= fun a => pure (.inl a, { d with reqs := d.reqs ++ [q] }, os) := (rfl)
theorem sim_begin {d : Desk Δ} {b : ℕ} {q : BatchReq Γ.N} (e : Entering Δ) (h : Open d b q) (os) :
    simSteps H A (.inr (.begin b e.pieces)) ({ d with reqs := d.reqs ++ [q] }, os) = sample (openings G q) >>= fun o =>
      pure (.inr (begun A b q e o).seen, ⟨d.reqs ++ [q], d.gone, update d.note b (some (begun A b q e o))⟩, update os b (some o)) := by
  simp only [simSteps, steps, ← h.index, List.getElem?_concat_length, Option.elim_some]
  rw [h.index, if_pos ⟨h.note, h.carried⟩]
  simp only [simulator, bind_map_left, update_self, Option.getD_some]
  rfl
theorem sim_prepare {d : Desk Δ} {b : ℕ} {q : BatchReq Γ.N} {e : Entering Δ} (h : Open d b q) (ties : e.True q) (os) :
    (prepare C b q e).serve (simSteps H A) (d, os) =
      Completes.ask Γ Δ.rule (.name q) >>= fun _ => toAll Γ Δ.rule C q.prep (.join · b) >>= fun _ => sample (openings G q) >>= fun o =>
        Completes.ask Γ Δ.rule (.go b (ended A b q e o, o) (Δ.known e.pieces).named) >>= fun y =>
          pure ((.inl y, o), later A d os b q e o y) := by
  have finish (o) : simSteps H A (.inr (.finish b (ended A b q e o).seen))
      (⟨d.reqs ++ [q], d.gone, update d.note b (some (ended A b q e o))⟩, update os b (some o)) =
      Completes.ask Γ Δ.rule (.go b (ended A b q e o, o) (Δ.known e.pieces).named) >>= fun y => pure (.inl y, later A d os b q e o y) := by
    rw [simSteps, steps_inr]
    simp only [moving, living, h.gone, update_self, Option.elim_some, Bool.false_eq_true, if_false, ne_eq, not_true,
      if_pos (ended_has A b q e o), going, simulator, bind_map_left]
    rw [show (ended A b q e o).b = b from rfl, update_self]
    exact congrArg _ (funext fun y => by unfold later; split_ifs <;> simp [*])
  simp only [prepare, move, serve_seq, serve_call, sim_name H A d os q, bind_assoc, pure_bind, sim_begin H A e h, List.foldlM_cons, List.foldlM_nil,
    sim_outer H A (quiet_toAll (x := (.join · b)) q.prep fun _ => rfl), serve_pure, bind_map_left, Sum.elim_inr, id]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun o => ?_)))
  have has {z : Note Δ} {F F'} : (entered e o z F).Has F' ↔ F' = F ∨ z.Has F' := by
    by_cases c : F' = F <;> simp [entered, Note.Has, c]
  have none (F) : ¬ (begun A b q e o).Has F := fun c => c rfl
  have step (z F hb new order ties hp) := @sim_enter Γ G Δ H A e o z b F (d.reqs ++ [q]) d.gone d.note (update os b (some o))
    hb h.gone (update_self ..) new order ties hp
  refine (congrArg (· >>= _) (step (begun A b q e o) .nonce rfl (none _) nofun ties rfl)).trans ?_
  refine (congrArg (· >>= _) (step _ .round rfl (by simp [has, none]) (by simp [has]) ties rfl)).trans ?_
  refine (congrArg (· >>= _) (step _ .digit rfl (by simp [has, none]) nofun ties rfl)).trans ?_
  refine (congrArg (· >>= _) (step _ .mask rfl (by simp [has, none]) nofun ties rfl)).trans ?_
  refine (congrArg (· >>= _) (finish o)).trans ((bind_assoc ..).trans ?_)
  refine congrArg _ (funext fun y => ?_)
  exact congrArg (fun x => Prog.ret ((Sum.inl y, x), later A d os b q e o y)) (ended_seen A b q e o)
end ExactSeeds.Proof.Batch
