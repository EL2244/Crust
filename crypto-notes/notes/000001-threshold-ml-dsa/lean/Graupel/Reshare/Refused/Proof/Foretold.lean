import Graupel.Reshare.Refused.Proof.Steps
import Common.Threshold.Refused.Proof.Recorded
/-! # The game across resharing meets the condition -/
noncomputable section
namespace Graupel.Reshare.Refused
open Classical Finset Function Common Common.Threshold
open Common.Hop (leaves_bind leaves_true leaves_map)
open Common.Threshold.Witness (leaves_mono)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT}

/-- Each machine agrees with what the log shows of it. -/
def Open (first : Digest) (g : Config (scheme F)) : Prop := ∀ i, Agrees F g.log.pub i (g.state i).1 (shown first g.log i)
/-- What a step of the core leaves is what the step of the game leaves. -/
theorem step_leaves (g : Config (scheme F)) (i run x u) {P : (Output ⊕ Reply kem.CT) × Core E L → Prop}
    (e : Ends F P ((g.state i).1.step (EK := kem.EK) run x)) : Leaves (fun r => P (r.1.1.1, r.1.2.1)) (g.step i run x u) :=
  leaves_served (P := fun y : ((scheme F).Out × List (Note _)) × (scheme F).State => P (y.1.1, y.2.1))
    (leaves_via (Witness.leaves_map (fun y : ((Output ⊕ Reply kem.CT) × Core E L) × Ring kem =>
      ((y.1.1, notes (g.state i).1.table.pk y.1.1), y.1.2, y.2, (g.state i).2.2)) _ (e _ _ _)) _) _ _
theorem Open.answer {first} {g : Config (scheme F)} (o : Open first g) (x) :
    Leaves (fun r => Open first r.2) ((model F).answer x g) := by
  cases x with
  | oracle z => exact fun _ => o
  | step j run x =>
    unfold Model.answer
    dsimp only
    split_ifs
    · refine leaves_bind (leaves_true _) fun u _ => leaves_bind (step_leaves g j run x u ((o j).step run x)) fun r a i => ?_
      by_cases e : j = i
      · subst e
        simpa [Log.add, shown] using a
      · simpa [Log.add, shown, e, update, Ne.symm e] using o i
    · exact o
  | corrupt j =>
    unfold Model.answer
    dsimp only
    split_ifs
    · exact o
    · exact o
  | ideal c x => exact x.elim
theorem shown_start (first pub) (C : List (Seat L)) (i) : shown (F := F) first ⟨pub, C.map .corrupt⟩ i =
    ⟨if i.1 = 0 then some first else none, fun _ => (0, 0)⟩ := by
  induction C with
  | nil => rfl
  | cons j C ih => exact ih

/-! ## The caps -/
theorem heeded_sub (w : Log (scheme F)) (no e) : ((w.heeded no).add e).events.Sublist (w.add e).events :=
  List.filter_sublist.cons_cons _
theorem attempts_sub {w w' : Log (scheme F)} (s : w.events.Sublist w'.events) : attempts w ⊆ attempts w' :=
  fun _ ⟨j, r, q, I, ⟨o, n, m⟩, b⟩ => ⟨j, r, q, I, ⟨o, n, s.subset m⟩, b⟩
theorem allows_heeded (w : Log (scheme F)) (no i run x) (a : (model F).allows w i run x) : (model F).allows (w.heeded no) i run x :=
  ⟨(((heeded_sub w no _).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans a.1,
    (Set.ncard_le_ncard (attempts_sub (heeded_sub w no _))).trans a.2.1,
    (((heeded_sub w no _).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans a.2.2⟩

/-! ## The forecast -/
section
variable {first : Digest} {w : Log (scheme F)} {i : Seat L} {c : Core E L} (a : Agrees F w.pub i c (shown first w i))
include a
theorem unwilling {h new aux} (run) (n : ¬ Willing first w i h new aux) :
    c.step (CT := kem.CT) run (.inl (.reshare h new aux)) = pure (.inr .refused, c) := by
  rcases aux with a | ⟨S, d⟩
  · rfl
  unfold Core.step action
  dsimp only
  split_ifs with u
  · dsimp only
    split_ifs with v
    · have : c.role (request h new S d) = none := Option.not_isSome_iff_eq_none.1 fun s =>
        n ⟨a.table ▸ u, v, (role_iff a _).1 s⟩
      exact congrArg (Option.elim · _ _) this
    · rfl
  · rfl
theorem willing {h new aux} (run) (y : Willing first w i h new aux) :
    Ends F (·.1 ≠ .inr .refused) (c.step (CT := kem.CT) run (.inl (.reshare h new aux))) := by
  rcases aux with a | ⟨S, d⟩
  · exact y.elim
  obtain ⟨me, e⟩ := Option.isSome_iff_exists.1 ((role_iff a (request h new S d)).2 y.2.2)
  have ad := y.2.1
  unfold request at e ad
  unfold Core.step action
  dsimp only
  rw [if_pos (a.table ▸ y.1)]
  dsimp only
  rw [if_pos ad, e]
  refine .fmap ?_
  unfold greet
  exact .next fun _ => .next fun _ => .next fun _ => .next fun _ => .pure nofun
end
theorem step_refused (bad i z) (m : Core E L × Ring kem × (Seat L → kem.EK)) (run x)
    (e : m.1.step (CT := kem.CT) run x = pure (.inr .refused, m.1)) :
    ((scheme F).step i run x () m).serve ((scheme F).link bad i) z = pure (((Sum.inr Reply.refused, []), m), z) := by
  show Prog.serve _ (onOracles (_ <$> Prog.serve _ (m.1.step run x) _)) _ = _
  rw [e]
  rfl
theorem Open.foretold {first} {g : Config (scheme F)} (o : Open first g) {told}
    (e : ∀ i run h new aux, told g.log i run h new aux ↔ ¬ Willing first g.log i h new aux) :
    (model F).ForetoldAt ⟨.inr .refused, told⟩ g where
  refuses i run _ _ _ _ _ t := step_refused _ i _ _ run _ (unwilling (o i) run ((e ..).1 t))
  accepts i run _ _ _ u _ t :=
    leaves_mono _ (step_leaves g i run _ u (willing (o i) run (not_not.1 fun n => t ((e ..).2 n)))) fun _ a b => a (congrArg Prod.fst b)
  allows := allows_heeded _ _
  corruptible _ := id
theorem pub_stays (g : Config (scheme F)) (x) : Leaves (fun r => r.2.log.pub = g.log.pub) ((model F).answer x g) := by
  cases x with
  | oracle z => exact fun _ => rfl
  | step j run x =>
    unfold Model.answer
    dsimp only
    split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl, rfl]
  | corrupt j =>
    unfold Model.answer
    dsimp only
    split_ifs <;> rfl
  | ideal c x => exact x.elim
/-- The invariant, where the first name is a function of the table. -/
def Named (first : Table → Digest) (g : Config (scheme F)) : Prop := Open (first g.log.pub.1) g
theorem Named.answer {first} (x) (g : Config (scheme F)) (o : Named first g) :
    Leaves (fun r => Named first r.2) ((model F).answer x g) :=
  leaves_mono _ ((Open.answer o x).and (pub_stays g x)) fun _ a => by unfold Named; rw [a.2]; exact a.1
theorem Named.foretold {first} (g : Config (scheme F)) (o : Named first g) : (model F).ForetoldAt (refusalFrom F first) g :=
  Open.foretold o fun _ _ _ _ _ => Iff.rfl
variable (F) in
/-- The name of a dealt key. -/
abbrev dealtName (t : Table) : Digest := F.hash (.inl (.sharing t.toPublished (L.t 0) (L.n 0)))
theorem named_cores (ek table x) (ring : Seat L → Ring kem) (C : List (Seat L)) : Named (F := F) (dealtName F)
    ⟨⟨(table, ek), C.map .corrupt⟩, fun s => (cores F ek table x s, ring s, ek), ()⟩ := fun i => by
  rw [shown_start]
  refine ⟨rfl, rfl, rfl, ?_, fun _ => trivial⟩
  dsimp only [cores]
  split_ifs <;> rfl
theorem leaves_two {Q α β γ : Type} {R : Q → Type} {P : γ → Prop} (p : Prog Q R α) (q : Prog Q R β) (f : α → β → γ)
    (h : ∀ a b, P (f a b)) : Leaves P (p >>= fun a => q >>= fun b => pure (f a b)) :=
  leaves_bind (leaves_true p) fun a _ => leaves_bind (leaves_true q) fun b _ => h a b
attribute [local irreducible] rings dealt Prog.via in
theorem named_setup (C : Finset (Seat L)) :
    Leaves (fun d => Named (dealtName F) ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩) (scheme F).setup :=
  leaves_two _ _ _ fun k d => named_cores k.1 d.1 d.2 k.2 _
attribute [local irreducible] Leaves Model.answer Model.Attains scheme Named in
theorem named_attained {C : Finset (Seat L)} {g : Config (scheme F)} (a : (model F).Attains C g) : Named (dealtName F) g :=
  Common.Threshold.Refused.Proof.of_attains (I := Named (dealtName F)) (named_setup C) Named.answer a
theorem foretold : Foretold := fun _ _ _ _ _ g a => Named.foretold g (named_attained a)
end Graupel.Reshare.Refused
