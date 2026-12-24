import Refine.GraupelReshare.Statement.Game
import Refine.GraupelReshare.Statement
import Refine.Graupel.Proof.GameStep
/-! # The machines and the model's machines side by side -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)

theorem with_signing : W.with W.signing = W := funext fun | .inl _ => rfl | .inr _ => rfl
theorem signer_X (ek : Seat D.L → Capsule) (r : D.L.Place) : (D.signer W ek r).X W.signing = (D.X W).toExt :=
  congrArg (fun W' => (D.X W').toExt) (with_signing W)
/-- The setting of resharing on the public values. -/
def setting (pub : D.τ.Pub) (hv : ∀ s, ∃ seed, pub.2 s = D.M.ek seed) (ha : D.Apart pub.2) : Setting where
  X := D.X W
  M := D.M
  F := D.F
  W := W
  ek := pub.2
  kems := D.kems W
  hashes := D.runHashes W
  weighs := D.weighs W
  prfs := D.runPrfs W
  sizes := D.sizes
  valid s _ := (hv s).elim fun seed e => e ▸ D.valid seed
  apart := ha
  table := pub.1
  loaded := D.load pub.1
  ring := D.ring _
  zero := D.zero _
  key_id := D.key_id W _
/-- The state of signing, with the keys of the key store in its secrets. -/
def withKeys {E : Evaluator} (s : State E) (K : Party → Key) : State E := { s with secrets := { s.secrets with keys := K } }
/-- A run of resharing in the crate, in the model and in the record. -/
def RunRel (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) :
    Kept → Option (Reshare.Request C.L × Number × Round) → Prop :=
  let Old (q : Reshare.Request C.L) (me : Number) := (∃ s, C.role c r = some ⟨q, me, s⟩) ∧ c.seat.1 = q.old ∧ me = oldNo c.seat.2 ∧
    c.held.isSome
  let New (q : Reshare.Request C.L) (me : Number) := (∃ s, C.role c r = some ⟨q, me, s⟩) ∧ c.seat.1 = q.new ∧ me = newNo c.seat.2
  fun
  | .idle, none => True
  | .oldGreeted x, some (q, me, .two) => C.OldGreeted c g r x ∧ Old q me
  | .oldJoined x, some (q, me, .three) => C.OldJoined c g r x ∧ Old q me
  | .newGreeted x, some (q, me, .two) => C.NewGreeted c g r x ∧ New q me
  | .newJoined x, some (q, me, .four) => C.NewJoined c g r x ∧ New q me
  | .added x, some (q, me, .five) => C.NewAdded c g r x ∧ New q me
  | .weighed x, some (q, me, .six) => C.NewWeighed c g r x ∧ New q me
  | .listed x, some (q, me, .seven) => C.NewListed c g r x ∧ New q me
  | _, _ => False
/-- A machine of the crates and the model's machine at seat s, with the record. The runs that have started are those
that the game logs. -/
structure SeatRel (s : Seat D.L) (m : D.Machine) (x : D.model.State) (w : D.Record) (started : ℕ → Prop) : Prop where
  seat : x.1.seat = s
  table : x.1.table = w.pub.1
  names : x.1.names = D.names w.pub.2
  ek : x.2.2 = w.pub.2 ∧ m.ek = w.pub.2
  keys : m.host = x.2.1.dk ∧ m.hk = x.2.1.hk ∧ w.pub.2 s = D.M.ek x.2.1.dk
  valid : ∀ s, ∃ seed, w.pub.2 s = D.M.ek seed
  matrix : w.pub.1.A = W.signing (.expandA w.pub.1.ρ)
  loaded : m.sign.table = w.pub.1
  offered : m.offered = w.offered s
  file : (w.sign s.1).file = (D.signer W w.pub.2 s.1).file w.pub.1
  unheld : x.1.held = none → s.1 ≠ 0 ∧ m.sign.share = none ∧ (∀ r, m.sign.run r = .idle ∧ (w.sign s.1).run s.2 r = .idle) ∧
    ∀ rid, m.sign.batch rid = none ∧ (w.sign s.1).ready s.2 rid = none
  held : ∀ st ∈ x.1.held, st.secrets.id = s.2 ∧ st.secrets.table = w.pub.1 ∧ (s.1 ≠ 0 → s.2.val < D.L.n s.1) ∧
    (D.signer W w.pub.2 s.1).PartyRel W.signing (withKeys st x.2.1.held).secrets m.sign (withKeys st x.2.1.held)
      ((w.sign s.1).run s.2) ((w.sign s.1).ready s.2) started ∧
    ∀ k ∈ m.sign.share, dig k.committee = D.names w.pub.2 s.1 ∧ k.order.val = s.1.val
  fresh : ∀ r, ¬ started r → m.runs r = .idle ∧ x.1.runs r = .idle ∧ w.runs s r = none
  either : ∀ r, w.runs s r ≠ none → (w.sign s.1).run s.2 r = .idle
  runs : ∀ r (ha : D.Apart w.pub.2), RunRel (D.setting W w.pub valid ha) x.1 x.2.1 r (m.runs r) (w.runs s r)
  clash : ¬ D.Apart w.pub.2 → ∀ r, m.runs r = .idle ∧ w.runs s r = none
variable {D W} in
/-- The name that a machine passes is true at its place. -/
theorem SeatRel.stands {s m x w started} (h : D.SeatRel W s m x w started) (ha) (inside : s.2.val < D.L.n s.1) :
    (D.setting W w.pub h.valid ha).Stands x.1 m.standing s.1 := by
  unfold Setting.Stands Taken Machine.standing
  rcases e : x.1.held with _ | st
  · exact iff_of_false (by simp [(h.unheld e).2.1]) Bool.false_ne_true
  obtain ⟨i1, -, -, p, named⟩ := h.held st e
  obtain ⟨k, ek, ⟨-, num, -⟩, -⟩ := p.share.1 (show st.secrets.id.val < D.L.n s.1 from i1 ▸ inside)
  refine iff_of_true ?_ rfl
  simp only [ek, Option.map_some, Option.toList_some, Slice.from_val, List.mem_singleton, exists_eq_left, Std.Array.from_val]
  refine ⟨?_, k.party, by simp, by rw [h.seat, ← i1]; exact num⟩
  rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
  exact (ofFn_fixed 64 _ (by simp)).symm.trans (congrArg List.ofFn (named k ek).1)
/-- The model's step at a fixed table, with its notes, for a seed. -/
def modelStep (x : D.model.State) (r : ℕ) (y : Command D.τ ⊕ Input ⊕ Msg Capsule) (seed : Seed) :
    ((Output ⊕ Reply Capsule) × List (Note D.τ)) × D.model.State :=
  let z := value W seed ((x.1.step r y).serve (answer (kem := D.M.kem) D.F x.2.2 x.1.seat.2) x.2.1)
  ((z.1.1, Reshare.notes x.1.table.pk z.1.1), z.1.2, z.2, x.2.2)

/-- What the relay does with a step: it refuses it as the game does, answers it itself, or passes an input on. -/
inductive Act
  | refuse | silent (w : D.Record) | forward (x : Command D.τ ⊕ Input ⊕ Msg Capsule) (next : Output ⊕ Reply Capsule → D.Record)
variable {D} in
def act (w : D.Record) (s : Seat D.L) (r : ℕ) : Command D.τ ⊕ Sent → D.Act
  | .inl c => let w' := { w with commands := c :: w.commands }
    if ¬ D.Capped (c :: w.commands) then .refuse
    else if ¬ D.Passes w s c then .forward (.inl (.other (.inr (∅, 0)))) fun _ => w'
    else .forward (.inl c) fun
      | .inl y => (D.signed w.pub.1.pk s c).elim w' fun c' => w'.signing s (·.next s.2 r (.inl c') y)
      | .inr (.greeting ..) => w'.put s r ((D.request w.pub.1.pk c).map fun q =>
          (q, if s.1 = q.old then oldNo s.2 else newNo s.2, .two))
      | .inr _ => w'
  | .inr x => let phase := (w.sign s.1).run s.2 r
    if (w.sign s.1).corrupt s.2 then .refuse else match x, w.runs s r with
    | .offer h, _ => .silent { w with offered := update w.offered s h }
    | .timeout, some _ => .silent (w.put s r none)
    | .bytes y, some (q, me, round) => if Usize.max < y.length + 321 then .silent w else
        (some' (D.Due q me y round)).elim (.silent (w.put s r none)) fun m => .forward (.inr (.inr m)) fun
          | .inr .dropped => w.put s r none
          | _ => w.put s r ((round.next me).map fun round => (q, me, round))
    | .timeout, none => .silent (w.signing s fun u => match phase with
        | .idle => u
        | .requested t rid _ | .told t rid _ => Refine.Graupel.Deployment.Record.next
            { u with run := update u.run s.2 (update (u.run s.2) r (.bound t rid)) } s.2 r
            (.inr (Refine.Graupel.Deployment.decode .idle [])) .done
        | _ => u.next s.2 r (.inr (Refine.Graupel.Deployment.decode .idle [])) .dropped)
    | .bytes y, none => if phase = .idle ∨ Usize.max < y.length + 321 then .silent w else
        let x := Refine.Graupel.Deployment.decode phase y
        .forward (.inr (.inl x)) fun y => y.getLeft?.elim w fun y => w.signing s (·.next s.2 r (.inr x) y)
/-- After a forwarded step, both sides gave the same reply and notes, and the relation holds for the next record. -/
def Same (s : Seat D.L) (r : ℕ) (w : D.Record) (started : ℕ → Prop) (next : Output ⊕ Reply Capsule → D.Record)
    (a : D.Outcome) (b : ((Output ⊕ Reply Capsule) × List (Note D.τ)) × D.model.State) : Prop :=
  a.1 = (told ((w.sign s.1).run s.2 r).signers b.1.1, b.1.2) ∧ D.SeatRel W s a.2 b.2 (next b.1.1) (update started r True)
end Deployment
end Refine.GraupelReshare
