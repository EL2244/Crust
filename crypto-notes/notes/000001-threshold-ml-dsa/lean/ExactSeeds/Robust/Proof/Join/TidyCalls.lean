import ExactSeeds.SlotBatch.Proof.Joined.TidyCalls
import ExactSeeds.Robust.Proof.Join.RelDesk
/-! # The calls that the simulator of batches makes for one call of the environment -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common
open RobustTools (Extra)
open SeedEngine SeedEngine.Setting
open SlotBatch.Joined.Proof (Safe about ForAdv safe_grow safe_advance safe_hash safe_fails safe_follows safe_sends)

variable {E : Setting} [E.Chosen] {X : Extra E}
/-- The call of the engine that stands for a call of the batches. -/
def asOld : X.Call → E.Call
  | .inr (.fix k _) => .fix k
  | .inr (.draw i) => .draw i
  | .inr (.start i x p) => .start i x p
  | .inr (.list i n _) => .join i n 0 fun _ => X.entry
  | .inr (.reply i n e) => .reply i n e X.entry
  | .inr (.ready i n _) => .verdict i n 0
  | _ => .hash (.coin (Classical.arbitrary _) false 0)
/-- The call of an honest party fits the call `c` of the environment. -/
def ForUser (c : X.Call) : E.User → Prop
  | .draw _ => ∃ i, c = .inr (.draw i)
  | .start i x p => c = .inr (.start i x p)
  | .result .. => ∃ i n, c = .inr (.result i n)
  | _ => True
/-- The call below the simulator of batches fits the call `c` of the environment. -/
def ForTop (c : X.Call) : E.Both ⊕ X.Hash → Prop
  | .inl (.inl u) => ForUser c u
  | .inl (.inr a) => ForAdv (asOld c) a
  | .inr _ => True

namespace Tidying
section Acts
variable {c : E.Call} (P : E.Profile) (M : E.Program → E.Matching)
theorem safe_spoils (m : E.Matching) (p : E.Program) (t : E.Table) (rid : E.Dg) (T : E.Track) :
    Safe (ForAdv c) (fun _ => True) (spoils m p t rid T) := by
  unfold spoils
  refine Safe.ite (fun _ => ⟨trivial, fun r => ?_⟩) fun _ => trivial
  show Safe _ _ (match r with | none => _ | some (rest, car, priv) => _)
  split
  · trivial
  · split
    · exact fun _ _ => trivial
    · trivial
theorem safe_redraws (y : E.Request) (rid : E.Dg) (T : E.Track) (s : X.Sim) :
    Safe (ForAdv c) (fun _ => True) (Extra.redraws P M y rid T s) := by
  unfold Extra.redraws
  refine Safe.ite (fun _ => trivial) fun _ => (safe_spoils ..).seq fun r => ?_
  split
  · trivial
  · exact fun _ _ => trivial
theorem safe_closes (i : E.H) (u : Extra.Course E) (s : X.Sim) : Safe (ForAdv c) (fun _ => True) (Extra.closes P M i u s) := by
  unfold Extra.closes
  refine Safe.ite (fun _ => trivial) fun _ => ?_
  cases s.track u.req.prog u.view.rid with
  | none => trivial
  | some T => exact Safe.ite (fun _ => trivial) fun _ => Safe.map (safe_redraws ..)
theorem safe_relays (i : E.H) (n : ℕ) (s : X.Sim) (o : E.Sent × E.Sim) : Safe (ForAdv c) (fun _ => True) (Extra.relays i n s o) := by
  unfold Extra.relays
  split
  · dsimp only
    split
    · exact (Safe.map (safe_grow safe_hash _ _ (fun _ _ => Safe.pure trivial) _)).seq fun _ => trivial
    · trivial
  · trivial
  · trivial
theorem safe_takes (s : E.Sim) {i : E.H} {n : ℕ} (L : E.Copy) (e : E.Str) (h : about c = some (i, n)) (h' : ∀ j m y, c ≠ .verdict j m y) :
    Safe (ForAdv c) (fun _ => True) (Extra.takes P M s i n L e) := by
  unfold Extra.takes
  dsimp only
  split
  · refine Safe.ite (fun _ => (safe_advance safe_hash ..).seq fun o => ?_) fun _ => trivial
    split
    · trivial
    · split
      · exact ((safe_follows ..).seq fun _ => safe_spoils ..).seq fun _ => safe_sends _ _ _ _ _ h h'
      · exact safe_sends _ _ _ _ _ h h'
  · trivial
theorem safe_started (s : E.Sim) (i n x rid) : Safe (ForAdv c) (fun _ => True) (simulator P M (.started i n x rid) s) := by
  rw [simulator]
  split
  · trivial
  · exact fun _ _ => trivial
theorem safe_join (s : E.Sim) {i : E.H} {n : ℕ} (y) (h : about c = some (i, n)) (h' : ∀ j m y, c ≠ .verdict j m y) :
    Safe (ForAdv c) (fun _ => True) (simulator P M (.join i n y) s) := by
  rw [simulator]
  split
  · split
    · exact Safe.ite (fun _ => ⟨⟨h, h'⟩, fun _ => safe_sends _ _ _ _ _ h h'⟩) fun _ => Safe.map (safe_fails _ h)
    · trivial
  · trivial
theorem safe_verdict (s : E.Sim) (i : E.H) (n : ℕ) (y y') :
    Safe (ForAdv (.verdict i n y')) (fun _ => True) (simulator P M (.verdict i n y) s) := by
  rw [simulator]
  split
  · split
    · exact ⟨trivial, fun _ => Safe.ite (fun _ => ⟨⟨rfl, fun _ => ⟨y', rfl⟩⟩, fun _ => trivial⟩) fun _ => Safe.map (safe_fails _ rfl)⟩
    · trivial
  · trivial
end Acts
end Tidying

section Front
variable {c : X.Call} (P : E.Profile) (M : E.Program → E.Matching)
/-- The calls from the simulator of batches to the functionality, and to the hashes for tallies and locks. -/
abbrev upTo (X : Extra E) (y : E.Both) := call (R := Two (Both.Ans E) fun _ : X.Hash => E.Dg) (.inl y)
abbrev sideTo (X : Extra E) (z : X.Hash) := call (R := Two (Both.Ans E) fun _ : X.Hash => E.Dg) (.inr z)
namespace Tidying
abbrev simOn (X : Extra E) (P : E.Profile) (M : E.Program → E.Matching) :
    X.Core (E.Both ⊕ X.Hash) (Two (Both.Ans E) fun _ : X.Hash => E.Dg) X.Sim := Extra.simulator P M (upTo X)
theorem safe_adv {α : Type} {p : E.Acts α} (h : Safe (ForAdv (asOld c)) (fun _ => True) p) :
    Safe (ForTop c) (fun _ => True) (p.via fun y => upTo X (.inr y)) := h.via fun _ hx => ⟨hx, fun _ => trivial⟩
theorem safe_hashes {α : Type} (p : Prog E.Hash (Hash.Ans E) α) :
    Safe (ForTop c) (fun _ => True) (p.via fun z => upTo X (.inr (.hash z))) := (Safe.trivial p).via fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem safe_side {Q α : Type} (p : Prog Q (fun _ => E.Dg) α) (f : Q → X.Hash) :
    Safe (ForTop c) (fun _ => True) (p.via fun z => sideTo X (f z)) := (Safe.trivial p).via fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem safe_entry (m i n check u s) : Safe (ForTop c) (fun _ => True) ((simOn X P M).entry m i n check u s) := by
  dsimp only [simOn, Extra.simulator]
  split
  · exact (safe_adv (safe_closes ..)).seq fun _ _ _ => trivial
  · exact fun _ _ => trivial
theorem safe_commits (m i n check u s) :
    Safe (ForTop c) (fun _ => True) (Extra.commits' P (sideTo X) (simOn X P M) m i n check u s) := by
  unfold Extra.commits'
  exact Safe.ite (fun _ => (safe_entry ..).seq fun _ => (safe_side _ _).seq fun _ => trivial) fun _ => trivial
theorem safe_latches (m : X.Mem) (a) : Safe (ForTop c) (fun _ => True) (Extra.latches (sideTo X) True m a) :=
  Safe.map (safe_side _ _)
theorem safe_go {i n l} (s) : Safe (ForTop (X := X) (.inr (.list i n l))) (fun _ => True) ((simOn X P M).go i n s) := by
  dsimp only [simOn, Extra.simulator]
  split
  · exact Safe.map (safe_hashes _)
  · exact Safe.ite (fun _ => trivial) fun _ => ⟨trivial, fun _ =>
      Safe.map (safe_adv ((safe_join _ _ _ _ rfl fun _ _ _ e => by cases e).seq fun _ => safe_relays ..))⟩
  · trivial
theorem safe_reply {i n e} (s) :
    Safe (ForTop (X := X) (.inr (.reply i n e))) (fun _ => True) ((simOn X P M).reply i n e s) := by
  dsimp only [simOn, Extra.simulator]
  split
  · exact Safe.map (safe_hashes _)
  · exact Safe.ite (fun _ => trivial) fun _ => ⟨trivial, fun _ =>
      safe_adv ((safe_takes _ _ _ _ _ rfl fun _ _ _ e => by cases e).seq fun _ => safe_relays ..)⟩
  · trivial
theorem safe_finish {i n y} (s) :
    Safe (ForTop (X := X) (.inr (.ready i n y))) (fun _ => True) ((simOn X P M).finish i n s) := by
  dsimp only [simOn, Extra.simulator]
  split
  · exact Safe.ite (fun _ => Safe.map (safe_adv (safe_verdict ..))) fun _ => trivial
  · trivial
theorem safe_shows (m i n u s) : Safe (ForTop c) (fun _ => True) ((simOn X P M).shows m i n u s) := by
  dsimp only [simOn, Extra.simulator]
  refine Safe.seq ?_ fun _ _ _ => trivial
  cases s.track u.req.prog u.view.rid with
  | none => trivial
  | some T => exact safe_adv (safe_redraws ..)
theorem safe_run {Q α β : Type} {R : Q → Type} {P : Q → Prop} (o : Option β) {a : α} {k : β → Prog Q R α}
    (h : ∀ u, Safe P (fun _ => True) (k u)) : Safe P (fun _ => True) (o.elim (pure a) k) := by
  cases o with
  | none => trivial
  | some u => exact h u
end Tidying

open Tidying in
/-- Each call below the simulator of batches fits the call above it. -/
theorem safe_front (c : X.Call) (s : X.Mem × X.Sim) : Safe (ForTop c) (fun _ => True)
    (Extra.front P (fun z => upTo X (.inr (.hash z))) (sideTo X) (Extra.simulator P M (upTo X)) True c s) := by
  obtain ⟨m, s⟩ := s
  rcases c with (z | z) | c
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  cases c with
  | fix k k' => exact ⟨⟨k, rfl⟩, fun _ => trivial⟩
  | draw i => exact ⟨⟨i, rfl⟩, fun _ => trivial⟩
  | result i n => exact ⟨⟨i, n, rfl⟩, fun _ => trivial⟩
  | start i x priv =>
    rw [Extra.front]
    refine Safe.seq (Safe.seq (Safe.call rfl fun _ => trivial) fun a => ?_) fun r => ?_
    · split
      · exact Safe.map (safe_adv (safe_started ..))
      · trivial
    · split
      · exact Safe.map (safe_commits ..)
      · trivial
  | root i n g => exact safe_run _ fun u => Safe.ite (fun _ => trivial) fun _ => trivial
  | list i n l =>
    refine safe_run _ fun u => Safe.ite (fun _ => (safe_side _ _).seq fun r => ?_) fun _ => trivial
    refine Safe.ite (fun _ => trivial) fun _ => Safe.ite (fun _ => trivial) fun _ => Safe.ite (fun _ => Safe.map (safe_latches ..)) fun _ => ?_
    exact (safe_latches ..).seq fun _ => (safe_go ..).seq fun _ => trivial
  | reply i n e =>
    refine safe_run _ fun u => Safe.ite (fun _ => Safe.ite (fun _ => trivial) fun _ => (safe_reply ..).seq fun r => ?_) fun _ => trivial
    split
    · trivial
    · trivial
    · exact Safe.map (safe_commits ..)
  | ready i n y =>
    exact safe_run _ fun u => Safe.ite (fun _ => (safe_latches ..).seq fun r =>
      Safe.ite (fun _ => Safe.map (safe_finish ..)) fun _ => trivial) fun _ => trivial
  | «open» i n => exact safe_run _ fun u => Safe.ite (fun _ => Safe.map (safe_shows ..)) fun _ => trivial
  | pads i n r => exact safe_run _ fun u => Safe.ite (fun _ => trivial) fun _ => trivial
  | entry i n => exact safe_run _ fun u => Safe.ite (fun _ => trivial) fun _ => trivial
end Front
end ExactSeeds.Robust.Join.Proof
