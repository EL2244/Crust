import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreInner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {o : Oracles} {t : Task G} {i : Party G} {a : Phase G} {ts : List ℕ} {msg : Bytes} {X : List (Party G → Vals)}

/-- The load a of party i has ended with a pool, among the signers of t. -/
def Loaded (t : Task G) (i : Party G) (a : Phase G) : Prop := a.party = i ∧ a.transcript.task = t.afterCommit ∧ t.Ok ∧ Batched t ∧ i ∈ t.signers ∧
  ∃ pool, a.result = some (some pool)
def Said (y : Out G × Phase G) : Prop := ∃ b, y.1.1 = .sent b
theorem spend_none (a : Phase G) : spend (fun _ => False) a = a := by
  obtain ⟨p, d, w, l, k, _ | _ | r⟩ := a <;> simp [spend]

/-! ## The steps after the commit point at fixed answers -/
section
variable {κ : Party G → PairStreams × PairStreams} {τ : Party G → Vals → Mac} {ok : Party G → Vals → Mac → Bool}
def tagsFor (τ : Party G → Vals → Mac) (b : Phase G) : PostCommit G (Option ReadyBatch) → Party G → Mac
  | .send s _ => if b.party ∈ s.echo then fun j => τ j ((s.body b.own).entry j) else 0
  | _ => 0
theorem eval_goOn (b : Phase G) (p) : Hop.eval (answers o κ τ ok) (proceed t b p) =
    ((word b.own (Hop.eval o (Sessions.asked p)), tagsFor τ b (Hop.eval o (Sessions.asked p))), Sessions.next b b.own (Hop.eval o (Sessions.asked p))) := by
  rw [proceed, eval_bind, eval_via]
  show Hop.eval _ (Sessions.send t true b (Hop.eval o (Sessions.asked p))) = _
  generalize Hop.eval o (Sessions.asked p) = q
  cases q with
  | send s k =>
    unfold Sessions.send tagsFor; dsimp only
    split_ifs
    · rw [eval_bind, eval_each]; rfl
    · rfl
  | _ => rfl
theorem eval_hears (b : Phase G) (r h tags) : Hop.eval (answers o κ τ ok) (hear t true b r h tags) = Sessions.took b r h fun j e => ok j e (tags j) := by
  unfold hear Sessions.took
  rcases b.wait with _ | k
  · rfl
  rcases b.log.head? with _ | ⟨s, y⟩
  · rfl
  dsimp only
  rw [eval_bind, eval_each]; rfl
theorem eval_late (m : Memory G) (k) (b : Phase G) (r h tags) : Hop.eval (answers o κ τ ok) (replyAfter t m k b r h tags) =
    (Sessions.took b r h fun j e => ok j e (tags j)).elim ((.quiet, 0), m) fun y =>
      let b' : Phase G := { b with transcript := ⟨b.transcript.task, r :: b.transcript.past⟩, wait := none }
      let z := y.elim (fun y => ((y, 0), b')) fun p => Hop.eval (answers o κ τ ok) (proceed t b' p)
      (z.1, { m with phases := update m.phases k (some z.2) }) := by
  rw [replyAfter, eval_bind, eval_hears]
  rcases Sessions.took b r h _ with _ | y | p
  · rfl
  · rfl
  · exact eval_bind ..
end

/-! ## The shape of an online phase -/
def Shape (S : Finset (Party G)) (n : ℕ) (s : Outgoing G OutputShares) : Prop :=
  n ≤ 5 ∧ s.echo = (if n = 5 then ∅ else S) ∧ (s.spread ↔ n = 1) ∧ (n ≠ 0 → n ≠ 5 → s.lists)
/-- Each reply after the first must fit, and the sixth ends the phase. The steps end at a depth that meets E. -/
def Fitting (S : Finset (Party G)) (f : ℕ) (E : ℕ → Prop) : ℕ → PostCommit G α → Prop
  | n, .send s k => Shape S n s ∧ ∀ r l, (n ≠ 0 → n = 5 ∨ fit G.point S f l = none → k r l = .fail) ∧ Fitting S f E (n + 1) (k r l)
  | n, .ask _ k => ∀ y, Fitting S f E n (k y)
  | _, .fail => True
  | n, .done _ => E n
variable {S : Finset (Party G)} {f n : ℕ} {E E' : ℕ → Prop}
theorem Fitting.asked {p : PostCommit G β} (h : Fitting S f E n p) : Fitting S f E n (Hop.eval o (Sessions.asked p)) ∧
    ∀ x k, Hop.eval o (Sessions.asked p) ≠ .ask x k := by
  induction p with
  | ask x k ih => rw [eval_asked]; exact ih _ (h _)
  | _ => exact ⟨h, nofun⟩
theorem Fitting.bind {p : PostCommit G α} {g : α → PostCommit G β} (h : Fitting S f E n p) (h' : ∀ m a, E m → Fitting S f E' m (g a)) :
    Fitting S f E' n (p >>= g) := by
  show Fitting S f E' n (p.bind g)
  induction p generalizing n with
  | done a => exact h' _ _ h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ⟨fun u v => by show (k r l).bind g = _; rw [(h.2 r l).1 u v]; rfl, ih r l (h.2 r l).2⟩⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem fitting_fitted (n5 : n ≠ 5) (l) {g : (ℕ → Vals) → PostCommit G β} (h : ∀ c, Fitting S f E (n + 1) (g c)) :
    (n ≠ 0 → n = 5 ∨ fit G.point S f l = none → fitted S f l >>= g = .fail) ∧ Fitting S f E (n + 1) (fitted S f l >>= g) := by
  unfold fitted
  refine ⟨fun _ u => by rw [u.resolve_left n5]; rfl, ?_⟩
  cases fit G.point S f l
  exacts [trivial, h _]
theorem fitting_require (p : Prop) : Fitting S f (· = n) n (require p : PostCommit G Unit) := by
  unfold require; split
  exacts [rfl, trivial]
theorem fitting_checked {t : Task G} (hi : i ∈ t.parties) (h : 2 ≤ n ∧ n ≤ 4) (x step) : Fitting t.parties t.f (· = n + 1) n (openChecked t i x step) :=
  ⟨⟨by omega, (if_neg (by omega)).symm, ⟨nofun, by omega⟩, fun _ _ => decide_eq_true hi⟩, fun _ l => fitting_fitted (by omega) l fun _ => rfl⟩
theorem fitting_batched {t : Task G} (hi : i ∈ t.parties) (c x more step) : Fitting t.parties t.f (· = 3) 1 (openBatched t i c x more step) :=
  ⟨⟨by decide, rfl, by simp, fun _ _ => rfl⟩, fun _ l => fitting_fitted (by decide) l fun _ =>
    ⟨⟨by decide, rfl, ⟨nofun, nofun⟩, fun _ _ => decide_eq_true hi⟩, fun _ l => fitting_fitted (by decide) l fun _ => rfl⟩⟩
theorem fitting_signing (t : Task G) (hi : i ∈ t.parties) (pool) :
    Fitting t.parties t.f (fun _ => False) 0 ((fun _ => none) <$> signing t i pool ts msg : PostCommit G (Option ReadyBatch)) := by
  refine Fitting.bind (E := fun _ => False) (fun mu => ⟨⟨by decide, rfl, ⟨nofun, nofun⟩, nofun⟩, fun _ _ => ⟨nofun, ?_⟩⟩) nofun
  refine (fitting_batched hi ..).bind fun _ _ e pick => e ▸ ?_
  refine (fitting_require _).bind fun _ _ e => e ▸ ?_
  refine (fitting_checked hi (by decide) ..).bind fun _ _ e => e ▸ ?_
  refine (fitting_checked hi (by decide) ..).bind fun _ _ e => e ▸ ?_
  refine (fitting_require _).bind fun _ _ e => e ▸ ?_
  exact ⟨⟨by decide, rfl, ⟨nofun, nofun⟩, nofun⟩, fun _ _ => ⟨fun _ _ => rfl, trivial⟩⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
