import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsWorld
/-! # A step of a party at fixed oracles -/
open Common.Hop MoulinMajority.Adaptive.Lineage
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
open Common hiding put put_self put_ne
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V α β O H Q : Type} {R : Q → Type}
/-- The answer holds a message. -/
def sent (y : Out G) : Bool := y.1 matches .sent _
def took (a : Run G O O Q R β) (r : Broadcast G) (handed : Bool → Party G → Vals) (ok : Party G → Vals → Bool) :
    Option (Response G ⊕ PartySteps G O Q R β) := match a.wait, a.log.head? with
  | some k, some (s, b) => let l := if s.spread then handed false else r.list
    some (if s.lists ∧ l a.party ≠ b.entry a.party then .inl .quiet else
      ((s.echo.erase a.party).filter fun j => ok j (l j) = false).min.elim (.inr (k r l)) (.inl <| .complaint ·))
  | _, _ => none
def next (a : Run G H O Q R β) (own : O) : PartySteps G O Q R β → Run G H O Q R β
  | .send m k => { a with wait := some k, log := (m, m.body own) :: a.log } | .done y => { a with result := some y } | _ => a
def word (own : O) : PartySteps G O Q R β → Response G | .send m _ => .sent (m.body own) | _ => .quiet
def logged (i : Party G) (d : Transcript G) (own : O) (old : List (Tag G)) : PartySteps G O Q R β → List (Tag G)
  | .send m _ => if i ∈ m.echo then (i, d, (m.body own).entry) :: old else old | _ => old
theorem eval_asked (o : Oracles) (x : Ask) (k : x.Ans → PostCommit G β) : Hop.eval o (asked (.ask x k)) = Hop.eval o (asked (k (Hop.eval o (answered x)))) :=
  eval_bind ..
theorem settle_eq (o : Oracles) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} (h : Names (fun _ => False) p) {u : State G} {a : OnlineRun G}
    (ha : u.runs[c]? = some a) : let q := Hop.eval o (asked p); ∃ kept waves reports, kept.join = (next a a.own.2 q).result.join ∧
      fixed o (State.settle realHooks c p u) = .pure (word a.own.2 q, ⟨u.runs.set c { next a a.own.2 q with result := kept },
        logged a.party a.transcript a.own.2 u.tags q, u.stored, reports, waves, u.attemptsSpent⟩) := by
  have same : u.runs.set c a = u.runs := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha; exact List.set_getElem_self ..
  induction p generalizing u with
  | ask x k ih =>
    have : ∃ w r, fixed o (u.serve a x) = .pure (Hop.eval o (answered x), { u with sessions := w, reports := r }) := by
      cases x with
      | store key sh => exact (h.1 key sh rfl).elim
      | matrix | weights | report => exact ⟨_, _, rfl⟩
      | spend key A msg =>
        have := fixed_eval o (still_answered (.spend key A msg)).1
        exact ⟨_, _, by rw [State.serve, fixed_map, ← answered, this, PMF.pure_map]⟩
      | offsets r A mu wt =>
        refine ⟨_, _, Eq.trans ?_ ((congrArg (PMF.map (·, u)) (fixed_eval o (still_answered (.offsets r A mu wt)).1)).trans (PMF.pure_map ..))⟩
        rw [State.serve, answered, fixed_map, fixed_map, PMF.map_comp]; rfl
    obtain ⟨w, r, e⟩ := this
    obtain ⟨kp, w', r', ek, e'⟩ := ih (Hop.eval o (answered x)) (h.2 _) (u := { u with sessions := w, reports := r }) ha same
    refine ⟨kp, w', r', by rwa [eval_asked], ?_⟩
    rw [eval_asked, ← e', State.settle, ha]
    exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) e).trans (PMF.pure_bind ..))
  | send m k =>
    refine ⟨a.result, u.sessions, u.reports, rfl, ?_⟩
    rw [State.settle, ha]
    show PMF.pure _ = PMF.pure _
    simp only [ha, Option.getD_some, Run.send]; rfl
  | done b =>
    refine ⟨b.map some, u.sessions, u.reports, by cases b <;> rfl, congrArg (fun l => PMF.pure (Response.quiet, ({ u with runs := l } : State G))) ?_⟩
    rw [List.modify_eq_set_getElem?, ha]; cases b <;> rfl
  | fail => exact ⟨a.result, u.sessions, u.reports, rfl, congrArg (fun l => PMF.pure (Response.quiet, ({ u with runs := l } : State G))) same.symm⟩
end MoulinMajority.Adaptive.Sessions
