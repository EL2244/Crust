import Refine.MoulinHelped.Join.RulesEnds
import Refine.MoulinHelped.Join.TakeSplit
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {X : Tables}

theorem heard_eq {Ho O Q : Type} {R : Q → Type} {β : Type} (a : MoulinHelped.Run G Ho O Q R β) (r : Broadcast G) (p : Private G)
    {k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β} {s : Outgoing G O} {b : Message G}
    (hw : a.wait = some k) (hl : a.log.head? = some (s, b)) :
    a.heard r p = some (if s.lists ∧ (if s.spread then p.received false else r.list) a.party ≠ b.entry a.party then .inl .quiet
      else ((s.echo.erase a.party).filter (· ∈ p.spoiled)).min.elim (.inr (k r (if s.spread then p.received false else r.list)))
        (.inl <| .complaint ·)) := by
  unfold Run.heard Run.take
  simp only [hw, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rcases hsp : s.spread <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    split_ifs with h1
    · rfl
    · congr 2
      apply Finset.filter_congr
      intro j _
      refine ⟨?_, Or.inl⟩
      rintro (h | ⟨_, h | h⟩)
      · exact h
      · exact h.elim
      · first
        | exact (h (j, a.transcript, fun _ => r.list j) (List.mem_flatMap.2 ⟨j, by simp, by simp⟩) ⟨rfl, rfl, rfl⟩).elim
        | exact (h (j, a.transcript, fun _ => p.received false j) (List.mem_flatMap.2 ⟨j, by simp, by simp⟩) ⟨rfl, rfl, rfl⟩).elim
theorem takeEnd_ends (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (H : Here G) (L : Line) :
    EndsR X (takeEnd x r bad H) H L
      (if H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party then .error (.failed .inconsistent) else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some _ => if H.l.task.attempts = 0 then .error .falseTag else .error .blame
        | none => .ok ((r, if H.spread then H.l.received x false else r.list), H))
      (if H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party then L else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some j => if H.l.task.attempts = 0 then L else L.leave (some (le 1 (H.l.task.number j)))
        | none => L) := by
  unfold takeEnd
  by_cases h1 : H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party
  · rw [if_pos h1, if_pos h1]
    refine endsR_bind_err (endsR_lift_err ?_)
    have := endsP_need (X := X) (¬ (H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party)) (.failed .inconsistent) L
    rwa [if_neg (not_not.2 h1)] at this
  · rw [if_neg h1, if_neg h1]
    refine endsR_bind_ok (endsR_lift (by
      have := endsP_need (X := X) (¬ (H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party)) (.failed .inconsistent) L
      rwa [if_pos h1] at this)) ?_
    rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
    · exact endsR_pure _ _ _
    · simp only
      by_cases ht : H.l.task.attempts = 0
      · simp only [ht, ↓reduceIte]; exact endsR_lift_err (endsP_halt _ _)
      · simp only [ht, ↓reduceIte]
        exact endsR_bind_ok (endsR_lift (endsP_query (ends_leave _ _))) (endsR_lift_err (endsP_halt _ _))
theorem heard_join (a : PrepRun G) {kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {s : Outgoing G (PartyState G)} {b : Message G}
    (H : Here G) (x : Cut G) (r r' : Broadcast G) (bad : Finset (Party G)) (p : Private G) (L : Line)
    (hw : a.wait = some kf) (hl : a.log.head? = some (s, b)) (hseat : a.party = H.l.party) (hecho : s.echo = H.echo)
    (hlists : s.lists = H.lists) (hspread : s.spread = H.spread) (hlast : b = H.l.last) (hbad : p.spoiled = bad)
    (hhand : p.received false = H.l.received x false) (hlist : r'.list = r.list) :
    a.heard r p = some (if H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party
        then .inl .quiet else ((H.echo.erase H.l.party).filter (· ∈ bad)).min.elim
          (.inr (kf r (if H.spread then H.l.received x false else r.list))) (.inl <| .complaint ·)) ∧
    EndsR X (takeEnd x r' bad H) H L
      (if H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party then .error (.failed .inconsistent) else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some _ => if H.l.task.attempts = 0 then .error .falseTag else .error .blame
        | none => .ok ((r', if H.spread then H.l.received x false else r.list), H))
      (if H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party then L else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some j => if H.l.task.attempts = 0 then L else L.leave (some (le 1 (H.l.task.number j)))
        | none => L) := by
  refine ⟨?_, ?_⟩
  · rw [heard_eq a r p hw hl, hseat, hecho, hlists, hspread, hlast, hbad, hhand]
  · have h := takeEnd_ends (X := X) x r' bad H L
    rwa [hlist] at h
end Refine.Helped
