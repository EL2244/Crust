import ExactSeeds.Robust.Proof.ProgressActs
import ExactSeeds.Robust.Proof.ProgressValues
import ExactSeeds.Robust.Proof.ProgressAccounts
/-! Progress: the parts of one round of the coordinator. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
namespace Round
section Parts
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} (H : Bytes → Out) (E : Rho → Mat) (pk : Online.Key) (panel : Finset G.H) (msg : Bytes)
  (left : ℕ) (m : G.Mem ρ) (u : G.Sight) (o : G.H → G.Answer ρ) (h : Option G.Test × (G.H → Option G.Dg))
/-- The reveal in an answer, and the message with its commitment. -/
def shown (j : G.H) : Option G.Shown := match o j with | .revealed z => some z | _ => none
def sentOf (j : G.H) : Option (G.Packet × Option G.Dg) :=
  match o j with | .sent y d => if u.check pk.2 ≠ none ∧ d = none then none else some (y, d) | _ => none
/-- The reply to all members, and the next round. -/
def onwardOf (e : G.Msg) (root : Option G.Dg) (list : Option (G.H → G.Shown)) (h : Option G.Test × (G.H → Option G.Dg)) :
    G.Chair ρ H E (Option (Fate × G.Blame) × G.Mem ρ × G.Sight) := do
  let o ← toAll H E u.O fun j => .reply j u.au ((m.tasks u.au j).length - 1) e root list
  let ch : ℕ → Bytes × Chal ← match u.task with
    | .run r _ => challenges (fun x => pure (H x)) pk r (u.view ++ [u.said pk.2 e])
    | .audit _ => pure fun _ => ([], 0)
  let v := u.next pk.2 e ch (← hashes H E (.chain (u.round + 1) u.g e))
  if v.step pk.2 = .stop then pure (none, m, v) else rounds H E pk panel msg left m v o h
/-- The round of a reveal, after the answers are noted. -/
def revealing : G.Chair ρ H E (Option (Fate × G.Blame) × G.Mem ρ × G.Sight) := do
  let leaf : G.H → Option G.Dg ← each Γ.N fun j => (shown o j).elim (pure none) fun z => some <$> hashes H E (.tally (.commit u.prev j z.1 z.2))
  let b : G.Blame := ⟨{j ∈ u.O | shown o j ≠ none ∧ leaf j ≠ h.2 j}, {j ∈ u.O | shown o j = none}⟩
  let list (j : G.H) : G.Shown := (shown o j).getD (0, Classical.arbitrary _)
  if b.named ∪ b.late ≠ ∅ then pure (some (.lost, b), m, u) else
  if ∀ c, (∃ x ∈ h.1, x.Uses c) → ∑ j ∈ u.O, (list j).1 c = 0 then
    onwardOf H E pk panel msg left m u 0 none (some list) (none, fun _ => none) else do
    let _ ← toAll H E u.O fun j => .reply j u.au ((m.tasks u.au j).length - 1) 0 none (some list)
    let b ← accountsOf H E pk m u.O fun j => m.items j fun v c e => ∃ x ∈ h.1, Under pk x (j ∈ panel) v c e
    pure (some (.lost, b), m, u)
/-- Another round that is not Release. -/
def sending (needed : Finset G.H) : G.Chair ρ H E (Option (Fate × G.Blame) × G.Mem ρ × G.Sight) :=
  let d (j : G.H) : Option G.Dg := if j ∈ u.O then (sentOf pk u o j).bind (·.2) else none
  if ∃ j ∈ needed, sentOf pk u o j = none then pure (some (.lost, ⟨∅, {j ∈ needed | sentOf pk u o j = none}⟩), m, u) else do
    let root : Option G.Dg ← if u.check pk.2 = none then pure none else some <$> hashes H E (.tally (.root u.g d))
    onwardOf H E pk panel msg left m u (gather pk panel u fun j => ((sentOf pk u o j).map (·.1)).getD 0) root none (u.check pk.2, d)
variable {H E pk panel msg left m u o h}
theorem rounds_reveal (r : u.Reveals pk.2) :
    rounds H E pk panel msg (left + 1) m u o h = revealing H E pk panel msg left (m.note u o) u o h := by
  rw [rounds]
  exact (if_pos r).trans rfl
theorem rounds_release {a} (r : ¬ u.Reveals pk.2) (s : u.step pk.2 = .release a) :
    rounds H E pk panel msg (left + 1) m u o h = (fun r => (some r, m.note u o, u)) <$>
      release H E pk panel (m.note u o) u msg fun j => (sentOf pk u o j).map (·.1) := by
  rw [rounds]
  refine (if_neg r).trans ?_
  simp only [s]
  rfl
theorem rounds_send (r : ¬ u.Reveals pk.2) (s : ∀ a, u.step pk.2 ≠ .release a) :
    rounds H E pk panel msg (left + 1) m u o h =
      sending H E pk panel msg left (m.note u o) u o (match u.step pk.2 with | .low .. | .band .. => panel | _ => u.O) := by
  rw [rounds]
  refine (if_neg r).trans ?_
  cases q : u.step pk.2
  case release => exact (s _ q).elim
  all_goals rfl
end Parts
/-- The result of the rounds. -/
abbrev Out (Y : Scene) := Option (Fate × Y.G.Blame) × Y.X.Mem × Y.G.Sight
abbrev sent (u : Y.G.Sight) (o : Y.G.H → Y.G.Answer Y.ρ) := sentOf Y.X.pk u o
abbrev onward (J : Turn Y) := onwardOf (ρ := Y.ρ) Y.H Y.E Y.X.pk J.panel J.r.msg

theorem onward_run {left root list z} (run : Runs (onward J left m u e root list h) w z w') : ∃ o w₁ y,
    Runs (toAll Y.H Y.E u.O fun j => .reply j u.au ((m.tasks u.au j).length - 1) e root list) w o w₁ ∧
    Y.T (.chain (u.round + 1) u.g e) = some y ∧ if (Y.X.next u e y).step Y.X.t = .stop then z = (none, m, Y.X.next u e y) ∧ w' = w₁ else
      Runs (rounds Y.H Y.E Y.X.pk J.panel J.r.msg left m (Y.X.next u e y) o h) w₁ z w' := by
  obtain ⟨o, w₁, r₁, run⟩ := runs_bind.1 run
  refine ⟨o, w₁, ?_⟩
  have run : Runs (hashes Y.H Y.E (.chain (u.round + 1) u.g e) >>= fun y =>
      if (Y.X.next u e y).step Y.X.t = .stop then pure (none, m, Y.X.next u e y) else
        rounds Y.H Y.E Y.X.pk J.panel J.r.msg left m (Y.X.next u e y) o h) w₁ z w' := by
    unfold Setup.next Setup.ch Sight.key
    cases q : u.task
    · simp only [q, challenges_eq (H := Y.H) Y.X.pk (fun _ => rfl), pure_bind] at run
      exact run
    · simp only [q, pure_bind] at run
      exact run
  obtain ⟨y, w₂, r₂, r₃⟩ := runs_bind.1 run
  obtain ⟨t, rfl⟩ := runs_hashes.1 r₂
  refine ⟨y, r₁, t, ?_⟩
  by_cases s : (Y.X.next u e y).step Y.X.t = .stop
  · rw [if_pos s] at r₃ ⊢
    exact runs_pure.1 r₃
  · rwa [if_neg s] at r₃ ⊢

theorem keep_keep : u.keep Y.X.t (u.keep Y.X.t e) = u.keep Y.X.t e := by
  funext a z
  simp only [Sight.keep]
  split_ifs <;> rfl
theorem keep_zero : u.keep Y.X.t 0 = 0 := by
  funext a z
  simp only [Sight.keep]
  split_ifs <;> rfl
theorem not_stops {r g} (t : Y.T (.chain r g e) = some y) : ¬ u.Stops Y.X.t y.2 := fun ⟨c, _, k⟩ => Y.calm.chains _ _ _ _ t c k
theorem shown_eq {z} : shown o j = some z ↔ o j = .revealed z := by
  unfold shown
  split <;> simp_all
theorem sent_some {k d} (s : sent u o j = some (k, d)) : o j = .sent k d := by
  unfold sent sentOf at s
  split at s
  · split_ifs at s
    cases s
    assumption
  · cases s
/-- A message of a member is noted. -/
theorem noted_sent (hj : j ∈ u.O) {k d} (s : o j = .sent k d) : ∃ z ∈ (m.note u o).trail j, z.u = u ∧ z.msg = k := by
  simp only [Mem.note, hj, s, not_true, if_false]
  exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
theorem noted_revealed (hj : j ∈ u.O) {z} (s : o j = .revealed z) : (m.note u o).trail j ≠ [] := by
  simp only [Mem.note, hj, s, not_true, if_false]
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
/-- An honest member has sent its message in the right form. -/
theorem honest_sent (A : J.At m u o h w) (r : ¬ u.Reveals Y.X.t) (hj : j ∈ u.O) (c : j ∉ Y.X.C) :
    ∃ k d, o j = .sent k d ∧ sent u o j = some (k, d) := by
  obtain ⟨k, d, e, q⟩ := (A.spoken j (mem_sdiff.2 ⟨(A.course.facts A.named).1 ▸ hj, c⟩)).send r
  refine ⟨k, d, e, ?_⟩
  simp only [sent, sentOf, e]
  refine if_neg fun ⟨a, b⟩ => ?_
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨_, -, -, -, -, -, n, -⟩ := q x hx
  exact n b
theorem needed_sub (e : u.O = J.r.O) : J.needed u ⊆ u.O := by
  unfold Turn.needed
  split
  exacts [e ▸ J.sub, e ▸ J.sub, Subset.rfl]
/-- What the rounds give. -/
def Ends (J : Turn Y) (m : Y.X.Mem) (au : Bool) (w : Desk Y) (z : Out Y) (w' : Desk Y) : Prop :=
  Apart univ w w' ∧ z.2.1.reqs = m.reqs ∧ Rest z.2.1 w' ∧ (∀ y ∈ z.1, y.2.named ∪ y.2.late ⊆ Y.X.C ∧ Stands J.r (J.b, 0) y.2 w' y.1) ∧
    (z.1 = none → if au then (J.b, 0) ∈ w'.L.passed else J.Shut z.2.1 z.2.2 w')
theorem ends_some {au f} {b : Y.G.Blame} (a : Apart univ w w') (R : Rest m w') (c : b.named ∪ b.late ⊆ Y.X.C) (s : Stands J.r (J.b, 0) b w' f) :
    Ends J m au w (some (f, b), m, u) w' :=
  ⟨a, rfl, R, fun _ e => by cases e; exact ⟨c, s⟩, nofun⟩
/-- After the reply the rounds end at a stop, or go on from the next view. -/
theorem onward_ends {left root list z} (A : J.At m u o h w) (g : ∀ y, Y.T (.chain (u.round + 1) u.g e) = some y → J.Gives (m.note u o) u e y)
    (r : Replies u o h h' root list)
    (ih : ∀ {v o' w₁}, J.At (m.note u o) v o' h' w₁ → v.au = u.au → v.round = u.round + 1 →
      Runs (rounds Y.H Y.E Y.X.pk J.panel J.r.msg left (m.note u o) v o' h') w₁ z w' → Ends J (m.note u o) u.au w₁ z w')
    (run : Runs (onward J left (m.note u o) u e root list h') w z w') : Ends J (m.note u o) u.au w z w' := by
  obtain ⟨o', w₁, y, r₁, t, run⟩ := onward_run run
  have g := g y t
  split_ifs at run with s
  · obtain ⟨rfl, rfl⟩ := run
    cases q : u.au
    · obtain ⟨S, a⟩ := onward_shut A g r r₁ q s
      exact ⟨a, rfl, S.rest, nofun, fun _ => S⟩
    · obtain ⟨R, p, a⟩ := onward_passed A g r r₁ q ((A.course.audit_stop A.named q A.goes).1 s)
      exact ⟨a, rfl, R, nofun, fun _ => p⟩
  · obtain ⟨A', a⟩ := onward_at A g r r₁ s
    have f : Y.X.Follows u (Y.X.next u e y) := ⟨e, y, g.1, rfl⟩
    obtain ⟨a', k⟩ := ih A' (after_key (.single f)).2.2.2.2.1 (follows_round f) run
    exact ⟨a.trans a', k⟩
end Round
end ExactSeeds.Robust.Proof.Progress
