import ExactSeeds.Robust.Proof.ProgressCourse
/-! Progress: what one act of an honest party changes in its own part. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {m : Y.X.Mem} {w w' : Desk Y} {u v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ}
  {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {list : Option (Y.G.H → Y.G.Shown)} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
/-- The asks of party `j` on runs and audits. -/
def Mine (j : Y.G.H) : Y.G.Ask Y.ρ → Prop
  | .start i .. | .audit i _ | .reply i .. | .plain (.closeRun i _) => i = j
  | _ => False
/-- Party `j` sends the round of the view `u` of its task `n`, with the answer `z`. -/
structure Speaks (n : ℕ) (u : Y.G.Sight) (ρ : Y.G.Dg) (z : Y.G.Answer Y.ρ) (j : Y.G.H) (p p' : Own Y) : Prop where
  tasks : p'.tasks = update p.tasks u.au ((p.tasks u.au).set n (if u.Goes Y.X.t then some u else none))
  ended : p'.ended = p.ended
  party : p'.party = p.party
  opened : p'.opened = p.opened
  reveal : u.Reveals Y.X.t → ∃ s full, p.seat u.prev = some s ∧ z = .revealed (s.m, s.salt) ∧
    p'.trail = p.trail.map (fun w => if w.n = n ∧ w.u.au = u.au ∧ w.u.round + 1 = u.round then { w with entry := some s.m } else w) ++
      [⟨n, u, 0, none⟩] ∧ p'.seat = update p.seat u.prev (some { s with root := some ρ, full := full })
  send : ¬ u.Reveals Y.X.t → ∃ k d, z = .sent k d ∧ p'.trail = p.trail ++ [⟨n, u, k, none⟩] ∧ (u.check Y.X.t = none → p'.seat = p.seat) ∧
    ∀ x, u.check Y.X.t = some x → ∃ en salt, p'.seat = update p.seat u.g (some ⟨u.frame x, en, salt, none, False, False, False⟩) ∧
      d ≠ none ∧ Y.T (.tally (.commit u.g j en salt)) = d
/-- The reveal and the commit of the view are open to the party. -/
def MaySpeak (u : Y.G.Sight) (j : Y.G.H) (p : Own Y) : Prop :=
  (u.Reveals Y.X.t → ∃ s, p.seat u.prev = some s ∧ s.root = none ∧ ¬ s.gone) ∧
    ∀ x, u.check Y.X.t = some x → p.seat u.g = none ∧ j ∈ u.O \ Y.X.C ∧ ∃ c, x.Uses c
/-- The party has revealed its entry of the list and waits for the list. -/
def Waits (u : Y.G.Sight) (j : Y.G.H) (p : Own Y) (E : Y.G.H → Y.G.Shown) (s : Y.G.tallies.Seat) : Prop :=
  p.seat u.prev = some s ∧ s.root ≠ none ∧ ¬ s.listed ∧ ¬ s.gone ∧ (s.m, s.salt) = E j
/-- The list gives the root that the party took, and sums to zero. -/
def Passes (u : Y.G.Sight) (j : Y.G.H) (p : Own Y) (E : Y.G.H → Y.G.Shown) : Prop := ∃ s, Waits u j p E s ∧
  Y.T (.tally (.root u.prev fun l => if l ∈ s.frame.P then Y.T (.tally (.commit u.prev l (E l).1 (E l).2)) else none)) = s.root ∧
  ∀ c ∈ s.frame.rings, ∑ l ∈ s.frame.P, (E l).1 c = 0
/-- The act keeps the trail, the numbers of tasks, the digests of commits and the audits. -/
structure Still (p p' : Own Y) : Prop where
  tasks : ∀ au, (p'.tasks au).length = (p.tasks au).length
  trail : p'.trail = p.trail
  opened : p'.opened = p.opened
  seat : ∀ g, p'.seat g = none ↔ p.seat g = none
  runs : p'.party.runs.length = p.party.runs.length
  audits : p'.party.audits = p.party.audits
/-- The party has taken the reply that leads from `u` to `v`, and has not yet sent. -/
structure Took (n : ℕ) (u v : Y.G.Sight) (p p' : Own Y) : Prop where
  still : Still p p'
  seat : ¬ u.Reveals Y.X.t → p'.seat = p.seat
  run : ∀ r, u.key = .inl r → ∃ live : Bool, p'.party.runs[n]? = some ⟨r, v.view, live⟩ ∧ (live ↔ v.Goes Y.X.t)
/-- The party holds the view `u` in its task `n`, and the reply comes with a list that passes if the round was a reveal. -/
structure Holding (n : ℕ) (u : Y.G.Sight) (list : Option (Y.G.H → Y.G.Shown)) (j : Y.G.H) (p : Own Y) : Prop where
  grown : Y.X.Grown u
  task : (p.tasks u.au)[n]? = some (some u)
  run : ∀ r, u.key = .inl r → p.party.runs[n]? = some ⟨r, u.view, true⟩
  pass : u.Reveals Y.X.t → ∃ E, list = some E ∧ Passes u j p E
/-- The list holds the reveals, which open the commitments and sum to zero. -/
def Opens (u : Y.G.Sight) (o : Y.G.H → Y.G.Answer Y.ρ) (h : Pledge Y) (E : Y.G.H → Y.G.Shown) : Prop :=
  ∀ j ∈ u.O, o j = .revealed (E j) ∧ Y.T (.tally (.commit u.prev j (E j).1 (E j).2)) = h.2 j ∧ h.2 j ≠ none
def Zero (u : Y.G.Sight) (h : Pledge Y) (E : Y.G.H → Y.G.Shown) : Prop := ∀ c, (∃ x ∈ h.1, x.Uses c) → ∑ j ∈ u.O, (E j).1 c = 0
/-- The reply comes with a list that passes if the round was a reveal, and with the root of the commitments if it had a commit. -/
structure Replies (u : Y.G.Sight) (o : Y.G.H → Y.G.Answer Y.ρ) (h h' : Pledge Y) (root : Option Y.G.Dg)
    (list : Option (Y.G.H → Y.G.Shown)) : Prop where
  pass : u.Reveals Y.X.t → ∃ E, list = some E ∧ Opens u o h E ∧ Zero u h E
  test : h'.1 = u.check Y.X.t
  root : u.check Y.X.t ≠ none → (∀ j ∉ u.O, h'.2 j = none) ∧ (∀ j ∈ u.O \ Y.X.C, ∀ k d, o j = .sent k d → h'.2 j = d) ∧
    ∃ ρ, root = some ρ ∧ Y.T (.tally (.root u.g h'.2)) = some ρ
end ExactSeeds.Robust.Proof.Progress
