import ExactSeeds.Robust.Proof.BoxDefs
import ExactSeeds.Robust.Proof.Fronts
/-! The oracle as two tables, the laws of acts on tallies, and sides with simulated accounts. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Box
open Classical Finset Function Common Engine Setup
open RobustTools (Wording Tallying Committing Checks Accounting)
open SlotRuns.Proof (beside)
open scoped ENNReal
variable (X : Setup)

/-- The call is on a tally. -/
def OnTally (z : X.G.Hash) : Prop := ∃ y, z = .tally y
variable {X}
theorem merge_other {z : X.G.Hash} (hz : ¬ OnTally X z) (S : X.Tt) (T : X.Tb) : X.merge S T z = T z := by
  cases z <;> first | rfl | exact absurd ⟨_, rfl⟩ hz
theorem merge_left (S : X.Tt) (T : X.Tb) (y : X.entering.commits.Hash) (d : Option X.G.Dg) :
    X.merge (update S y d) T = update (X.merge S T) (.tally y) d := by
  funext z
  by_cases e : z = .tally y
  · subst e; rw [update_self]; exact update_self y d S
  rw [update_of_ne e]
  cases z <;> try rfl
  exact update_of_ne (fun c => e (congrArg _ c)) ..
theorem merge_right (S : X.Tt) (T : X.Tb) {y : X.G.Hash} (hy : ¬ OnTally X y) (d : Option y.Ans) :
    X.merge S (update T y d) = update (X.merge S T) y d := by
  funext z
  by_cases e : z = y
  · subst e; rw [merge_other hy, update_self, update_self]
  rw [update_of_ne e]
  cases z <;> first | exact update_of_ne e .. | rfl
theorem ro_tally (y : X.entering.commits.Hash) (S : X.Tt) (T : X.Tb) :
    ro X.G.uniform (.tally y) (X.merge S T) = (X.hashes y S).map fun r => (r.1, X.merge r.2 T) := by
  rcases e : S y with _ | d
  · rw [show X.hashes y S = _ from ro_none _ e, ro_none _ (show X.merge S T (.tally y) = none from e), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun d => congrArg _ (merge_left S T y _).symm)
  · rw [show X.hashes y S = _ from ro_some _ e, ro_some _ (show X.merge S T (.tally y) = some d from e), PMF.pure_map]
theorem ro_other {y : X.G.Hash} (hy : ¬ OnTally X y) (S : X.Tt) (T : X.Tb) :
    ro X.G.uniform y (X.merge S T) = (ro X.G.uniform y T).map fun r => (r.1, X.merge S r.2) := by
  rcases e : T y with _ | d
  · rw [ro_none _ e, ro_none _ ((merge_other hy S T).trans e), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun d => congrArg _ (merge_right S T hy _).symm)
  · rw [ro_some _ e, ro_some _ ((merge_other hy S T).trans e), PMF.pure_map]
theorem splitCall_other {y : X.G.Hash} (hy : ¬ OnTally X y) : X.splitCall y = call (R := Split.Ans X) (Sum.inr y) := by
  cases y <;> first | rfl | exact absurd ⟨_, rfl⟩ hy

section Laws
variable {Q σ τ α : Type} {R : Q → Type}
/-- Code on tallies, under a host that answers as the table on tallies does. -/
theorem law_code {h : (x : Q) → σ → PMF (R x × σ)} {g : X.entering.commits.Hash → Prog Q R X.G.Dg} (abs : X.Tt → σ)
    (e : ∀ z S, lawWith h (g z) (abs S) = (X.hashes z S).map fun r => (r.1, abs r.2)) (p : X.entering.commits.Code α) (S : X.Tt) :
    lawWith h (p.via g) (abs S) = (lawWith X.hashes p S).map fun r => (r.1, abs r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs abs (fun z S => (e z S).symm) p S).symm
theorem code_first (p : X.entering.commits.Code α) (S : X.Tt) (T : X.Tb) :
    lawWith (ro X.G.uniform) (p.via fun z => call (R := Hash.Ans) (.tally z)) (X.merge S T) =
      (lawWith X.hashes p S).map fun r => (r.1, X.merge r.2 T) :=
  law_code (X.merge · T) (fun z S => (lawWith_call ..).trans (ro_tally z S T)) p S
theorem left_call (z : X.G.Hash) (L : X.BoxLog) (T : X.Tb) :
    lawWith X.leftHost (X.leftCall z) (L, T) = (ro X.G.uniform z T).map fun r => (r.1, L, r.2) := lawWith_call ..
theorem code_mid (p : X.entering.commits.Code α) (L : X.BoxLog) (S : X.Tt) (T : X.Tb) :
    lawWith X.leftHost (p.via fun z => X.leftCall (.tally z)) (L, X.merge S T) =
      (lawWith X.hashes p S).map fun r => (r.1, L, X.merge r.2 T) :=
  law_code (fun S => (L, X.merge S T)) (fun z S => by rw [left_call, ro_tally, PMF.map_comp]; rfl) p S
variable (h : (c : X.words.Send) → σ → PMF (X.words.Msg × σ))
theorem law_act (k : (y : X.Act) → τ → X.entering.commits.Code (Act.Ans X y × τ)) (y : X.Act) (u : σ) (s : τ) (S : X.Tt) (T : X.Tb) :
    lawWith (X.splitHost h (under X.hashes k)) (X.act y) ((u, s, S), T) =
      (lawWith X.hashes (k y s) S).map fun r => (r.1.1, (u, r.1.2, r.2), T) := by
  rw [act, lawWith_call]
  simp only [beside, under, PMF.map_comp]
  rfl
theorem law_send (k : (y : X.Act) → τ → PMF (Act.Ans X y × τ)) (c : X.words.Send) (u : σ) (s : τ) (T : X.Tb) :
    lawWith (X.splitHost h k) (call (R := Split.Ans X) (.inl (.inl c))) ((u, s), T) = (h c u).map fun r => (r.1, (r.2, s), T) := by
  rw [lawWith_call]
  simp only [beside, PMF.map_comp]
  rfl
theorem law_other (k : (y : X.Act) → τ → PMF (Act.Ans X y × τ)) {z : X.G.Hash} (hz : ¬ OnTally X z) (u : σ × τ) (T : X.Tb) :
    lawWith (X.splitHost h k) (X.splitCall z) (u, T) = (ro X.G.uniform z T).map fun r => (r.1, u, r.2) := by
  rw [splitCall_other hz]; exact lawWith_call ..
end Laws

/-! ## Sides with simulated accounts -/

variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → σ' → PMF (R' x × σ')}
  {Rel : (X.St × X.G.tallies.State) × σ → (X.St × X.G.tallies.State) × σ' → Prop}
/-- Two laws that are images of two coupled distributions. -/
theorem pair_lift {α α' γ γ' : Type} {P : α × σ → α' × σ' → Prop} {p : Prog Q R α} {p' : Prog Q' R' α'} {s s'} {l : PMF γ} {l' : PMF γ'}
    {f : γ → α × σ} {f' : γ' → α' × σ'} (e : lawWith h p s = l.map f) (e' : lawWith h' p' s' = l'.map f')
    (c : Coupled (fun a b => P (f a) (f' b)) 1 0 l l') : Pair h h' P p s p' s' := by
  rw [Pair, e, e']; exact c.map
/-- One draw on both sides, and related programs after it. -/
theorem pair_draw {α α' γ : Type} {P : α × σ → α' × σ' → Prop} (l : PMF γ) {f : γ → Prog Q R α} {f' : γ → Prog Q' R' α'} {s s'}
    (c : ∀ a, Pair h h' P (f a) s (f' a) s') : Pair h h' P (sample l >>= f) s (sample l >>= f') s' :=
  (Pair.sample l).bind fun r r' e => by rw [← e.1, e.2.1, e.2.2]; exact c _
variable (Rel) in
/-- Equal answers on summaries, and related states. -/
def Beside (a : X.Party × σ) (b : X.Party × σ') : Prop := a.1.2 = b.1.2 ∧ Rel (a.1.1, a.2) (b.1.1, b.2)
variable {oracle : (z : X.G.Hash) → Prog Q R z.Ans} {oracle' : (z : X.G.Hash) → Prog Q' R' z.Ans}
  (o : ∀ z, Relayed h h' Rel (oracle z) (oracle' z))
include o
theorem passes_beside (z) : Relayed h h' (Beside Rel) (oracle z) (oracle' z) := fun x s x' s' e =>
  (o z x.1 s x'.1 s' e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩
theorem pair_talk (S : X.G.accounts.Statement) (n : ℕ) (g t) {x s x' s'} (e : Rel (x, s) (x', s')) :
    Pair h h' (fun r r' => r.1 = r'.1 ∧ Rel (x, r.2) (x', r'.2))
      (Checks.talk S (fun r g e => oracle (.fold r g e)) (fun t => sample (Accounting.drawn S t)) n g t) s
      (Checks.talk S (fun r g e => oracle' (.fold r g e)) (fun t => sample (Accounting.drawn S t)) n g t) s' := by
  induction n generalizing g t s s' with
  | zero => exact .pure ⟨rfl, e⟩
  | succ n ih =>
    refine (Pair.sample _).bind ?_
    rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    refine (o _ _ _ _ _ e).bind ?_
    rintro ⟨a, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
    exact .ite (fun _ => .pure ⟨rfl, e⟩) fun _ => ih _ _ e
theorem twin_accounts {side : X.G.Side X.ρ Q R (X.St × X.G.tallies.State)} {side' : X.G.Side X.ρ Q' R' (X.St × X.G.tallies.State)}
    {D : X.G.H → Finset X.G.H → Prop}
    (starts : ∀ i r x s, ∀ y ∈ (lawWith h (side.rules (.start i r) x) s).support, y.1.1 = .done → D i r.O)
    (rules : ∀ y x s x' s', Rel (x, s) (x', s') → Acts h h' Rel (side.rules y x) s (side'.rules y x') s')
    (sends : ∀ m j u last x s x' s', D j u.O → Rel (x, s) (x', s') →
      Acts h h' Rel (side.sends m j u last x) s (side'.sends m j u last x') s')
    (commits : ∀ m j u y x s x' s', Rel (x, s) (x', s') → Acts h h' Rel (side.commits m j u y x) s (side'.commits m j u y x') s')
    (reveals : ∀ j g root x s x' s', Rel (x, s) (x', s') → Acts h h' Rel (side.reveals j g root x) s (side'.reveals j g root x') s')
    (passes : ∀ j g E x s x' s', Rel (x, s) (x', s') → Acts h h' Rel (side.passes j g E x) s (side'.passes j g E x') s') :
    Twin h h' (Beside Rel) D (X.withAccounts oracle side) (X.withAccounts oracle' side') where
  starts i r x s _ _ _ y hy := by
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact starts i r _ s z hz
  rules y _ _ _ _ e := .map ((rules y _ _ _ _ e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩)
  sends m j u last _ _ _ _ d e := .map ((sends m j u last _ _ _ _ d e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩)
  commits m j u y _ _ _ _ _ e := .map ((commits m j u y _ _ _ _ e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩)
  reveals j g root _ _ _ _ e := .map ((reveals j g root _ _ _ _ e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩)
  passes j g E _ _ _ _ e := .map ((passes j g E _ _ _ _ e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩)
  proves _ _ _ S _ _ _ _ _ _ _ e := .map (.map ((pair_talk o S _ _ _ e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩))
  answers m l y sm := by
    rintro ⟨x, d⟩ s ⟨x', _⟩ s' - - - ⟨rfl, e⟩
    refine .map ((Pair.sample _).bind ?_)
    rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    exact .pure ⟨rfl, rfl, e⟩
end ExactSeeds.Robust.Proof.Box
