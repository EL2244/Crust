import ExactSeeds.Robust.Proof.BoxLaws
import ExactSeeds.Robust.Proof.BoxForms
import ExactSeeds.Robust.Proof.FrontsCalls
/-! The two middle games against the parties over hosts of words and of tallies. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Box
open Classical Finset Function Common Engine Setup
open RobustTools (Wording Tallying Committing)
open scoped ENNReal
variable {X : Setup} (μ : X.G.Streams)

section Rules
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → σ' → PMF (R' x × σ')}
theorem pair_memory (y st s s') : Pair h h' (fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = s')
    (memory (G := X.G) X.ρ X.cap (fun y => pure (X.H y)) X.a X.s y st) s
    (memory (G := X.G) X.ρ X.cap (fun y => pure (X.H y)) X.a X.s y st) s' := by
  rw [memory_eq (Q := Q), memory_eq (Q := Q')]
  exact Pair.quiet _
/-- A start goes on only for an online party. -/
theorem starts_online (oracle) (ν : X.G.Streams) (i r x s) : ∀ y ∈ (lawWith h ((parties X.ρ X.cap oracle (fun y => pure (X.H y)) X.a X.s ν).rules
    (.start i r) x) s).support, y.1.1 = .done → i ∈ r.O := by
  intro y hy e
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  by_contra c
  simp only [memory, host] at hz
  rw [if_neg fun k => c k.2.1, mem_lawWith_pure] at hz
  subst hz
  cases e
end Rules

/-! ## Steps of tallies that do not read which sums are fixed -/

/-- Equal answers, equal seats and one table. -/
def Seats {α : Type} (r : (α × X.G.tallies.State) × X.Tt) (r' : (α × X.G.tallies.State × Unit) × X.Tt) : Prop :=
  r.1.1 = r'.1.1 ∧ r.1.2.seat = r'.1.2.1.seat ∧ r.2 = r'.2
theorem hashes_self {α : Type} (p : X.entering.commits.Code α) (S : X.Tt) : Pair X.hashes X.hashes Eq p S p S := Coupled.refl _
theorem seats_commit {s s' : X.G.tallies.State} (e : s.seat = s'.seat) (κ j a m) (S : X.Tt) :
    Pair X.hashes X.hashes Seats (s.commitTo κ j a m) S ((fun r => (r.1, r.2, ())) <$> s'.commitTo κ j a m) S := by
  refine pair_draw _ fun y => (hashes_self (call _) _).bind ?_
  rintro _ _ rfl
  exact .pure ⟨rfl, by simp only [Committing.State.put, e], rfl⟩
theorem seats_test {s s' : X.G.tallies.State} (e : s.seat = s'.seat) (κ j E) (S : X.Tt) :
    Pair X.hashes X.hashes Seats (s.test κ False j E) S ((fun r => (r.1, r.2, ())) <$> s'.test κ False j E) S := by
  have no : Pair X.hashes X.hashes Seats (pure ((none : Option Prop), s)) S ((fun r => (r.1, r.2, ())) <$> pure (none, s')) S :=
    .pure ⟨rfl, e, rfl⟩
  unfold Committing.State.test
  rw [← e]
  split
  · split
    · split
      · rw [Functor.map_map]
        refine .map ((hashes_self _ S).mono ?_)
        rintro _ _ rfl
        exact ⟨by simp, by simp only [Committing.State.put, e], rfl⟩
      · exact no
    · exact no
  · exact no
theorem seats_reveal {s s' : X.G.tallies.State} (e : s.seat = s'.seat) (κ j ρ) :
    (s.reveal κ j ρ).1 = (s'.reveal κ j ρ).1 ∧ (s.reveal κ j ρ).2.seat = (s'.reveal κ j ρ).2.seat := by
  obtain ⟨seat, t, f⟩ := s
  obtain ⟨_, t', f'⟩ := s'
  subst e
  simp only [Committing.State.reveal]
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ## The first middle game -/

variable (X) in
/-- One state of items and runs, equal seats, and one table. -/
inductive First : (X.St × X.G.tallies.State) × X.Tb →
    (X.St × X.G.tallies.State) × (Unit × (X.G.tallies.State × Unit) × X.Tt) × X.Tb → Prop
  | mk (st s s₀ s' S T) : s.seat = s'.seat → First ((st, s), X.merge S T) ((st, s₀), ((), (s', ()), S), T)
variable (w : X.words.Table) (v : X.entering.Table)
theorem first_oracle (z) : Relayed (ro X.G.uniform) (X.splitHost (X.trueWords w) (X.trueTallies v)) (First X) (call z) (X.splitCall z) := by
  rintro _ _ _ _ ⟨st, s, s₀, s', S, T, e⟩
  by_cases c : OnTally X z
  · obtain ⟨z, rfl⟩ := c
    refine pair_lift ((lawWith_call ..).trans (ro_tally z S T)) (law_act _ _ (.hash z) () (s', ()) S T) ?_
    simp only [Tallying.steps, lawWith_map, lawWith_call]
    rw [← PMF.map_id (X.hashes z S)]
    refine .map ?_
    rw [PMF.map_id]
    exact (Coupled.refl _).mono (by rintro _ _ rfl; exact ⟨rfl, .mk _ _ _ _ _ _ e⟩) le_rfl le_rfl
  · exact .of_images _ _ _ ((lawWith_call ..).trans (ro_other c S T)) (law_other _ _ c _ T) fun _ => ⟨rfl, .mk _ _ _ _ _ _ e⟩
/-- Code of the parties on tallies against an act of the host. -/
theorem first_code {α : Type} {p : X.entering.commits.Code (α × X.G.tallies.State)} {p' : Prog X.Split (Split.Ans X) α}
    {q : X.entering.commits.Code (α × X.G.tallies.State × Unit)} {s' : X.G.tallies.State} {S : X.Tt} {T : X.Tb} (x' : X.St × X.G.tallies.State)
    (e' : lawWith (X.splitHost (X.trueWords w) (X.trueTallies v)) p' (((), (s', ()), S), T) =
      (lawWith X.hashes q S).map fun r => (r.1.1, ((), r.1.2, r.2), T)) (c : Pair X.hashes X.hashes Seats p S q S) :
    Acts (ro X.G.uniform) (X.splitHost (X.trueWords w) (X.trueTallies v)) (First X)
      ((fun r => (r.1, x'.1, r.2)) <$> p.via fun z => call (R := Hash.Ans) (.tally z)) (X.merge S T) ((·, x') <$> p')
      (((), (s', ()), S), T) :=
  .map (pair_lift (code_first p S T) e' (Coupled.mono c (fun r _ k => ⟨k.1, by
    rw [show r.2 = _ from k.2.2]; exact .mk _ _ _ _ _ _ k.2.1⟩) le_rfl le_rfl))
theorem first_twin : Twin (ro X.G.uniform) (X.splitHost (X.trueWords w) (X.trueTallies v)) (Beside (First X)) (· ∈ ·)
    (X.withAccounts (fun z => call z) (parties X.ρ X.cap (fun z => call z) (fun y => pure (X.H y)) X.a X.s (X.tab μ w v))) (X.split μ) := by
  refine twin_accounts (first_oracle w v) (starts_online _ _) ?_ ?_ ?_ ?_ ?_
  · rintro y _ _ _ _ ⟨st, s, s₀, s', S, T, e⟩
    refine .map ((pair_memory y st _ _).mono ?_)
    rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, .mk _ _ _ _ _ _ e⟩
  · rintro m j u last _ _ _ _ d ⟨st, s, s₀, s', S, T, e⟩
    refine Pair.bind (p := pure ()) (f := fun _ => pure (u.message X.A X.t j (X.whole (X.tab μ w v) m st j), st, s))
      (P := fun r r' => r = ((), X.merge S T) ∧ r' = (Wording.real w (X.sending μ m st u j), ((), (s', ()), S), T)) ?_ ?_
    · rw [Pair, law_send, trueWords, PMF.pure_map]
      exact .pure ⟨rfl, rfl⟩
    · rintro _ _ ⟨rfl, rfl⟩
      exact .pure ⟨send_eq X μ w v m st u j d, .mk _ _ _ _ _ _ e⟩
  · rintro m j u y _ _ _ _ ⟨st, s, s₀, s', S, T, e⟩
    have o : s'.Open u.g j (u.frame y) ↔ s.Open u.g j (u.frame y) := by simp only [Committing.State.Open, show s.seat = s'.seat from e]
    have law := law_act (X.trueWords w) (Tallying.steps (G := X.entering) (fun x (_ : Unit) => .pure (Tallying.real v x, ()))
      (fun _ _ _ _ _ => True) False) (.commit u.g j (u.frame y) (X.ownEntry μ m st u y j)) () (s', ()) S T
    by_cases c : s.Open u.g j (u.frame y)
    · simp only [parties, if_pos c]
      refine first_code w v (st, s₀) (law.trans ?_) (seats_commit (s' := { s' with tight := update s'.tight u.g True }) e _ _ _ _ S)
      simp only [Tallying.steps, if_pos (o.2 c), lawWith_sample_seq, PMF.pure_bind]
      rw [← entry_eq]
      rfl
    · simp only [parties, if_neg c]
      refine first_code w v (p := pure (none, s)) (q := pure (none, s', ())) (st, s₀) (law.trans ?_) (.pure ⟨rfl, e, rfl⟩)
      simp only [Tallying.steps, if_neg (mt o.1 c)]
  · rintro j g root _ _ _ _ ⟨st, s, s₀, s', S, T, e⟩
    exact first_code w v (p := pure (s.reveal g j root)) (st, s₀) (law_act _ _ (.root g j root) () (s', ()) S T)
      (.pure ⟨(seats_reveal e ..).1, (seats_reveal e ..).2, rfl⟩)
  · rintro j g E _ _ _ _ ⟨st, s, s₀, s', S, T, e⟩
    exact first_code w v (st, s₀) (law_act _ _ (.list g j E) () (s', ()) S T) (seats_test e _ _ _ S)

/-! ## The second middle game -/

variable (X) in
/-- One state of items and runs, of tallies and of both logs, and one table. -/
inductive Second : (X.St × X.G.tallies.State) × (X.words.Log × (X.G.tallies.State × X.entering.Log) × X.Tt) × X.Tb →
    (X.St × X.G.tallies.State) × X.BoxLog × X.Tb → Prop
  | mk (st s₀ W s L S T) : Second ((st, s₀), (W, (s, L), S), T) ((st, s), (W, L), X.merge S T)
theorem second_oracle (z) : Relayed (X.splitHost Wording.ideal X.drawnTallies) X.leftHost (Second X) (X.splitCall z) (X.leftCall z) := by
  rintro _ _ _ _ ⟨st, s₀, u, s, L, S, T⟩
  by_cases c : OnTally X z
  · obtain ⟨z, rfl⟩ := c
    refine .of_images (X.hashes z S) (fun r => (r.1, (u, (s, L), r.2), T)) (fun r => (r.1, (u, L), X.merge r.2 T))
      ((law_act _ _ (.hash z) u (s, L) S T).trans ?_) ?_ fun _ => ⟨rfl, .mk ..⟩
    · simp only [Tallying.steps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · rw [left_call, ro_tally, PMF.map_comp]; rfl
  · refine .of_images _ _ (fun r => (r.1, (u, L), X.merge S r.2)) (law_other _ _ c _ T) ?_ fun _ => ⟨rfl, .mk ..⟩
    rw [left_call, ro_other c, PMF.map_comp]; rfl
/-- An act of the host of tallies against code of the parties. -/
theorem second_code (y : X.Act) (st : X.St) (s₀ s : X.G.tallies.State) (W L S) (T : X.Tb)
    {p' : Prog X.Left (Left.Ans X) (Act.Ans X y × X.St × X.G.tallies.State)}
    (e' : lawWith X.leftHost p' ((W, L), X.merge S T) = (lawWith X.hashes (Tallying.steps (G := X.entering) Tallying.ideal
      (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True y (s, L)) S).map
        fun r => ((r.1.1, st, r.1.2.1), (W, r.1.2.2), X.merge r.2 T)) :
    Acts (X.splitHost Wording.ideal X.drawnTallies) X.leftHost (Second X) ((·, st, s₀) <$> X.act y) ((W, (s, L), S), T) p'
      ((W, L), X.merge S T) :=
  .of_images _ _ _ ((lawWith_map ..).trans ((congrArg _ (law_act _ _ y W (s, L) S T)).trans (PMF.map_comp ..))) e' fun _ => ⟨rfl, .mk ..⟩
theorem second_twin : Twin (X.splitHost Wording.ideal X.drawnTallies) X.leftHost (Beside (Second X)) (· ∈ ·) (X.split μ) (X.boxed μ) := by
  refine twin_accounts second_oracle (starts_online X.splitCall μ) ?_ ?_ ?_ ?_ ?_
  · rintro y _ _ _ _ ⟨st, s₀, W, s, L, S, T⟩
    refine .map ((pair_memory y st _ _).mono ?_)
    rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, .mk ..⟩
  · rintro m j u last _ _ _ _ - ⟨st, s₀, W, s, L, S, T⟩
    refine Pair.bind (P := fun r r' => r.1 = r'.1 ∧ Second X ((st, s₀), r.2) ((st, s), r'.2)) ?_ ?_
    · refine .of_images _ _ (fun r => (r.1, (r.2, L), X.merge S T)) (law_send _ _ _ W _ T) ?_ fun _ => ⟨rfl, .mk ..⟩
      rw [lawWith_call]
      simp only [SlotRuns.Proof.beside, PMF.map_comp]
      rfl
    · rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, e⟩
      exact .pure ⟨rfl, e⟩
  · rintro m j u y _ _ _ _ ⟨st, s₀, W, s, L, S, T⟩
    refine second_code (.commit u.g j (u.frame y) (X.ownEntry μ m st u y j)) st s₀ s W L S T ?_
    by_cases c : s.Open u.g j (u.frame y)
    · simp only [Tallying.steps, if_pos c, lawWith_call_seq, lawWith_sample_seq, SlotRuns.Proof.beside, entries, PMF.map_comp, PMF.bind_map,
        PMF.map_bind, comp_def, lawWith_map, code_mid, bind_pure_comp]
    · simp only [Tallying.steps, if_neg c, lawWith_pure, PMF.pure_map]
  · rintro j g root _ _ _ _ ⟨st, s₀, W, s, L, S, T⟩
    refine second_code (.root g j root) st s₀ s W L S T ?_
    simp only [Tallying.steps, parties, lawWith_pure, PMF.pure_map]
  · rintro j g E _ _ _ _ ⟨st, s₀, W, s, L, S, T⟩
    refine second_code (.list g j E) st s₀ s W L S T ?_
    simp only [Tallying.steps, lawWith_map, code_mid, PMF.map_comp, comp_def]
end ExactSeeds.Robust.Proof.Box
