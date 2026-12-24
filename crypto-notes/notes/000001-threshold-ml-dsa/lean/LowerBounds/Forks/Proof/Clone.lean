import LowerBounds.Forks.Statement.Clone
import LowerBounds.Copies.Proof.Nonce
/-! # Proof that rejoining admits clones

The attack runs two schedules of single processes side by side. The two sides share no process and no message, so each
sees its own run. -/
noncomputable section
namespace LowerBounds.Forks.Clone.Proof
open Classical Finset Function MeasureTheory
open scoped ENNReal

variable {P X : Type} {D : Design P}

theorem run_append (owner : X → P) (a b : List (Event D X)) (tape : ℕ → D.Coin) (c : Cfg D X) :
    run owner (a ++ b) tape c = run owner b (fun i => tape (a.length + i)) (run owner a tape c) := by
  induction a generalizing tape c with
  | nil => simp [run]
  | cons e a ih =>
    simp only [List.cons_append, run, ih, List.length_cons]
    congr 1; funext i; congr 1; omega

/-- One side of the doubled run mirrors a run of single processes. -/
structure Mirrors (S : Finset P) (φ : P → P × Bool) (pre : Log D) (c : Cfg D P) (c' : Cfg D (P × Bool)) : Prop where
  state : ∀ p ∈ S, c'.state (φ p) = c.state p
  queue : ∀ d, (c'.queue d).filter (fun m => decide (Mine S φ m.1)) = (c.queue d).map fun m => (φ m.1, m.2)
  log : c'.log = pre ++ c.log

theorem mirrors_act {S : Finset P} {φ : P → P × Bool} (hφ : ∀ p, (φ p).1 = p) {pre : Log D} {c : Cfg D P}
    {c' : Cfg D (P × Bool)} (h : Mirrors S φ pre c c') (e : Event D P) (he : e.who ∈ S) (coin : D.Coin) :
    Mirrors S φ pre (act id c e coin) (act Prod.fst c' (lift S φ e) coin) := by
  have inbox : (((c'.queue e.who).filter fun m => (lift S φ e).pick m.1).map fun m => (m.1.1, m.2)) =
      ((c.queue e.who).filter fun m => e.pick m.1).map fun m => (m.1, m.2) := by
    have : ((c'.queue e.who).filter fun m => (lift S φ e).pick m.1) =
        ((c'.queue e.who).filter fun m => decide (Mine S φ m.1)).filter fun m => e.pick m.1.1 := by
      rw [List.filter_filter]; exact List.filter_congr fun m _ => by simp [lift, Bool.and_comm]
    rw [this, h.queue, List.filter_map, List.map_map]
    simp [Function.comp_def, hφ]
  have who : (lift S φ e).who = φ e.who := rfl
  have hm : Mine S φ (φ e.who) := ⟨by rw [hφ], by rwa [hφ]⟩
  refine ⟨fun p hp => ?_, fun d => ?_, ?_⟩
  · simp only [act, who, hφ, inbox, h.state _ he, id]
    by_cases hp' : p = e.who
    · subst hp'; simp [lift]
    · have : φ p ≠ φ e.who := fun q => hp' (by rw [← hφ p, q, hφ])
      simp [Function.update, this, hp', h.state p hp]
  · simp only [act, who, hφ, inbox, h.state _ he, id, List.filter_append, List.map_append]
    congr 1
    · have : (((c'.queue d).filter fun m => !(d = e.who && (lift S φ e).pick m.1)).filter
            fun m => decide (Mine S φ m.1)) =
          ((c'.queue d).filter fun m => decide (Mine S φ m.1)).filter fun m => !(d = e.who && e.pick m.1.1) := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun m _ => by by_cases Mine S φ m.1 <;> simp [lift, *]
      rw [this, h.queue, List.filter_map]
      simp [Function.comp_def, hφ]
    · rw [List.filter_eq_self.2, List.map_map]
      · rfl
      · intro m hm'
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm'
        simpa using hm
  · simp only [act, who, hφ, inbox, h.state _ he, id, h.log, List.append_assoc]
    rfl

theorem mirrors_run {S : Finset P} {φ : P → P × Bool} (hφ : ∀ p, (φ p).1 = p) {pre : Log D} (es : List (Event D P))
    (he : ∀ e ∈ es, e.who ∈ S) (tape : ℕ → D.Coin) {c : Cfg D P} {c' : Cfg D (P × Bool)} (h : Mirrors S φ pre c c') :
    Mirrors S φ pre (run id es tape c) (run Prod.fst (es.map (lift S φ)) tape c') := by
  induction es generalizing tape c c' with
  | nil => exact h
  | cons e es ih =>
    exact ih (fun e' h' => he e' (List.mem_cons_of_mem _ h')) _ (mirrors_act hφ h e (he e List.mem_cons_self) _)

/-- Processes that take no step keep their states, and no message of theirs waits. -/
theorem frame (owner : X → P) (T : X → Prop) (es : List (Event D X)) (he : ∀ e ∈ es, ¬ T e.who) (tape : ℕ → D.Coin)
    (c : Cfg D X) (hq : ∀ d, ∀ m ∈ c.queue d, ¬ T m.1) :
    (∀ x, T x → (run owner es tape c).state x = c.state x) ∧ ∀ d, ∀ m ∈ (run owner es tape c).queue d, ¬ T m.1 := by
  induction es generalizing tape c with
  | nil => exact ⟨fun _ _ => rfl, hq⟩
  | cons e es ih =>
    have h0 := he e List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun e' h' => he e' (List.mem_cons_of_mem _ h')) (fun n => tape (n + 1))
      (act owner c e (tape 0)) fun d m hm => by
        rcases List.mem_append.1 hm with hm | hm
        · exact hq d m (List.mem_of_mem_filter hm)
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm; exact h0
    refine ⟨fun x hx => (h1 x hx).trans ?_, h2⟩
    have : x ≠ e.who := fun q => h0 (q ▸ hx)
    simp [act, Function.update, this]

theorem sides {C : Finset P} {j : P} {S S' : Finset P} (hS : ∀ p ∈ S, p ∈ S' → p ∈ insert j C) {p q : P} (hp : p ∈ S)
    (hq : q ∈ S') : proc C j false p ≠ proc C j true q := fun h => by
  obtain rfl : p = q := congrArg Prod.fst h
  have := congrArg Prod.snd h
  simp only [proc, Bool.false_and, Bool.true_and, hS p hp hq, decide_true] at this
  exact Bool.false_ne_true this

/-- The log of the attack is the log of the left run followed by the log of the right run. -/
theorem attack_log {C : Finset P} {j : P} {S S' : Finset P} (hS : ∀ p ∈ S, p ∈ S' → p ∈ insert j C)
    {es es' : List (Event D P)} (he : ∀ e ∈ es, e.who ∈ S) (he' : ∀ e ∈ es', e.who ∈ S') (s : P → D.State)
    (tape : ℕ → D.Coin) :
    (run Prod.fst (attack C j S S' es es') tape (doubled s j)).log =
      (run id es tape (single s j false)).log ++
        (run id es' (fun i => tape (es.length + i)) (single s j true)).log := by
  have m1 := mirrors_run (S := S) (φ := proc C j false) (fun _ => rfl) (pre := []) es he tape
    (c := single s j false) (c' := doubled s j) ⟨fun p _ => by simp [doubled, single, proc], fun _ => rfl, rfl⟩
  have f := frame Prod.fst (Mine S' (proc C j true)) (es.map (lift S (proc C j false))) (fun e h hm => by
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h
    exact sides hS (he e0 h0) hm.2 hm.1) tape (doubled s j) fun _ _ h => absurd h List.not_mem_nil
  have m2 := mirrors_run (S := S') (φ := proc C j true) (fun _ => rfl) (pre := (run id es tape (single s j false)).log)
    es' he' (fun i => tape (es.length + i)) (c := single s j true)
    (c' := run Prod.fst (es.map (lift S (proc C j false))) tape (doubled s j))
    ⟨fun p hp => (f.1 _ ⟨rfl, hp⟩).trans (by by_cases h : p = j <;> simp [doubled, single, proc, h]),
      fun d => List.filter_eq_nil_iff.2 fun m hm => by simpa using f.2 d m hm,
      by rw [m1.log]; simp [single]⟩
  rw [attack, run_append, List.length_map, m2.log]

theorem attack_legal {C : Finset P} {j : P} {S S' : Finset P} (hS : ∀ p ∈ S, p ∈ S' → p ∈ insert j C)
    {es es' : List (Event D P)} {b b' : Bool} {t t' : ℕ} (he : Within S b t es) (he' : Within S' b' t' es') :
    Legal C j (attack C j S S' es es') := by
  refine ⟨fun e h hw => ?_, List.pairwise_append.2 ⟨?_, ?_, fun e h e' h' hw => ?_⟩⟩
  · rcases List.mem_append.1 h with h | h <;> obtain ⟨e0, _, rfl⟩ := List.mem_map.1 h
    · simp [lift, proc] at hw
    · simpa [lift, proc, or_comm] using hw
  · refine List.pairwise_map.2 (he.2.imp_of_mem fun ha hb hc _ => ⟨?_, hc⟩)
    exact (he.1 _ ha).2.1.trans (he.1 _ hb).2.1.symm
  · refine List.pairwise_map.2 (he'.2.imp_of_mem fun ha hb hc _ => ⟨?_, hc⟩)
    exact (he'.1 _ ha).2.1.trans (he'.1 _ hb).2.1.symm
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h
    obtain ⟨e1, h1, rfl⟩ := List.mem_map.1 h'
    exact absurd hw (sides hS (he.1 _ h0).1 (he'.1 _ h1).1)

theorem attack_restores {C : Finset P} {j : P} {S S' : Finset P} {es es' : List (Event D P)} {b b' : Bool} {t t' : ℕ}
    (he : Within S b t es) (he' : Within S' b' t' es') (ht : ∀ e ∈ es, e.clock ≤ t') :
    Restores j (attack C j S S' es es') := by
  refine List.pairwise_append.2 ⟨?_, ?_, fun e h e' h' => ?_⟩
  · exact List.pairwise_map.2 (he.2.imp fun hc => ⟨hc, fun h => by simpa [lift, proc] using h.1⟩)
  · refine List.pairwise_map.2 (he'.2.imp fun {x y} hc => ⟨hc, fun h => ?_⟩)
    have := h.2
    simp only [lift, proc, Prod.mk.injEq] at this
    simp [this.1] at this
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h
    obtain ⟨e1, h1, rfl⟩ := List.mem_map.1 h'
    exact ⟨(ht _ h0).trans (he'.1 _ h1).2.2, fun h => by simpa [lift, proc] using h.1⟩

/-- Two sets of `N - k` parties that meet in `C` and `j` alone. -/
theorem exists_sides [Fintype P] {C : Finset P} {j : P} {k : ℕ} (hj : j ∉ C) (hN : Fintype.card P ≤ 2 * k + #C + 1) :
    ∃ S S' : Finset P, insert j C ⊆ S ∧ insert j C ⊆ S' ∧ Fintype.card P ≤ #S + k ∧ Fintype.card P ≤ #S' + k ∧
      ∀ p ∈ S, p ∈ S' → p ∈ insert j C := by
  have hc : #((insert j C)ᶜ) = Fintype.card P - (#C + 1) := by rw [card_compl, card_insert_of_notMem hj]
  obtain ⟨L, hL, cL⟩ := exists_subset_card_eq (s := (insert j C)ᶜ) (n := min k #((insert j C)ᶜ)) (min_le_right _ _)
  have hR : #((insert j C)ᶜ \ L) = #((insert j C)ᶜ) - #L := card_sdiff_of_subset hL
  refine ⟨((insert j C)ᶜ \ L)ᶜ, Lᶜ, fun p hp => ?_, fun p hp => ?_, ?_, ?_, fun p hp hp' => ?_⟩
  · exact mem_compl.2 fun h => mem_compl.1 (mem_sdiff.1 h).1 hp
  · exact mem_compl.2 fun h => mem_compl.1 (hL h) hp
  · rw [card_compl]; omega
  · rw [card_compl]; omega
  · by_contra hn
    exact mem_compl.1 hp (mem_sdiff.2 ⟨mem_compl.2 hn, mem_compl.1 hp'⟩)

theorem twoSides : Sides := by
  intro P _ C j k hj hN
  obtain ⟨S, S', h1, h2, c1, c2, hS⟩ := exists_sides hj hN
  exact ⟨S, S', (subset_inter h1 h2).antisymm' fun p hp => hS p (mem_inter.1 hp).1 (mem_inter.1 hp).2, c1, c2⟩

theorem clone : Claim := by
  intro P D C j S S' es es' t t' s tape hS w w'
  have hS' : ∀ p ∈ S, p ∈ S' → p ∈ insert j C := fun p h h' => hS (mem_inter.2 ⟨h, h'⟩)
  exact ⟨attack_legal hS' w w', attack_restores w w',
    attack_log hS' (fun e h => (w.1 e h).1) (fun e h => (w'.1 e h).1) s tape⟩

theorem run_congr (owner : X → P) (es : List (Event D X)) {tape tape' : ℕ → D.Coin}
    (h : ∀ i < es.length, tape i = tape' i) (c : Cfg D X) : run owner es tape c = run owner es tape' c := by
  induction es generalizing tape tape' c with
  | nil => rfl
  | cons e es ih =>
    rw [run, run, h 0 (by simp)]
    exact ih (fun i hi => h _ (by simpa using hi)) _

theorem key : Key := by
  intro P D Ω ι n W C j S S' ω hS w w' ⟨c1, c2, c3⟩ h0 h1
  have hS' : ∀ p ∈ S, p ∈ S' → p ∈ insert j C := fun p h h' => hS (mem_inter.2 ⟨h, h'⟩)
  simp only [World.Finds, World.candidates]
  rw [attack_log hS' (fun e h => (w.1 e h).1) (fun e h => (w'.1 e h).1),
    attack_log (es' := []) hS' (fun e h => (w.1 e h).1) (fun _ h => absurd h List.not_mem_nil),
    run_congr id _ (tape' := W.tape ω false) fun i hi => if_pos hi]
  simp only [World.Spends, view, run, single, List.append_nil, List.filter_append, List.drop_left, add_lt_iff_neg_left,
    not_lt_zero, if_false, Nat.add_sub_cancel_left] at h0 h1 ⊢
  exact List.mem_flatMap.2 ⟨_, h0, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, by simp⟩,
    LowerBounds.Copies.nonceShort _ _ _ _ _ c1 (c2 _) (c2 _) c3⟩⟩

theorem rejoin : Rejoin := by
  intro P _ D Ω ι n W C j k _ μ δ hj hN h
  obtain ⟨S, S', e, c1, c2⟩ := twoSides P C j k hj hN
  obtain ⟨w, p⟩ := h S (e ▸ inter_subset_left) c1 false
  obtain ⟨w', p'⟩ := h S' (e ▸ inter_subset_right) c2 true
  refine ⟨S, S', e, fun ω => attack_legal (fun q h h' => e ▸ mem_inter.2 ⟨h, h'⟩) (w ω) (w' ω),
    le_trans (measure_mono fun ω hω => ?_)
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl p)) p'))⟩
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  exact hω (key P D Ω ι n W C j S S' ω e.le (w ω) (w' ω) hn.1.1 hn.1.2 hn.2)

end LowerBounds.Forks.Clone.Proof
