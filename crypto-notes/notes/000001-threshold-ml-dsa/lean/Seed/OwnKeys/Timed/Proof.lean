import Seed.OwnKeys.Timed.Statement
import Seed.OwnKeys.Proof.Late
import Seed.OwnKeys.Proof.Hidden
import Common.Laws
/-! The game on votes follows the reduction's run until the view has a certificate, and from then on nothing counts. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys.Timed
open Classical Common Finset Late
variable {N : ℕ} {Q Ω F V W L Lb Sd EK DK C : Type} {R : Q → Type}

theorem ruled_anti {T : ℕ} {A B : Finset (Fin N)} (h : B ⊆ A) : ∀ log : List (Vote N), Ruled T A log → Ruled T B log
  | [], _ => trivial
  | _ :: log, hr => ⟨ruled_anti h log hr.1, fun hv => hr.2 (h hv)⟩

/-- What the proof needs of a game under the votes: on states that keep I, the rules step and inner agree on the moves
that are passed on, the others change nothing and get the answer of own, and at most f parties are corrupt. -/
structure Agree (f : ℕ) (step inner : Q → State N W Lb EK → State N W Lb EK)
    (own : (c : Q) → State N W Lb EK → Option (R c)) (answer : State N W Lb EK → (c : Q) → R c)
    (I : State N W Lb EK → Prop) : Prop where
  passed : ∀ c s, I s → own c s = none → step c s = inner c s
  kept : ∀ c s a, I s → own c s = some a → step c s = s ∧ answer s c = a
  keeps : ∀ c s, I s → I (step c s) ∧ s.opened ⊆ (step c s).opened
  few : ∀ s, I s → #s.opened ≤ f

section
variable (T f u : ℕ) (step inner : Q → State N W Lb EK → State N W Lb EK) (own : (c : Q) → State N W Lb EK → Option (R c))
  (answer : State N W Lb EK → (c : Q) → R c) (release : Fin N → W)
def host (c : Call N Q) (s : State N W Lb EK × List (Vote N)) : Prog Q R (c.Reply R W × State N W Lb EK × List (Vote N)) :=
  match c with
  | .play c => (own c s.1).elim ((fun a => (a, inner c s.1, s.2)) <$> call c) fun a => pure (a, s)
  | .vote v => pure (none, s.1, if v.party ∈ s.1.opened ∨ Obeys T s.2 v then v :: s.2 else s.2)
abbrev below (c : Q) (s : State N W Lb EK) : PMF (R c × State N W Lb EK) := .pure (answer (inner c s) c, inner c s)

theorem real_over (p : Prog (Call N Q) (Call.Reply R W) Bool) : ∀ s, Certified T s.2 u →
    (lawWith (fun c s => .pure (move (Obeys T) u step answer release c s)) p s).map
      (fun r => (r.1 = true ∧ ¬ Certified T r.2.2 u)) = .pure False := by
  induction p with
  | ret a => intro s h; simp [lawWith, PMF.pure_map, h]
  | draw d g ih => intro s h; simp only [lawWith, PMF.map_bind, ih _ s h, PMF.bind_const]
  | ask c g ih =>
    intro s h
    simp only [lawWith, PMF.pure_bind]
    refine ih _ _ ?_
    cases c with
    | play c => exact h
    | vote v => simp only [move]; split_ifs; exacts [h.cons _, h.cons _, h.cons _, h]
theorem host_over (p : Prog (Call N Q) (Call.Reply R W) Bool) : ∀ s t, Certified T s.2 u →
    (lawWith (below inner answer) (p.serve (host T inner own) s) t).map
      (fun r => (r.1.1 = true ∧ ¬ Certified T r.1.2.2 u)) = .pure False := by
  induction p with
  | ret a => intro s t h; simp [Prog.serve, lawWith, PMF.pure_map, h]
  | draw d g ih => intro s t h; simp only [Prog.serve, lawWith, PMF.map_bind, ih _ s t h, PMF.bind_const]
  | ask c g ih =>
    intro s t h
    cases c with
    | play c =>
      cases e : own c s.1 with
      | none =>
        have : host T inner own (.play c) s = .ask c fun a => .ret (a, inner c s.1, s.2) := by simp only [host, e]; rfl
        simp only [Prog.serve, this, Prog.bind, lawWith, PMF.pure_bind]
        exact ih _ _ _ h
      | some a =>
        have : host T inner own (.play c) s = .ret (a, s) := by simp only [host, e]; rfl
        simp only [Prog.serve, this, Prog.bind]
        exact ih _ _ _ h
    | vote v =>
      refine ih none (s.1, if v.party ∈ s.1.opened ∨ Obeys T s.2 v then v :: s.2 else s.2) t ?_
      dsimp only; split_ifs; exacts [h.cons _, h]

variable {T f step inner own answer}
theorem follows {I : State N W Lb EK → Prop} (hT : f < T) (ag : Agree f step inner own answer I)
    (p : Prog (Call N Q) (Call.Reply R W) Bool) : ∀ s, I s.1 → Ruled T s.1.openedᶜ s.2 →
    (lawWith (fun c s => .pure (move (Obeys T) u step answer release c s)) p s).map
        (fun r => (r.1 = true ∧ ¬ Certified T r.2.2 u)) =
      (lawWith (below inner answer) (p.serve (host T inner own) s) s.1).map
        (fun r => (r.1.1 = true ∧ ¬ Certified T r.1.2.2 u)) := by
  induction p with
  | ret a => intro s _ _; simp [Prog.serve, lawWith, PMF.pure_map]
  | draw d g ih => intro s h h'; simp only [Prog.serve, lawWith, PMF.map_bind, ih _ s h h']
  | ask c g ih =>
    intro s h h'
    by_cases hc : Certified T s.2 u
    · rw [real_over T u step answer release _ s hc, host_over T u inner own answer _ s _ hc]
    cases c with
    | play c =>
      cases e : own c s.1 with
      | none =>
        have : host T inner own (.play c) s = .ask c fun a => .ret (a, inner c s.1, s.2) := by simp only [host, e]; rfl
        have e' := ag.passed c s.1 h e
        simp only [Prog.serve, this, Prog.bind, lawWith, PMF.pure_bind, move, ← e']
        exact ih _ (step c s.1, s.2) (ag.keeps c s.1 h).1 (ruled_anti (compl_subset_compl.2 (ag.keeps c s.1 h).2) _ h')
      | some a =>
        have : host T inner own (.play c) s = .ret (a, s) := by simp only [host, e]; rfl
        obtain ⟨e1, e2⟩ := ag.kept c s.1 a h e
        simp only [Prog.serve, this, Prog.bind, lawWith, PMF.pure_bind, move, e1, e2]
        exact ih _ s h h'
    | vote v =>
      have hh : host T inner own (.vote v) s =
          .ret (none, s.1, if v.party ∈ s.1.opened ∨ Obeys T s.2 v then v :: s.2 else s.2) := rfl
      simp only [Prog.serve, hh, Prog.bind, lawWith, PMF.pure_bind, move]
      by_cases h1 : v.party ∈ s.1.opened
      · simp only [h1, true_or, if_true]
        exact ih none (s.1, v :: s.2) h ⟨h', fun hv => absurd h1 (mem_compl.1 hv)⟩
      by_cases h2 : Obeys T s.2 v
      · have hr : Ruled T s.1.openedᶜ (v :: s.2) := ⟨h', fun _ => h2⟩
        have h3 : ¬ v.Carries u := fun h3 =>
          hc (certified_of_carries (by simpa using ag.few _ h) hT hr (mem_compl.2 h1) h3)
        simp only [h1, h2, h3, or_true, if_true, if_false]
        exact ih none (s.1, v :: s.2) h hr
      · simp only [h1, h2, or_self, if_false]
        exact ih none s h h'
end

/-- The game on votes is the game below, played by the reduction. -/
theorem closed_eq [Fintype Ω] [Nonempty Ω] {T f : ℕ} (u : ℕ) {step inner : Q → State N W Lb EK → State N W Lb EK}
    {own : (c : Q) → State N W Lb EK → Option (R c)} {answer : Ω → State N W Lb EK → (c : Q) → R c}
    (release : Ω → Fin N → W) {I : State N W Lb EK → Prop} (hT : f < T) (h0 : I {})
    (ag : ∀ ω, Agree f step inner own (answer ω) I) (𝒜 : Prog (Call N Q) (Call.Reply R W) Bool) :
    closed (Obeys T) T u step answer release 𝒜 =
      chance (fun ω c s => (answer ω (inner c s) c, inner c s)) {} (reduction T u inner own 𝒜) fun b _ _ => b := by
  unfold closed chance
  congr 3
  funext ω
  refine (follows u (release ω) hT (ag ω) 𝒜 ({}, []) h0 trivial).trans ?_
  show _ = (lawWith _ (_ <$> 𝒜.serve (host T inner own) ({}, [])) _).map _
  rw [lawWith_map, PMF.map_comp]
  congr 1
  funext r
  simp

theorem calls_mono {α : Type} {p : Q → Bool} : ∀ (P : Prog Q R α) {m n : ℕ}, P.Calls p m → m ≤ n → P.Calls p n
  | .ret _, _, _, _, _ => trivial
  | .draw _ g, _, _, h, e => fun b => calls_mono (g b) (h b) e
  | .ask _ g, _, _, h, e => ⟨h.1.trans e, fun r => calls_mono (g r) (h.2 r) (by omega)⟩
theorem calls_map {α γ : Type} {p : Q → Bool} (φ : α → γ) : ∀ (P : Prog Q R α) {m : ℕ}, P.Calls p m → (φ <$> P).Calls p m
  | .ret _, _, _ => trivial
  | .draw _ g, _, h => fun b => calls_map φ (g b) (h b)
  | .ask _ g, _, h => ⟨h.1, fun r => calls_map φ (g r) (h.2 r)⟩
theorem calls_serve {T : ℕ} {inner : Q → State N W Lb EK → State N W Lb EK} {own : (c : Q) → State N W Lb EK → Option (R c)}
    {p : Q → Bool} : ∀ (P : Prog (Call N Q) (Call.Reply R W) Bool) (s) (m : ℕ),
      P.Calls (Call.marked p) m → (P.serve (host T inner own) s).Calls p m
  | .ret _, _, _, _ => trivial
  | .draw _ g, s, m, h => fun b => calls_serve (g b) s m (h b)
  | .ask (.vote _) g, _, m, h => calls_serve (g none) _ m (h.2 none)
  | .ask (.play c) g, s, m, h => by
    cases e : own c s.1 with
    | none =>
      have : host T inner own (.play c) s = .ask c fun a => .ret (a, inner c s.1, s.2) := by simp only [host, e]; rfl
      simp only [Prog.serve, this, Prog.bind]
      exact ⟨h.1, fun a => calls_serve (g a) _ _ (h.2 a)⟩
    | some a =>
      have : host T inner own (.play c) s = .ret (a, s) := by simp only [host, e]; rfl
      simp only [Prog.serve, this, Prog.bind]
      exact calls_mono _ (calls_serve (g a) s _ (h.2 a)) (Nat.sub_le _ _)
theorem calls_reduction {T u : ℕ} {inner : Q → State N W Lb EK → State N W Lb EK}
    {own : (c : Q) → State N W Lb EK → Option (R c)} {p : Q → Bool} (𝒜 : Prog (Call N Q) (Call.Reply R W) Bool) {q : ℕ}
    (h : 𝒜.Calls (Call.marked p) q) : (reduction T u inner own 𝒜).Calls p q :=
  calls_map _ _ (calls_serve 𝒜 _ q h)

/-! ## The model's game -/
/-- At most f parties are corrupt, and the threshold lies above f. -/
def Inv (f : ℕ) (s : State N W Lb EK) : Prop := #s.opened ≤ f ∧ ∀ y ∈ s.table, f < y.2
theorem few_of {f t : ℕ} {A : Finset (Fin N)} (tb : Fin N → Entry W EK) (h : #A ≤ f) (ht : f < t) : Few A tb t :=
  ((card_filter_le _ _).trans h).trans_lt ht
theorem step_passed {f : ℕ} (c : OwnKeys.Call N V W L Lb EK C) (s : State N W Lb EK) (h : Inv f s)
    (e : refused (Sd := Sd) f c s = none) : step f c s = c.step s := by
  cases c with
  | corrupt j =>
    have hj : #(insert j s.opened) ≤ f := by by_contra hj; simp [refused, hj] at e
    simp only [step, OwnKeys.Call.step]
    rw [if_pos hj, if_pos fun y hy => few_of _ hj (h.2 y hy)]
  | fix tb t =>
    have ht : f < t := by by_contra ht; simp [refused, ht] at e
    simp only [step, OwnKeys.Call.step, ht, few_of tb h.1 ht, true_and]
  | _ => rfl
theorem step_keeps {f : ℕ} (c : OwnKeys.Call N V W L Lb EK C) (s : State N W Lb EK) (h : Inv f s) :
    Inv f (step f c s) ∧ s.opened ⊆ (step f c s).opened := by
  cases c with
  | corrupt j => simp only [step]; split_ifs with hj; exacts [⟨⟨hj, h.2⟩, subset_insert _ _⟩, ⟨h, Subset.refl _⟩]
  | fix tb t =>
    simp only [step]; split_ifs with ht
    exacts [⟨⟨h.1, by rintro _ ⟨⟩; exact ht.1⟩, Subset.refl _⟩, ⟨h, Subset.refl _⟩]
  | keys a => simp only [step, OwnKeys.Call.step]; split_ifs <;> exact ⟨h, Subset.refl _⟩
  | challenge l a b => simp only [step, OwnKeys.Call.step]; split_ifs <;> exact ⟨h, Subset.refl _⟩
  | _ => exact ⟨h, Subset.refl _⟩
theorem not_opened {f : ℕ} {j : Fin N} {s : State N W Lb EK} (h : Inv f s) (hj : ¬ #(insert j s.opened) ≤ f) :
    j ∉ s.opened := fun hm => hj (by rw [insert_eq_of_mem hm]; exact h.1)

variable [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]
theorem agree (f : ℕ) (β : Bool) (r : Fin N → W) (σ : V) (H : Hashes N V W L Lb Sd C) :
    Agree f (step f) OwnKeys.Call.step (refused f) (answer x k β r σ H) (Inv f) where
  passed c s h e := step_passed c s h e
  keeps c s h := step_keeps c s h
  few _ h := h.1
  kept c s a h e := by
    cases c with
    | corrupt j =>
      have hj : ¬ #(insert j s.opened) ≤ f := fun hj => by simp [refused, hj] at e
      obtain rfl : none = a := by simpa [refused, hj] using e
      exact ⟨if_neg hj, if_neg (not_opened h hj)⟩
    | fix tb t =>
      have ht : ¬ f < t := fun ht => by simp [refused, ht] at e
      exact ⟨if_neg fun h => ht h.1, rfl⟩
    | _ => cases e

theorem guess_eq {T f : ℕ} (u : ℕ) (hT : f < T) (𝒜 : Adversary N V W L Lb Sd EK C) (β : Bool) :
    guess x k (Obeys T) T f u 𝒜 β = OwnKeys.guess x k (reduction T u OwnKeys.Call.step (refused f) 𝒜) β := by
  unfold guess OwnKeys.guess
  exact closed_eq (Ω := (Fin N → W) × V × Hashes N V W L Lb Sd C) (step := step f) (inner := OwnKeys.Call.step)
    (own := refused f) (answer := fun d => answer x k β d.1 d.2.1 d.2.2) u (fun d => d.1) (I := Inv f) hT
    ⟨Nat.zero_le _, by rintro _ ⟨⟩⟩ (fun d => agree x k f β d.1 d.2.1 d.2.2) 𝒜
theorem hiddenUntil : HiddenUntil (N := N) (V := V) (L := L) (Lb := Lb) x k := by
  intro hx T f u hT 𝒜 q hq
  dsimp only
  rw [guess_eq x k u hT, guess_eq x k u hT]
  exact OwnKeys.hidden x k hx _ q (calls_reduction 𝒜 (by convert hq using 3))
end Seed.OwnKeys.Timed
