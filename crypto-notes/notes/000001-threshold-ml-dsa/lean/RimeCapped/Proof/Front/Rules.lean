import RimeCapped.Proof.Front.Calls
/-! # Rules for whole steps -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β : Type} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {b b' k m N Q : ℕ} {t : St ρ} {ω : Hidden ρ}
  {T T' : Table D} {g : Dig} {e : ℝ≥0∞}

/-! ## Whole steps -/
/-- The relation at the end of a step, at the secrets ω. -/
def After (i : Fin ρ.T) (a : Rho × Mat) (b : ℕ) (ω : Hidden ρ) (r : (α × State ρ) × Table D) (r' : α × St ρ × Table D) : Prop :=
  r.1.1 = r'.1 ∧ r.1.2 = r'.2.1.real ω ∧ Tabs i a b r'.2.1 ω r.2 r'.2.2
theorem Rec.Same.symm {u : Rec ρ} {σ σ' : Secret ρ} (h : u.Same σ σ') : u.Same σ' σ := by
  refine ⟨h.1.symm, h.2.1.symm, fun c => (h.2.2.1 c).symm, fun c => (h.2.2.2.1 c).symm, ?_⟩
  have := h.2.2.2.2
  cases u <;> simp_all
theorem worst_agree {G : State ρ → Table D → ℝ≥0∞} {ω' : Hidden ρ} (h : Agree t ω ω') : worst i a b t T' G ω = worst i a b t T' G ω' := by
  have le {ω ω' : Hidden ρ} (h : Agree t ω ω') : worst i a b t T' G ω ≤ worst i a b t T' G ω' :=
    iSup₂_le fun T c => (c.agree h).2 ▸ le_iSup₂ (f := fun T (_ : Tabs i a b t ω' T T') => G (t.real ω') T) T (c.agree h).1
  exact le_antisymm (le h) (le fun k hk => (h k hk).symm)
theorem matches_null {d : State ρ → Code D (α × State ρ)} {q : PMF (α × St ρ × Table D)} (h : ¬ t.Shape) : Matches i a b b' t T' e d q :=
  fun _ _ _ => (mean_le _ fun _ _ => iSup₂_le fun _ c => (h c.shape).elim).trans zero_le
/-- The general rule. The law eager may read the secrets and change them. -/
theorem matches_of {d : State ρ → Code D (α × State ρ)} {q : PMF (α × St ρ × Table D)} (eager : Hidden ρ → PMF ((α × St ρ × Table D) × Hidden ρ))
    (err : Hidden ρ → ℝ≥0∞)
    (hE : ∀ ω T, Tabs i a b t ω T T' → Below (fun r r' => After i a b' r'.2 r r'.1) (err ω) (d (t.real ω)) T (eager ω))
    (hR : t.Shape → ∀ Φ : α × St ρ × Table D → Hidden ρ → ℝ≥0∞, (∀ r ω ω', Agree r.2.1 ω ω' → Φ r ω = Φ r ω') →
      mean (hidden D a.2 t.count) (fun ω => mean (eager ω) fun r => Φ r.1 r.2) ≤ mean q fun r => mean (hidden D a.2 r.2.1.count) (Φ r))
    (he : mean (hidden D a.2 t.count) err ≤ e) : Matches i a b b' t T' e d q := by
  by_cases hs : t.Shape; swap; · exact matches_null hs
  intro G h1 hn
  let Φ (r : α × St ρ × Table D) := worst i a b' r.2.1 r.2.2 fun s T => G ((r.1, s), T)
  calc _ ≤ mean (hidden D a.2 t.count) fun ω => mean (eager ω) (fun r => Φ r.1 r.2) + err ω :=
        mean_mono _ fun ω _ => iSup₂_le fun T c => hE ω T c G _ h1 hn fun r r' ⟨e1, e2, e3⟩ => by
          obtain ⟨⟨v, s⟩, S⟩ := r
          obtain rfl : v = r'.1.1 := e1
          obtain rfl : s = _ := e2
          exact le_iSup₂ (f := fun T (_ : Tabs i a b' r'.1.2.1 r'.2 T r'.1.2.2) => G ((r'.1.1, r'.1.2.1.real r'.2), T)) S e3
    _ ≤ _ := by rw [mean_add]; exact add_le_add (hR hs Φ fun r _ _ c => worst_agree c) he
/-- A step that reads no secret anew. -/
theorem matches_plain {d : State ρ → Code D (α × State ρ)} {q : PMF (α × St ρ × Table D)} (err : Hidden ρ → ℝ≥0∞)
    (hE : ∀ ω T, Tabs i a b t ω T T' → Below (After i a b' ω) (err ω) (d (t.real ω)) T q) (hc : ∀ r ∈ q.support, r.2.1.count = t.count)
    (he : mean (hidden D a.2 t.count) err ≤ e) : Matches i a b b' t T' e d q :=
  matches_of (fun ω => q.map (·, ω)) err (fun ω T c G Φ h1 hn hr => by rw [mean_map]; exact hE ω T c G _ h1 hn fun r r' => hr r (r', ω))
    (fun _ Φ _ => by simp only [mean_map]; rw [mean_comm]; exact mean_mono _ fun r hr => by rw [hc r hr]) he
/-- A step on a session. -/
theorem matches_take (h : ℕ) (step : State ρ → Session ρ → Step D (β × State ρ)) (step' : ℕ → Rec ρ → PMF (Done D β)) (hb : b ≤ b')
    (h0 : ∀ s, step s .gone = failure) (hc : ∀ r ∈ (take t T' h step').support, r.2.1.count = t.count)
    (H : ∀ k, t.handles[h]? = some k → t.Shape → ∃ (eager : Hidden ρ → PMF (Done D β)) (err : Hidden ρ → ℝ≥0∞),
      (∀ ω T, Tabs i a b t ω T T' → Below (Ends i a b' t k ω) (err ω) (step (t.real ω) ((t.log k).fill (ω k))).run T (eager ω)) ∧
      (∀ Φ : Done D β → Hidden ρ → ℝ≥0∞, Stable Φ → mean (hidden D a.2 t.count) (fun ω => mean (eager ω) (Φ · ω)) ≤
        mean (step' k (t.log k)) fun r => mean (hidden D a.2 t.count) (Φ r)) ∧ mean (hidden D a.2 t.count) err ≤ e) :
    Matches i a b b' t T' e (fun s => s.take D h (step s)) (take t T' h step') := by
  by_cases hs : t.Shape; swap; · exact matches_null hs
  rcases hk : t.handles[h]? with _ | k
  · refine matches_plain (fun _ => 0) (fun ω T c => ?_) hc (by simp)
    obtain ⟨e1, e2⟩ := real_get_none (ω := ω) hk
    simp only [State.take, take, hk, e1, e2, h0, Option.elim_none]
    exact Below.pure (v := (none, _)) ⟨rfl, by simp [St.real, Session.slots, Books.closed], c.mono hb⟩
  obtain ⟨eager, err, hE, hR, he⟩ := H k hk hs
  let F (r : Done D β) : Option β × St ρ × Table D := r.1.elim (none, t.lose k, r.2) fun v => (some v.1, v.2, r.2)
  have hF : take t T' h step' = F <$> step' k (t.log k) := by simp only [take, hk, Option.elim_some]; rfl
  refine matches_of (fun ω => (fun r => (F r, ω)) <$> eager ω) err (fun ω T c => ?_) (fun _ Φ hΦ => ?_) he
  · simp only [State.take, real_get hk]
    refine (hE ω T c).map fun r r' c => ?_
    obtain ⟨_ | v, S'⟩ := r'
    · obtain ⟨r, S⟩ := r
      obtain rfl : r = none := c.1
      refine ⟨rfl, ?_, c.2⟩
      have := real_set (ω := ω) hs hk (t.log k).drop
      simp only [Option.elim_none, slots_fill]
      exact congrArg (fun l => (⟨t.key, t.gid, l, _, t.approved, t.flagged⟩ : State ρ)) this
    · obtain ⟨r, S⟩ := r
      obtain rfl : r = _ := c.1
      exact ⟨rfl, rfl, c.2⟩
  · rw [hF] at hc ⊢
    simp only [mean_map']
    refine (hR (fun r => Φ (F r)) fun v T ω ω' c => hΦ _ ω ω' c).trans (mean_mono _ fun r hr => ?_)
    rw [hc (F r) ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)]
/-- A step that fails at once on both sides. -/
theorem below_fail (h : Tabs i a b t ω T T') (hb : b ≤ b') :
    Below (Ends (β := β) i a b' t k ω) 0 (failure : Step D (β × State ρ)).run T (pure (none, T')) := Below.pure (v := none) ⟨rfl, (h.lose k).mono hb⟩
/-- P holds of each value that p can give. -/
def All (P : α → Prop) (p : PMF α) : Prop := ∀ r ∈ p.support, P r
theorem All.pure {P : α → Prop} {v : α} (h : P v) : All P (pure v) := fun _ hr => by rwa [(PMF.mem_support_pure_iff _ _).1 hr]
theorem All.bind {P : α → Prop} {p : PMF β} {f : β → PMF α} (h : ∀ v, All P (f v)) : All P (p >>= f) := fun r hr =>
  let ⟨v, _, c⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; h v r c
theorem All.map {P : α → Prop} {p : PMF β} {f : β → α} (h : All (fun v => P (f v)) p) : All P (f <$> p) := fun _ hr =>
  let ⟨v, c, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; e ▸ h v c
theorem All.elim {γ : Type} {P : α → Prop} {o : Option γ} {p : PMF α} {f : γ → PMF α} (h : All P p) (h' : ∀ v, All P (f v)) :
    All P (o.elim p f) := by cases o; exacts [h, h' _]
theorem All.ite {P : α → Prop} {c : Prop} {_ : Decidable c} {p p' : PMF α} (h : All P p) (h' : All P p') : All P (if c then p else p') := by split <;> assumption
theorem take_count {h} {step : ℕ → Rec ρ → PMF (Done D β)} (H : ∀ k u, All (fun r => ∀ v, r.1 = some v → v.2.count = t.count) (step k u)) :
    All (fun r => r.2.1.count = t.count) (take t T h step) :=
  .elim (.pure rfl) fun k => .map fun r hr => by
    obtain ⟨_ | v, S⟩ := r
    · rfl
    · exact H k _ _ hr v rfl
theorem answer_count (m : Move ρ) (hm : m ≠ .commit) : ∀ r ∈ (answer D i a x m (t, T)).support, r.2.1.count = t.count := by
  have no {β : Type} {S : Table D} : All (fun r : Done D β => ∀ v, r.1 = some v → v.2.count = t.count) (pure (none, S)) := .pure nofun
  cases m with
  | hash | ask => exact All.map fun _ _ => rfl
  | deal => exact All.pure (by split <;> rfl)
  | name => exact All.pure (by dsimp only; split <;> rfl)
  | commit => exact absurd rfl hm
  | «open» =>
    refine take_count fun k u => ?_
    cases u <;> try exact no
    refine .elim no fun g => .ite (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure ?_) no
    intro _ e; cases e; rfl
  | refine =>
    refine take_count fun k u => ?_
    cases u <;> try exact no
    exact .elim no fun g => .bind fun _ => .elim no fun _ => .elim no fun _ => .bind fun _ => .bind fun _ => .pure fun _ e => by cases e; rfl
  | reveal =>
    refine take_count fun k u => ?_
    cases u <;> try exact no
    refine .elim no fun g => .elim no fun _ => .ite (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure ?_) no
    intro _ e; cases e; rfl
  | sign =>
    refine take_count fun k u => ?_
    cases u <;> try exact no
    refine .elim no fun g => .bind fun _ => .ite (.bind fun _ => .pure ?_) no
    intro _ e; cases e; rfl
  | respond =>
    refine take_count fun k u => ?_
    cases u <;> try exact no
    exact .pure fun v e => by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  | expire => exact All.map (take_count fun _ _ => no)
theorem commit_count : ∀ r ∈ (answer D i a x .commit (t, T)).support, r.2.1.count ≤ t.count + 1 := by
  refine All.ite (P := fun r : _ × St ρ × Table D => r.2.1.count ≤ t.count + 1)
    (.map (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure ?_)) (.pure (Nat.le_succ _))
  dsimp only; split <;> rfl
end RimeCapped.Mid
