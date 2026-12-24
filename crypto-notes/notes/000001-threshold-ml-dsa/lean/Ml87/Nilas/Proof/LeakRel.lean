import Ml87.Nilas.Proof.LeakRuns
import Ml87.Nilas.Proof.LeakCopies
-- A copy of `Nilas.Proof.LeakRel` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # `spread` plays the game with Leak inside the game with no Leak -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
open scoped ENNReal

/-- A simulation by a relation, until a state from which the left side gains nothing. -/
theorem related {Q α σ τ : Type} {R : Q → Type} {h₁ : (x : Q) → σ → PMF (R x × σ)} {h₂ : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (Bad : σ → Prop)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r s', Bad s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → mean (h₁ x s) F ≤ mean (h₂ x t) F')
    (stay : ∀ x s, Bad s → ∀ r ∈ (h₁ x s).support, Bad r.2) {F₁ : α × σ → ℝ≥0∞} {F₂ : α × τ → ℝ≥0∞}
    (last : ∀ a s t, Rel s t → F₁ (a, s) ≤ F₂ (a, t)) (none : ∀ a s, Bad s → F₁ (a, s) = 0) (p : Prog Q R α) {s : σ} {t : τ}
    (ht : Rel s t) : mean (lawWith h₁ p s) F₁ ≤ mean (lawWith h₂ p t) F₂ := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using last a s t ht
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s t _ _ ht (fun r s' b => le_antisymm (mean_le _ fun y hy =>
      (none y.1 y.2 (lawWith_inv stay _ b y hy)).le) zero_le) fun r s' t' h => ih r h

theorem copies_get {α : Type} (K : List α) {p : ℕ} (hp : p < K.length) : ∀ U k, k ≤ U → (copies U K)[K.length * k + p]? = K[p]?
  | U, 0, _ => by simp [copies, List.replicate_succ, List.getElem?_append_left hp]
  | U + 1, k + 1, h => by
    have := copies_get K hp U k (by omega)
    unfold copies at this ⊢
    rw [List.replicate_succ, List.flatten_cons, List.getElem?_append_right (by rw [Nat.mul_succ]; omega), ← this]
    congr 1; rw [Nat.mul_succ]; omega

variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat) {α : Type}
/-- The number below of run `ℓ` of party `p`. -/
abbrev number (n ℓ p : ℕ) : ℕ := n * (ℓ + 1) + p
theorem number_inj {n ℓ ℓ' p p' : ℕ} (h : p < n) (h' : p' < n) (e : number n ℓ p = number n ℓ' p') : ℓ = ℓ' ∧ p = p' := by
  have e1 := congrArg (· % n) e
  simp only [number, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at e1
  subst e1
  exact ⟨by have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (Nat.add_right_cancel e); omega, rfl⟩

theorem law_points (K) (q : Code I.PK P.b α) (t : State P I) :
    lawWith (answers γ a K) (q.via fun y => call (Move.point y)) t = (fixed γ q).map (·, t) := by
  induction q with
  | ret x => show PMF.pure _ = (PMF.pure x).map _; rw [PMF.pure_map]
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind _ _).trans (ih _)
theorem law_onKept (K) (x : Move P I) (s : Kept P I) (t : State P I) : lawWith (answers γ a K) (onKept P I a x s) t =
    (answers γ a s.1.keys x s.1).map fun r => ((r.1, r.2, s.2), t) := by
  rw [onKept, lawWith_map, law_points, PMF.map_comp]; rfl

/-- The state of the game with Leak, what `spread` keeps, and the state below. -/
structure Rel (K : List (I.PK × I.SK)) (U : ℕ) (g : Seen P I) (s : Kept P I) (t : State P I) : Prop where
  (keys : g.1.keys = K) (kept : s.1.keys = K) (below : t.keys = copies U K) (corrupt : s.1.corrupt = g.1.corrupt)
  (next : s.1.next = g.1.next) (next' : t.next = g.1.next) (le : g.1.next ≤ U)
  (numbered : ∀ ℓ r, g.1.runs ℓ = some r → ℓ < g.1.next ∧ r.p < K.length)
  (taken : ∀ ℓ r, s.1.runs ℓ = some r → g.1.runs ℓ = some r ∧ (ℓ ∈ g.2 ∨ r.p ∈ g.1.corrupt))
  (absent : ∀ ℓ, g.1.runs ℓ = none → t.runs ℓ = none)
  (free : ∀ ℓ r, s.1.runs ℓ = none → g.1.runs ℓ = some r → r.p ∉ g.1.corrupt ∧ (ℓ, r.p) ∈ s.2 ∧
    t.runs ℓ = some (renumber (number K.length ℓ r.p) r) ∧ number K.length ℓ r.p ∉ t.corrupt)
  (listed : ∀ e ∈ s.2, s.1.runs e.1 = none ∧ ∃ r, g.1.runs e.1 = some r ∧ r.p = e.2)
  (own : ∀ ℓ r, t.runs ℓ = some r → ∃ p < K.length, r.p = number K.length ℓ p)
  (low : ∀ j ∈ t.corrupt, j < K.length * (g.1.next + 1))
  (log : ∀ ℓ p v m, p < K.length → t.log.count (number K.length ℓ p, v, m) ≤ g.1.log.count (p, v, m))

variable {K : List (I.PK × I.SK)} {U : ℕ} {g : Seen P I} {s : Kept P I} {t : State P I}
theorem count_more {β : Type} [BEq β] (l l' : List β) (x : β) : l.count x ≤ (l' ++ l).count x := by
  rw [List.count_append]; omega
theorem count_new {n ℓ ℓ' p p' : ℕ} (h : p < n) (h' : p' < n) (new : List (Vouch × Bytes)) (v m) :
    (new.map (number n ℓ p, ·)).count (number n ℓ' p', v, m) ≤ (new.map (p, ·)).count (p', v, m) := by
  induction new with
  | nil => exact le_rfl
  | cons e l ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, Prod.mk.injEq]
    split_ifs with c c'
    · omega
    · exact (c' ⟨(number_inj h h' c.1).2, c.2⟩).elim
    · omega
    · omega
/-- A step of a run that was taken over. -/
theorem Rel.step_taken (h : Rel K U g s t) {ℓ r r'} (e : s.1.runs ℓ = some r) (hp : r'.p = r.p) (new) :
    Rel K U (stepped g.1 ℓ r.p r' new, g.2) (stepped s.1 ℓ r.p r' new, s.2) t := by
  have eg := h.taken ℓ r e
  refine ⟨h.keys, h.kept, h.below, h.corrupt, h.next, h.next', h.le, fun m y hy => ?_, fun m y hy => ?_, fun m hm => ?_,
    fun m y h1 h2 => ?_, fun x hx => ?_, h.own, h.low, fun m p v b hb => (h.log m p v b hb).trans (count_more ..)⟩
  all_goals simp only [stepped] at *
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at hy; cases hy; exact hp ▸ h.numbered m r eg.1
    · exact h.numbered m y (by rwa [update_of_ne c] at hy)
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at hy ⊢; cases hy; exact ⟨rfl, hp ▸ eg.2⟩
    · rw [update_of_ne c] at hy ⊢; exact h.taken m y hy
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at hm; cases hm
    · exact h.absent m (by rwa [update_of_ne c] at hm)
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at h1; cases h1
    · rw [update_of_ne c] at h1 h2; exact h.free m y h1 h2
  · obtain ⟨k1, k2⟩ := h.listed x hx
    have c : x.1 ≠ ℓ := fun c => by rw [c, e] at k1; cases k1
    rw [update_of_ne c, update_of_ne c]; exact ⟨k1, k2⟩
/-- A step of a run that stands below. -/
theorem Rel.step_free (h : Rel K U g s t) {ℓ r r'} (e : s.1.runs ℓ = none) (eg : g.1.runs ℓ = some r) (hp : r'.p = r.p) (new) :
    Rel K U (stepped g.1 ℓ r.p r' new, g.2) s
      (stepped t ℓ (number K.length ℓ r.p) (renumber (number K.length ℓ r.p) r') new) := by
  have f := h.free ℓ r e eg
  have lt := (h.numbered ℓ r eg).2
  refine ⟨h.keys, h.kept, h.below, h.corrupt, h.next, h.next', h.le, fun m y hy => ?_, fun m y hy => ?_, fun m hm => ?_,
    fun m y h1 h2 => ?_, fun x hx => ?_, fun m y hy => ?_, h.low, fun m p v b hb => ?_⟩
  all_goals simp only [stepped] at *
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at hy; cases hy; exact hp ▸ h.numbered m r eg
    · exact h.numbered m y (by rwa [update_of_ne c] at hy)
  · have c : m ≠ ℓ := fun c => by rw [c, e] at hy; cases hy
    rw [update_of_ne c]; exact h.taken m y hy
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at hm; cases hm
    · rw [update_of_ne c] at hm ⊢; exact h.absent m hm
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at h2 ⊢; cases h2; rw [hp]; exact ⟨f.1, f.2.1, rfl, f.2.2.2⟩
    · rw [update_of_ne c] at h2 ⊢; exact h.free m y h1 h2
  · obtain ⟨k1, y, k2, k3⟩ := h.listed x hx
    refine ⟨k1, ?_⟩
    by_cases c : x.1 = ℓ
    · rw [c] at k2 ⊢; rw [eg] at k2; cases k2; exact ⟨r', update_self .., hp.trans k3⟩
    · rw [update_of_ne c]; exact ⟨y, k2, k3⟩
  · by_cases c : m = ℓ
    · subst c; rw [update_self] at hy; cases hy; exact ⟨r.p, lt, rfl⟩
    · exact h.own m y (by rwa [update_of_ne c] at hy)
  · rw [List.count_append, List.count_append]
    exact Nat.add_le_add (count_new lt hb new v b) (h.log m p v b hb)

/-- The two hosts at fixed oracles. -/
def above (K : List (I.PK × I.SK)) (x : Call P I) (g : Seen P I) : PMF (Reply P I x × Seen P I) :=
  fixed γ ((host P I a x g).via (signing P I K))
def within (K : List (I.PK × I.SK)) (U : ℕ) (x : Call P I) (u : Kept P I × State P I) :
    PMF (Reply P I x × Kept P I × State P I) :=
  (lawWith (answers γ a (copies U K)) (relay P I K.length U a x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem above_inl (x : Move P I) : above γ a K (.inl x) g = (answers γ a K x g.1).map fun r => (r.1, r.2, g.2) := by
  simp only [above, host, via_map, fixed_map, answers]
theorem signs_copies {ℓ p : ℕ} (hp : p < K.length) (hℓ : ℓ < U) : signs γ (copies U K) (number K.length ℓ p) = signs γ K p := by
  funext m
  simp only [signs, signing, number, copies_get K hp U (ℓ + 1) hℓ]
theorem step_run {x : Move P I} {ℓ : ℕ} (o : OnRun γ a x ℓ) (h : Rel K U g s t) {F : x.Reply × Seen P I → ℝ≥0∞}
    {F' : x.Reply × Kept P I × State P I → ℝ≥0∞} (H : ∀ r g' u, Rel K U g' u.1 u.2 → F (r, g') ≤ F' (r, u)) :
    mean ((answers γ a K x g.1).map fun r => (r.1, r.2, g.2)) F ≤
      mean ((lawWith (answers γ a (copies U K)) (toRun P I a ℓ x s) t).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  obtain ⟨no, act, h1, h2, h3, h4⟩ := o
  have keep (sg r) : ∀ y ∈ (act sg r).support, y.2.1.p = r.p := fun y hy => by
    have := h4 sg r.p r
    rw [show renumber r.p r = r from rfl] at this
    rw [this] at hy
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rfl
  unfold toRun
  cases e : s.1.runs ℓ with
  | some r =>
    have eg := h.taken ℓ r e
    rw [if_pos (by rfl), law_onKept, h.kept]
    by_cases c : r.p ∈ g.1.corrupt
    · rw [h2 K _ r eg.1 c, h2 K _ r e (h.corrupt ▸ c)]
      simp only [PMF.pure_map, mean_pure]
      exact H _ _ (s, t) h
    · rw [h3 K _ r eg.1 c, h3 K _ r e (h.corrupt ▸ c)]
      simp only [mean_map]
      exact mean_mono _ fun y hy => H _ _ (_, t) (h.step_taken e (keep _ _ y hy) _)
  | none =>
    rw [if_neg (by simp), lawWith_map, lawWith_call]
    cases eg : g.1.runs ℓ with
    | none =>
      rw [h1 K _ eg, h1 _ _ (h.absent ℓ eg)]
      simp only [PMF.pure_map, mean_pure]
      exact H _ _ (s, t) h
    | some r =>
      obtain ⟨f1, -, f3, f4⟩ := h.free ℓ r e eg
      obtain ⟨n1, n2⟩ := h.numbered ℓ r eg
      rw [h3 K _ r eg f1, h3 _ _ _ f3 f4, h4 _ (number K.length ℓ r.p) r, signs_copies γ n2 (n1.trans_le h.le)]
      simp only [mean_map]
      exact mean_mono _ fun y hy => H _ _ (s, _) (h.step_free e eg (keep _ _ y hy) _)
end Nilas.Leak
