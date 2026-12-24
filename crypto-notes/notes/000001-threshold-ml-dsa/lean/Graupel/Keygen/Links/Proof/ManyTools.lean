import Common.Tools.OracleTable
/-! # Programs whose calls lie in a set, and tests that follow one another on random oracles -/
noncomputable section
namespace Graupel.Keygen.Links.Many
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {ok' : Q' → Prop} {P : α → Prop} {P' : β → Prop}

/-- Each call meets ok, and each result meets P. -/
def Only (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Only ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok P (k r)
/-- Each call meets ok. -/
abbrev Asks (ok : Q → Prop) (p : Prog Q R α) : Prop := Only ok (fun _ => True) p
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only ok P p) (h' : ∀ a, P a → Only ok P' (f a)) :
    Only ok P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Asks.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Asks ok p) (h' : ∀ a, Only ok P' (f a)) : Only ok P' (p >>= f) :=
  Only.bind h fun a _ => h' a
theorem Only.map {p : Prog Q R α} {f : α → β} (h : Only ok P p) (h' : ∀ a, P a → P' (f a)) : Only ok P' (f <$> p) := h.bind h'
theorem Asks.map {p : Prog Q R α} {f : α → β} (h : Asks ok p) : Asks ok (f <$> p) := Only.map h fun _ _ => trivial
theorem Only.ite {p p' : Prog Q R α} {c : Prop} [Decidable c] (h : c → Only ok P p) (h' : ¬ c → Only ok P p') :
    Only ok P (if c then p else p') := by split_ifs with u; exacts [h u, h' u]
theorem asks_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Asks ok (f i)) : Asks ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem asks_all (p : Prog Q R α) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem Only.via {p : Prog Q R α} {g : (x : Q) → Prog Q' R' (R x)} (h : Only ok P p) (hg : ∀ x, ok x → Asks ok' (g x)) :
    Only ok' P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (hg x h.1).bind fun r => ih r (h.2 r)
theorem Only.serve {p : Prog Q R α} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Only ok P p)
    (hg : ∀ x s, ok x → Asks ok' (g x s)) (s : σ) : Only ok' (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (hg x s h.1).bind fun r => ih r.1 (h.2 r.1) r.2

/-- Both sides give one value, which meets P, and their states are related. -/
abbrev Match (P : α → Prop) (I : σ → τ → Prop) (p : PMF (α × σ)) (p' : PMF (α × τ)) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ I r.2 r'.2) 1 0 p p'
theorem coupled_bind {α' β' : Type} {I : α → β → Prop} {J : α' → β' → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Coupled I 1 0 p p') (c' : ∀ a b, I a b → Coupled J 1 0 (f a) (f' b)) : Coupled J 1 0 (p.bind f) (p'.bind f') := by
  simpa using c.bind c'
theorem coupled_map {α' β' : Type} {I : α → β → Prop} {J : α' → β' → Prop} {p : PMF α} {p' : PMF β} {f : α → α'} {f' : β → β'}
    (c : Coupled I 1 0 p p') (c' : ∀ a b, I a b → J (f a) (f' b)) : Coupled J 1 0 (p.map f) (p'.map f') :=
  (c.mono c' le_rfl le_rfl).map
theorem Only.run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {I : σ → τ → Prop}
    (hh : ∀ x s t, ok x → I s t → Match (fun _ => True) I (h x s) (h' x t)) {p : Prog Q R α} (hp : Only ok P p) {s : σ} {t : τ}
    (hs : I s t) : Match P I (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hp, hs⟩
  | draw l k ih => exact coupled_bind (Coupled.refl l) fun b _ e => e ▸ ih b (hp b) hs
  | ask x k ih => exact coupled_bind (hh x s t hp.1 hs) fun ⟨a, _⟩ ⟨_, _⟩ ⟨e, _, i⟩ => by cases e; exact ih a (hp.2 a) i

/-! ## Random oracles -/
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem ro_eq (z : Z) (t : Tab V) : ro ν z t = ((t z).elim (ν z) .pure).map fun v => (v, update t z (some v)) := by
  rcases h : t z with _ | v
  · exact ro_none ν h
  · rw [ro_some ν h, Option.elim, PMF.pure_map, ← h, update_eq_self]
section
variable {Z' : Type} {V' : Z' → Type} (g : (z : Z') → τ → PMF (V' z × τ)) (s : Tab V) (t : τ)
theorem keeps_left (z : Z') : under g (keeps ν) (.inl z) (s, t) = (g z t).map fun r => (r.1, s, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_right (z : Z) : under g (keeps ν) (.inr z) (s, t) = (ro ν z s).map fun r => (r.1, r.2, t) := by
  rcases h : s z with _ | v
  · simp only [under, keeps, h, ro_none ν h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [under, keeps, h, ro_some ν h, lawWith_pure, PMF.pure_map]
end
/-- The chance of a true result from the table t. -/
abbrev worth (p : Prog Z V Prop) (t : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p t) fun r => ind r.1
/-- A program that runs first and whose result is dropped does not change the chance. -/
theorem worth_after (q : Prog Z V β) (p : Prog Z V Prop) (t : Tab V) :
    mean (lawWith (ro ν) q t) (fun r => worth ν p r.2) = worth ν p t := by
  induction q generalizing t with
  | ret a => exact mean_pure _ _
  | draw l k ih => simp only [lawWith, mean_bind, ih, mean_const]
  | ask z k ih =>
    simp only [lawWith, mean_bind, ih]
    rcases h : t z with _ | v
    · rw [ro_none ν h, mean_map]; exact (ro_early ν z p t h fun _ _ _ => rfl).symm
    · rw [ro_some ν h, mean_pure]
/-- One of the tests passes at most as often as the sum of their chances, each from the first table. -/
theorem worth_any (f : α → Prog Z V Prop) (l : List α) (t : Tab V) {n : ℕ} (hn : l.length ≤ n) :
    worth ν ((∃ ok ∈ ·, ok) <$> l.mapM f) t ≤ ∑ g ∈ range n, l[g]?.elim 0 fun y => worth ν (f y) t := by
  induction l generalizing n with
  | nil => simp [worth]
  | cons a l ih =>
    obtain _ | n := n; · simp at hn
    rw [sum_range_succ', add_comm]
    refine le_trans ?_ (add_le_add le_rfl (ih (Nat.le_of_succ_le_succ hn)))
    rw [← worth_after ν (f a) ((∃ ok ∈ ·, ok) <$> l.mapM f)]
    simp only [List.mapM_cons, worth, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_pure, List.getElem?_cons_zero, Option.elim]
    rw [← mean_add]
    refine mean_mono _ fun r _ => ?_
    rw [← mean_const (lawWith (ro ν) (l.mapM f) r.2) (ind r.1), ← mean_add]
    exact mean_mono _ fun y _ => (ind_mono fun ⟨x, m, e⟩ => (List.mem_cons.1 m).imp (fun u : x = r.1 => u ▸ e) (⟨x, ·, e⟩)).trans (ind_or_le _ _)

/-! ## Lists of named values -/
theorem lookup_map (f : α → β) (l : List (σ × α)) (s : σ) : (l.map fun z => (z.1, f z.2)).lookup s = (l.lookup s).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨a, b⟩ := a; simp only [List.map_cons, List.lookup_cons]; split <;> simp [ih]
theorem lookup_mem {l : List (σ × α)} {s : σ} {a : α} (h : l.lookup s = some a) : (s, a) ∈ l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.lookup_cons] at h; split at h
    · next e => cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem lookup_none {l : List (σ × α)} {s : σ} (h : l.lookup s = none) : s ∉ l.map (·.1) := by
  simp only [List.lookup_eq_none_iff, List.mem_map, not_exists, not_and] at h ⊢
  exact fun z m e => by simpa [e] using h z m
theorem names_map (l : List (σ × α)) (s : σ) (a : α) : (l.map fun z => if z.1 = s then (s, a) else z).map (·.1) = l.map (·.1) := by
  rw [List.map_map]; exact List.map_congr_left fun z _ => by dsimp only [comp]; split_ifs with e; exacts [e.symm, rfl]
end Graupel.Keygen.Links.Many
