import Common.Tools.OracleTable
/-! # Tools for the chance that a hidden key is met

General facts that the bound on key slips uses: tests compared along a relation between the values of two distributions
(`Below`), two hosts that agree until a bad event of the second, one call of a random oracle as a draw or a replay, and the
chance that the values of a uniform function at distinct points meet one another or a given list. -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common
open scoped ENNReal

/-- Each test of the values of `p` has at most the mean of any test of the values of `p'` that lies above it along `Rel`. -/
def Below {α β : Type} (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (G : α → ℝ≥0∞) (G' : β → ℝ≥0∞), (∀ a b, Rel a b → G a ≤ G' b) → mean p G ≤ mean p' G'

namespace Below
variable {α β γ δ : Type} {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {p : PMF α} {p' : PMF β}
theorem mono {Rel' : α → β → Prop} (h : Below Rel p p') (i : ∀ a b, Rel a b → Rel' a b) : Below Rel' p p' :=
  fun G G' hG => h G G' fun a b r => hG a b (i a b r)
theorem pure {a : α} {b : β} (r : Rel a b) : Below Rel (PMF.pure a) (PMF.pure b) := fun G G' hG => by
  simpa using hG a b r
theorem bind {f : α → PMF γ} {f' : β → PMF δ} (h : Below Rel p p') (k : ∀ a b, Rel a b → Below Rel₂ (f a) (f' b)) :
    Below Rel₂ (p.bind f) (p'.bind f') := fun G G' hG => by
  rw [mean_bind, mean_bind]
  exact h _ _ fun a b r => k a b r G G' hG
theorem map {f : α → γ} {f' : β → δ} (h : Below (fun a b => Rel₂ (f a) (f' b)) p p') : Below Rel₂ (p.map f) (p'.map f') :=
  fun G G' hG => by rw [mean_map, mean_map]; exact h _ _ fun a b r => hG _ _ r
/-- One draw on both sides. -/
theorem same (μ : PMF γ) {f : γ → α} {f' : γ → β} (h : ∀ x, Rel (f x) (f' x)) : Below Rel (μ.map f) (μ.map f') :=
  fun G G' hG => by rw [mean_map, mean_map]; exact mean_mono _ fun x _ => hG _ _ (h x)
/-- One draw on both sides, then related steps. -/
theorem same_bind (μ : PMF γ) {f : γ → PMF α} {f' : γ → PMF β} (h : ∀ x, Below Rel (f x) (f' x)) :
    Below Rel (μ.bind f) (μ.bind f') :=
  fun G G' hG => by rw [mean_bind, mean_bind]; exact mean_mono _ fun x _ => h x G G' hG
/-- Every value of the second side is related to every value of the first. -/
theorem of_forall (h : ∀ b ∈ p'.support, ∀ a, Rel a b) : Below Rel p p' := fun _ _ hG =>
  le_mean _ fun b hb => mean_le _ fun a _ => hG a b (h b hb a)
end Below

section Runs
variable {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
/-- Two hosts whose steps give equal answers and related states give related runs. -/
theorem below_run {Rel : σ → τ → Prop}
    (step : ∀ x s t, Rel s t → Below (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    Below (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Below.pure ⟨rfl, hs⟩
  | draw l k ih => exact Below.same_bind l fun b => ih b hs
  | ask x k ih =>
    refine Below.bind (step x s t hs) fun r r' e => ?_
    obtain ⟨a, s'⟩ := r; obtain ⟨a', t'⟩ := r'; obtain ⟨rfl, e⟩ := e
    exact ih a e
/-- **Identical until a bad event of the second host.** Two hosts give equal answers and related states at each step from
related states, unless the second host's state is then bad, and a bad state stays bad. Then an event of the first host's last
state that implies a bad state along the relation has at most the chance that the second host ends bad. -/
theorem until_bad {Rel : σ → τ → Prop} {Bad : τ → Prop} {E : σ → Prop}
    (stay : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (step : ∀ x s t, Rel s t → ¬ Bad t → Below (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) (h x s) (h' x t))
    (hE : ∀ s t, Rel s t → E s → Bad t) (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    mean (lawWith h p s) (fun r => ind (E r.2)) ≤ mean (lawWith h' p t) (fun r => ind (Bad r.2)) := by
  have bad : ∀ {β : Type} (q : Prog Q R β) (q' : Prog Q R β) s t, Bad t →
      mean (lawWith h q s) (fun r => ind (E r.2)) ≤ mean (lawWith h' q' t) (fun r => ind (Bad r.2)) :=
    fun q q' s t hb => (mean_ind_le_one _ _).trans (le_mean _ fun r hr => (ind_pos (lawWith_inv stay q' hb r hr)).ge)
  induction p generalizing s t with
  | ret a => simpa [lawWith] using ind_mono (hE s t hs)
  | draw l k ih =>
    show mean (l.bind _) _ ≤ mean (l.bind _) _
    rw [mean_bind, mean_bind]
    exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    by_cases hb : Bad t
    · exact bad _ _ s t hb
    show mean ((h x s).bind _) _ ≤ mean ((h' x t).bind _) _
    rw [mean_bind, mean_bind]
    refine step x s t hs hb _ _ fun r r' e => ?_
    rcases e with e | ⟨e, e'⟩
    · exact bad _ _ _ _ e
    · obtain ⟨a, s'⟩ := r; obtain ⟨a', t'⟩ := r'
      cases e
      exact ih a e'
/-- The same for the results of the two runs: they are equal, or the second host ends bad. -/
theorem below_until_bad {Rel : σ → τ → Prop} {Bad : τ → Prop}
    (stay : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (step : ∀ x s t, Rel s t → ¬ Bad t → Below (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    Below (fun r r' => Bad r'.2 ∨ r.1 = r'.1) (lawWith h p s) (lawWith h' p t) := by
  have bad : ∀ (q q' : Prog Q R α) s t, Bad t → Below (fun r r' => Bad r'.2 ∨ r.1 = r'.1) (lawWith h q s) (lawWith h' q' t) :=
    fun q q' s t hb => Below.of_forall fun r hr _ => Or.inl (lawWith_inv stay q' hb r hr)
  induction p generalizing s t with
  | ret a => exact Below.pure (Or.inr rfl)
  | draw l k ih => exact Below.same_bind l fun b => ih b hs
  | ask x k ih =>
    by_cases hb : Bad t
    · exact bad _ _ s t hb
    refine Below.bind (step x s t hs hb) fun r r' e => ?_
    rcases e with e | ⟨e, e'⟩
    · exact bad _ _ _ _ e
    · obtain ⟨a, s'⟩ := r; obtain ⟨a', t'⟩ := r'
      cases e
      exact ih a e'
end Runs

/-- The value at a point: the one held, or a fresh draw. -/
def held {A : Type} (μ : PMF A) : Option A → PMF A
  | some v => PMF.pure v
  | none => μ
/-- A call of a random oracle takes the value held or a fresh draw, and writes it at the point. -/
theorem ro_held {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = (held (ν z) (T z)).map fun v => (v, update T z (some v)) := by
  rcases h : T z with _ | v
  · exact ro_none ν h
  · rw [ro_some ν h, held, PMF.pure_map, ← h, update_eq_self]

section Points
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
/-- The value of a uniform function at one point may be drawn afresh. -/
theorem mean_unif_update (a : A) (g : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) g = mean (unif (A → B)) fun κ => mean (unif B) fun v => g (update κ a v) := by
  let e : (A → B) × B ≃ (A → B) × B := Function.Involutive.toPerm (fun x => (update x.1 a x.2, x.1 a)) fun x => by simp
  calc mean (unif (A → B)) g = mean (unif (A → B)) fun κ => mean (unif B) fun _ => g κ :=
        congrArg _ (funext fun κ => (mean_const _ _).symm)
    _ = mean (unif ((A → B) × B)) fun x => g x.1 := (mean_unif_prod fun x => g x.1).symm
    _ = mean (unif ((A → B) × B)) fun x => g (e x).1 := (mean_unif_equiv e fun x => g x.1).symm
    _ = _ := mean_unif_prod fun x => g (e x).1

/-- A list of keys meets the list `hid`, or `hid` has a repeat. -/
def Met {B : Type} (fk hid : List B) : Prop := (∃ k ∈ fk, k ∈ hid) ∨ ¬ hid.Nodup
theorem Met.mono {B : Type} {fk hid fk' : List B} (h : Met fk hid) (i : ∀ k ∈ fk, k ∈ fk') (l : List B) :
    Met fk' (hid ++ l) := by
  rcases h with ⟨k, h1, h2⟩ | h
  · exact Or.inl ⟨k, i k h1, List.mem_append_left _ h2⟩
  · exact Or.inr fun n => h (List.nodup_append.1 n).1
/-- The values of a uniform function at distinct points meet one another or a given list with chance at most the count of
points times the sum of the two counts, over the count of values. -/
theorem met_unif (fk : List B) (ls : List A) (hl : ls.Nodup) :
    mean (unif (A → B)) (fun κ => ind (Met fk (ls.map κ))) ≤ ls.length * (ls.length + fk.length) / Fintype.card B := by
  induction ls with
  | nil => simp [Met]
  | cons a ls ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have one : mean (unif (A → B)) (fun κ => ind (κ a ∈ fk ++ ls.map κ)) ≤ (ls.length + fk.length) / Fintype.card B := by
      rw [mean_unif_update a]
      refine mean_le _ fun κ _ => ?_
      have e : ∀ v, ls.map (update κ a v) = ls.map κ := fun v =>
        List.map_congr_left fun x hx => update_of_ne (fun e : x = a => ha (e ▸ hx)) _ _
      simp only [update_self, e]
      have := mean_unif_set (α := B) {v | v ∈ fk ++ ls.map κ} (ls.length + fk.length) (by
        have : {v | v ∈ fk ++ ls.map κ} = ↑(fk ++ ls.map κ).toFinset := by ext; simp
        rw [this, Set.encard_coe_eq_coe_finsetCard]
        have := List.toFinset_card_le (fk ++ ls.map κ)
        simp only [List.length_append, List.length_map] at this
        exact_mod_cast this.trans (Nat.add_comm _ _).le)
      simpa using this
    calc _ ≤ mean (unif (A → B)) (fun κ => ind (Met fk (ls.map κ) ∨ κ a ∈ fk ++ ls.map κ)) :=
          mean_ind_mono _ fun κ _ h => by
            simp only [Met, List.map_cons, List.mem_cons, List.nodup_cons, List.mem_append] at h ⊢
            rcases h with ⟨k, h1, rfl | h2⟩ | h
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (Or.inl ⟨k, h1, h2⟩)
            · by_cases hm : κ a ∈ ls.map κ
              · exact Or.inr (Or.inr hm)
              · exact Or.inl (Or.inr fun n => h ⟨hm, n⟩)
      _ ≤ ls.length * (ls.length + fk.length) / Fintype.card B + (ls.length + fk.length) / Fintype.card B :=
          (mean_ind_or_le _ _ _).trans (add_le_add (ih hl) one)
      _ ≤ _ := by
          rw [← ENNReal.add_div]
          refine ENNReal.div_le_div_right ?_ _
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          calc _ = (ls.length + 1 : ℝ≥0∞) * (ls.length + fk.length) := by ring
            _ ≤ _ := by gcongr; exact le_self_add
end Points
end Nunatak.Engine.Slips
