import Nunatak.Engine.Proof.Tools.Defer
/-! # A field read once: proofs

The kernel `redraw` draws the pending fields afresh. Since a second write of a name replaces the first and writes of two names
commute, a redraw depends only on the set of names in its list (`redraw_ext`). So it splits into the names that a step
reads and the others. The step commutes with a redraw of the others, the draw of the names that it reads moves into the
step, and `deferLive` gives the whole run. -/
noncomputable section
namespace Nunatak.Engine.Tools
open Classical Function Common
open scoped ENNReal

section
variable {σ N : Type} {V : N → Type} (ν : (n : N) → PMF (V n)) (set : σ → (n : N) → V n → σ)

theorem redraw_append (l₁ l₂ : List N) (s : σ) :
    redraw ν set (l₁ ++ l₂) s = (redraw ν set l₁ s).bind (redraw ν set l₂) := by
  induction l₁ generalizing s with
  | nil => simp [redraw]
  | cons n l ih =>
    simp only [List.cons_append, redraw, PMF.bind_bind]
    exact congrArg _ (funext fun v => ih _)

theorem writes_trans {a b c : σ} (h₁ : Writes set a b) (h₂ : Writes set b c) : Writes set a c := by
  induction h₂ with
  | refl => exact h₁
  | write n v _ ih => exact Writes.write n v ih

theorem writes_of_redraw (l : List N) (s : σ) : ∀ s' ∈ (redraw ν set l s).support, Writes set s s' := by
  induction l generalizing s with
  | nil =>
    intro s' hs
    simp only [redraw, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    exact Writes.refl
  | cons n l ih =>
    intro s' hs
    simp only [redraw] at hs
    obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
    exact writes_trans set (Writes.write n v Writes.refl) (ih _ s' hv)

variable {set}
variable {pend : σ → List N} {Live : σ → Prop}

theorem live_of_writes (hF : Fields set pend Live) {s s' : σ} (h : Writes set s s') : Live s' ↔ Live s := by
  induction h with
  | refl => exact Iff.rfl
  | write n v _ ih => exact (hF.live_set _ n v).trans ih

theorem pend_of_writes (hF : Fields set pend Live) {s s' : σ} (h : Writes set s s') : pend s' = pend s := by
  induction h with
  | refl => rfl
  | write n v _ ih => exact (hF.pend_set _ n v).trans ih

theorem redraw_write (hF : Fields set pend Live) {n : N} {l : List N} (hn : n ∈ l) (s : σ) (v : V n) :
    redraw ν set l (set s n v) = redraw ν set l s := by
  induction l generalizing s with
  | nil => simp at hn
  | cons m l ih =>
    by_cases hmn : m = n
    · subst hmn
      simp only [redraw]
      congr 1
      funext w
      rw [hF.same]
    · have hn' : n ∈ l := by simpa [Ne.symm hmn] using hn
      simp only [redraw]
      congr 1
      funext w
      rw [hF.comm s n m v w (Ne.symm hmn), ih hn']

theorem redraw_cons_mem (hF : Fields set pend Live) {n : N} {l : List N} (hn : n ∈ l) (s : σ) :
    redraw ν set (n :: l) s = redraw ν set l s := by
  show (ν n).bind (fun v => redraw ν set l (set s n v)) = _
  rw [show (fun v => redraw ν set l (set s n v)) = fun _ => redraw ν set l s from
    funext fun v => redraw_write ν hF hn s v]
  exact PMF.bind_const _ _

theorem redraw_perm (hF : Fields set pend Live) {l l' : List N} (hp : l.Perm l') (s : σ) :
    redraw ν set l s = redraw ν set l' s := by
  induction hp generalizing s with
  | nil => rfl
  | cons x _ ih =>
    simp only [redraw]
    congr 1
    funext v
    exact ih _
  | swap x y l =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [redraw]
      rw [PMF.bind_comm]
      congr 1
      funext v
      congr 1
      funext w
      rw [hF.comm s y x w v (Ne.symm hxy)]
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

theorem redraw_dedup (hF : Fields set pend Live) (l : List N) (s : σ) : redraw ν set l.dedup s = redraw ν set l s := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, ih, redraw_cons_mem ν hF ha]
    · rw [List.dedup_cons_of_notMem ha]
      simp only [redraw]
      congr 1
      funext v
      exact ih _

/-- A redraw depends only on the set of names in its list. -/
theorem redraw_ext (hF : Fields set pend Live) {l l' : List N} (h : ∀ n, n ∈ l ↔ n ∈ l') (s : σ) :
    redraw ν set l s = redraw ν set l' s := by
  rw [← redraw_dedup ν hF l, ← redraw_dedup ν hF l']
  exact redraw_perm ν hF ((List.perm_ext_iff_of_nodup (List.nodup_dedup l) (List.nodup_dedup l')).2
    fun n => by simp [List.mem_dedup, h n]) s

/-- A step that commutes with writes of the names of a list commutes with their redraw. -/
theorem mean_redraw_bind {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (t : σ) (l : List N)
    (hc : ∀ s', Writes set t s' → ∀ n ∈ l, ∀ v : V n, h x (set s' n v) = (h x s').map fun r => (r.1, set r.2 n v))
    (s' : σ) (hs : Writes set t s') (g : R x × σ → ℝ≥0∞) :
    mean ((redraw ν set l s').bind (h x)) g = mean (h x s') fun r => mean (redraw ν set l r.2) fun u => g (r.1, u) := by
  induction l generalizing s' with
  | nil => simp [redraw]
  | cons n l ih =>
    have hc' : ∀ s', Writes set t s' → ∀ m ∈ l, ∀ v : V m, h x (set s' m v) = (h x s').map fun r => (r.1, set r.2 m v) :=
      fun s' hs m hm v => hc s' hs m (List.mem_cons_of_mem _ hm) v
    rw [show redraw ν set (n :: l) s' = (ν n).bind fun v => redraw ν set l (set s' n v) from rfl, PMF.bind_bind, mean_bind]
    calc mean (ν n) (fun v => mean ((redraw ν set l (set s' n v)).bind (h x)) g)
        = mean (ν n) (fun v => mean (h x (set s' n v)) fun r => mean (redraw ν set l r.2) fun u => g (r.1, u)) :=
          congrArg _ (funext fun v => ih hc' (set s' n v) (Writes.write n v hs))
      _ = mean (ν n) (fun v => mean (h x s') fun r => mean (redraw ν set l (set r.2 n v)) fun u => g (r.1, u)) := by
          refine congrArg _ (funext fun v => ?_)
          rw [hc s' hs n (List.mem_cons_self ..) v, mean_map]
      _ = mean (h x s') (fun r => mean (ν n) fun v => mean (redraw ν set l (set r.2 n v)) fun u => g (r.1, u)) :=
          mean_comm _ _ _
      _ = mean (h x s') fun r => mean (redraw ν set (n :: l) r.2) fun u => g (r.1, u) := by
          refine congrArg _ (funext fun r => ?_)
          rw [show redraw ν set (n :: l) r.2 = (ν n).bind fun v => redraw ν set l (set r.2 n v) from rfl, mean_bind]
end

/-- The step premise of `DeferLive` for the kernel that redraws the pending fields, from the conditions of `FieldOnce` at
one call and one state. With it a user may mix steps of this kind with others, or close with `deferClose`. -/
theorem fieldStep {Q σ N : Type} {R : Q → Type} {V : N → Type} {h h' : (x : Q) → σ → PMF (R x × σ)}
    {ν : (n : N) → PMF (V n)} {set : σ → (n : N) → V n → σ} {pend : σ → List N} {Live : σ → Prop}
    (hF : Fields set pend Live) (x : Q) (t : σ) (U : List N) (hU : ∀ n ∈ U, n ∈ pend t)
    (hc : ∀ s', Writes set t s' → ∀ n ∈ pend t, n ∉ U → ∀ v : V n,
      h x (set s' n v) = (h x s').map fun r => (r.1, set r.2 n v))
    (hb : (redraw ν set U t).bind (h x) = h' x t)
    (hfresh : ((h' x t).bind fun r => (redraw ν set (pend r.2) r.2).map (r.1, ·)) =
      (h' x t).bind fun r => (redraw ν set ((pend t).filter (· ∉ U)) r.2).map (r.1, ·))
    (Φ : R x × σ → ℝ≥0∞) (hΦ : ∀ r, ¬ Live r.2 → Φ r = 0) :
    mean ((redraw ν set (pend t) t).bind (h x)) Φ = mean (h' x t) (after (fun t => redraw ν set (pend t) t) Live Φ) := by
  have e1 : redraw ν set (pend t) t = (redraw ν set U t).bind (redraw ν set ((pend t).filter (· ∉ U))) := by
    rw [← redraw_append]
    refine redraw_ext ν hF (fun n => ?_) t
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hn
      by_cases hu : n ∈ U
      · exact Or.inl hu
      · exact Or.inr ⟨hn, hu⟩
    · rintro (hu | ⟨hn, _⟩)
      · exact hU n hu
      · exact hn
  have hdead : ∀ r : R x × σ, ¬ Live r.2 → mean (redraw ν set (pend r.2) r.2) (fun u => Φ (r.1, u)) = 0 := by
    intro r hr
    rw [mean_congr _ fun u hu => hΦ (r.1, u) (fun hl' => hr ((live_of_writes hF (writes_of_redraw ν set _ _ u hu)).1 hl'))]
    exact mean_const _ _
  calc mean ((redraw ν set (pend t) t).bind (h x)) Φ
      = mean (redraw ν set U t) (fun s'' => mean ((redraw ν set ((pend t).filter (· ∉ U)) s'').bind (h x)) Φ) := by
        rw [e1, PMF.bind_bind, mean_bind]
    _ = mean (redraw ν set U t) (fun s'' => mean (h x s'') fun r =>
          mean (redraw ν set ((pend t).filter (· ∉ U)) r.2) fun u => Φ (r.1, u)) := by
        refine mean_congr _ fun s'' hs'' => ?_
        refine mean_redraw_bind ν h x t _ (fun s' hs' n hn v => ?_) s'' (writes_of_redraw ν set _ _ s'' hs'') Φ
        have hn' := List.mem_filter.1 hn
        exact hc s' hs' n hn'.1 (by simpa using hn'.2) v
    _ = mean (h' x t) (fun r => mean (redraw ν set ((pend t).filter (· ∉ U)) r.2) fun u => Φ (r.1, u)) := by
        rw [← hb, mean_bind]
    _ = mean (h' x t) (fun r => mean (redraw ν set (pend r.2) r.2) fun u => Φ (r.1, u)) := by
        have := congrArg (fun q => mean q Φ) hfresh
        simp only [mean_bind, mean_map] at this
        exact this.symm
    _ = mean (h' x t) (after (fun t => redraw ν set (pend t) t) Live Φ) := by
        refine mean_congr _ fun r _ => ?_
        unfold after
        by_cases hr : Live r.2
        · rw [if_pos hr]
        · rw [if_neg hr, hdead r hr]

theorem fieldOnce : FieldOnce := by
  intro Q σ N R V h h' ν set pend used Live Inv hF hd hd' hi hU hc hb hfresh α p s hs hl F hFz
  exact deferLive h h' (fun t => redraw ν set (pend t) t) Live Live Inv hd hd' hi
    (fun x t ht hlt Φ hΦ => fieldStep hF x t (used x t) (hU x t ht hlt) (hc x t ht hlt) (hb x t ht hlt)
      (hfresh x t ht hlt) Φ hΦ) p s hs hl F hFz

end Nunatak.Engine.Tools
