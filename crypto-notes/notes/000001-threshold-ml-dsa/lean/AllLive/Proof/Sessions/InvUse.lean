import AllLive.Proof.Sessions.Inv
/-! # What the invariant gives on a log that is apart, and a simulation that stops once the left run has lost -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open scoped ENNReal
variable {G : Setting} {g : Tbl G} {b : Fixed G} {γ : Dig} {s : Front G} {K : Kept G} (h : Records g b γ s K) (A : K.Apart)
include h A
/-- One name has one session. -/
theorem Records.session {i a e i' a' e'} (o : (i, a, e) ∈ K.opened) (o' : (i', a', e') ∈ K.opened) (q : e.ssid = e'.ssid) : e = e' := by
  have := A _ (h.opened _ _ _ o).2.2.2.2.1 _ (h.opened _ _ _ o').2.2.2.2.1 q
  obtain ⟨mu, ssid, cms, sum⟩ := e; obtain ⟨mu', ssid', cms', sum'⟩ := e'
  simp only [Low.s.injEq, Point.session.injEq, true_and] at this q
  obtain ⟨rfl, rfl, rfl⟩ := this; rw [q]
/-- One digest has one state. -/
theorem Records.token {i a e i' a' e'} (o : (i, a, e) ∈ K.opened) (o' : (i', a', e') ∈ K.opened) (q : a.cm = a'.cm) :
    i = i' ∧ a = a' ∧ e = e' := by
  have := A _ (h.opened _ _ _ o).1 _ (h.opened _ _ _ o').1 q
  simpa using List.inj_on_of_nodup_map h.openedOnce o o' (Low.tok.inj this)
/-- A party binds a session once. -/
theorem Records.once {i a e a' e'} (o : (i, a, e) ∈ K.opened) (o' : (i, a', e') ∈ K.opened) (q : e.ssid = e'.ssid) :
    a = a' ∧ e = e' := by
  obtain rfl := h.session A o o' q
  exact (h.token A o o' ((h.opened _ _ _ o).2.2.2.1.symm.trans (h.opened _ _ _ o').2.2.2.1)).2
/-- A party and a digest have one pad. -/
theorem Records.pad {j d p p'} (x : Source g b γ K j d p) (y : Source g b γ K j d p') : p = p' := by
  rcases x with ⟨a, c, o, rfl, rfl⟩ | ⟨sd, m, rfl⟩ <;> rcases y with ⟨a', c', o', e, rfl⟩ | ⟨sd', m', rfl⟩
  · rw [(h.token A o o' e.symm).2.1]
  · cases A _ (h.opened _ _ _ o).1 _ m' rfl
  · cases A _ (h.opened _ _ _ o').1 _ m e
  · rfl
/-- All Flags on one session read the same pads. -/
theorem Records.pads {i a e o i' a' e' o'} (x : (i, a, e, o) ∈ K.tested) (x' : (i', a', e', o') ∈ K.tested) (q : e.ssid = e'.ssid) :
    e = e' ∧ o = o' := by
  obtain ⟨a1, a2, -⟩ := h.tested _ _ _ _ x; obtain ⟨b1, b2, -⟩ := h.tested _ _ _ _ x'
  obtain rfl := h.session A a1 b1 q
  exact ⟨rfl, funext fun j => h.pad A (a2 j) (b2 j)⟩
/-- One label has one session. -/
theorem Records.label {i a e o i' a' e' o'} (x : (i, a, e, o) ∈ K.tested) (x' : (i', a', e', o') ∈ K.tested)
    (q : g.value (.s (labelOf e (picksAt g b e o))) = g.value (.s (labelOf e' (picksAt g b e' o')))) : e.ssid = e'.ssid := by
  have := A _ (h.tested _ _ _ _ x).2.2 _ (h.tested _ _ _ _ x').2.2 q
  simp only [labelOf, Low.s.injEq, Point.label.injEq] at this
  exact this.1
omit A in
theorem Records.corrupt {j d p} (hj : j ∈ G.C) (x : Source g b γ K j d p) : p = g (.pads γ j d) :=
  x.elim (fun ⟨_, _, o, _⟩ => ((h.opened _ _ _ o).2.2.1 hj).elim) fun ⟨_, _, e⟩ => e
omit h A

section Dead
variable {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem avg_zero {β : Type} (p : PMF β) {f : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = 0) : avg p f = 0 :=
  le_antisymm ((avg_le_avg (F' := fun _ => 0) fun b hb => (h b hb).le).trans (by simp [avg])) bot_le
/-- From a dead state the value is 0. -/
theorem val_dead (Dead : σ → Prop) (last : ∀ a s, Dead s → fin a s = 0)
    (keep : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (p : Prog Q R α) : ∀ s, Dead s → val h fin p s = 0 := by
  induction p with
  | ret a => intro s d; rw [val_ret, last a s d]
  | draw p k ih => intro s d; rw [val_draw]; exact avg_zero _ fun b _ => ih b s d
  | ask x k ih => intro s d; rw [val_ask]; exact avg_zero _ fun r hr => ih r.1 r.2 (keep x s d r hr)
/-- A step need match the right host only where the left state stays alive. -/
theorem val_le_dead (Rel : σ → τ → Prop) (Dead : σ → Prop) (dead : ∀ a s, Dead s → fin a s = 0)
    (keep : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw p k ih => intro s t r; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r; rw [val_ask, val_ask]
    exact step x s t _ _ r (fun y s' d => val_dead Dead dead keep (k y) s' d) fun y s' t' r' => ih y s' t' r'
end Dead
/-- The verdict at fixed oracles. -/
theorem fixed_final (g : Tbl G) (μ : Masking G) (o : Output) (s : All G) : fixed g (final (masked μ) true o s) =
    .pure (decide (¬ s.1.k.lost ∧ s.2.1.dealt.isSome ∧ eval g.f (accepts call 55 s.1.k.pk (format o.1 o.2.1) o.2.2) ∧ o.1.length < 256 ∧
      Unbound s.2.1.bound o.1 o.2.1 ∧ (heard g (accepts call 55 s.1.k.pk (format o.1 o.2.1) o.2.2) s.2.2).Apart)) := by
  rw [final, fixed_map, fixed_onF g μ (p := accepts call 55 _ _ _) (noDraw_accepts noDraw_call _ _ _ _), PMF.pure_map]
  simp only [forall_const]
theorem final_dead (g : Tbl G) (μ : Masking G) (o : Output) {s : All G} (d : s.1.k.lost ∨ ¬ s.2.2.Apart) :
    fixed g (final (masked μ) true o s) true = 0 := by
  rw [fixed_final, PMF.pure_apply_of_ne]
  intro e
  obtain ⟨a, -, -, -, -, c⟩ := of_decide_eq_true e.symm
  exact d.elim a fun d => d (c.of_sub fun _ => (grown_heard g _ _).mem)
end AllLive.Proof
