import Gyre.Party.Bridge.Proof.Nonces
/-! # Two processes deal under one name only if two inputs of the oracle have one digest -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Path)
open Gyre.Keyed.Typed
section General
variable {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → PMF (R x × σ)}
/-- The answers that the table `F` holds. -/
def InTab (F : Tab V) : (x : Q ⊕ Z) → Two R V x → Prop | .inr z, v => F z = some v | _, _ => True
theorem lazily_keeps (x : Q ⊕ Z) (s : σ × Tab V) : ∀ r ∈ (lazily ν h x s).support, InTab r.2.2 x r.1 ∧ ∀ z v, s.2 z = some v → r.2.2 z = some v := by
  intro r hr
  rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · exact ⟨trivial, fun _ _ => id⟩
  · obtain ⟨e, k⟩ := mem_ro ν hy
    refine ⟨by simp [InTab, e], fun z v c => ?_⟩
    by_cases d : z = x
    · subst d; simp [e, k v c]
    · simp [e, update_of_ne d, c]
theorem path_final {ok post} {c : Prog (Q ⊕ Z) (Two R V) α} {s : σ × Tab V} : ∀ r ∈ (lawWith (lazily ν h) c s).support,
    Path ok (InTab r.2.2) post c → post r.1 := by
  induction c generalizing s with
  | ret a => intro r hr hc; cases (PMF.mem_support_pure_iff ..).1 hr; exact hc
  | draw l k ih => intro r hr hc; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b r hb (hc b)
  | ask x k ih =>
    intro r hr hc
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih y.1 r hb (hc.2 _ ?_)
    have := (lazily_keeps x s y hy).1
    rcases x with x | x
    · trivial
    · exact lawWith_inv (Inv := fun s : σ × Tab V => s.2 x = some y.1) (fun a s e r hr => (lazily_keeps a s r hr).2 _ _ e) _ this r hb
theorem path_serve {Q' : Type} {R' : Q' → Type} {ans : (x : Q') → R' x → Prop} {ans' : (x : Q) → R x → Prop} {I : σ → Prop}
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, I s → Path (fun _ => True) ans (fun r => ans' x r.1 ∧ I r.2) (k x s))
    {c : Prog Q R α} {P} (hc : Path (fun _ => True) ans' P c) {s : σ} (hs : I s) :
    Path (fun _ => True) ans (fun r => P r.1 ∧ I r.2) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact ⟨hc, hs⟩
  | draw l f ih => exact fun b => ih b (hc b) hs
  | ask x f ih => exact (hk x s hs).bind fun r hr => ih r.1 (hc.2 _ hr.1) hr.2
theorem calls_drawing {c : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ} (hc : c.Calls Sum.isRight n) (s : σ) :
    (c.serve (drawing h) s).Calls (fun _ => true) n := by
  induction c generalizing s n with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hc b) s
  | ask x f ih =>
    rcases x with x | x
    · exact fun r => ih r.1 (hc.2 _) r.2
    · exact ⟨hc.1, fun r => ih r (hc.2 _) s⟩
variable {Z' Q' τ : Type} {V' : Z' → Type} {R' : Q' → Type}
def up : (x : Q ⊕ Z) → Prog (Q ⊕ Z ⊕ Z') (Two R (Two V V')) (Two R V x)
  | .inl x => call (R := Two R (Two V V')) (.inl x)
  | .inr z => call (R := Two R (Two V V')) (.inr (.inl z))
/-- A host with a state, and a second oracle beside the oracle that it calls. -/
def joined (k : (x : Q') → τ → Prog (Q ⊕ Z) (Two R V) (R' x × τ)) : (x : Q' ⊕ Z') → τ → Prog (Q ⊕ Z ⊕ Z') (Two R (Two V V')) (Two R' V' x × τ)
  | .inl x, t => (k x t).via up
  | .inr z, t => (·, t) <$> call (R := Two R (Two V V')) (.inr (.inr z))
/-- The host that asks for each point of the second oracle once. -/
def memo : (x : Q' ⊕ Z') → Tab V' → Prog (Q' ⊕ Z') (Two R' V') (Two R' V' x × Tab V')
  | .inl x, U => (·, U) <$> call (R := Two R' V') (.inl x)
  | .inr z, U => match U z with
    | some v => pure (v, U)
    | none => (fun v => (v, update U z (some v))) <$> call (R := Two R' V') (.inr z)
def join (T : Tab V) (U : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => U z
variable {μ : (z : Z ⊕ Z') → PMF (Two V V' z)}
theorem join_left (T : Tab V) (U : Tab V') (z v) : @update _ _ (fun _ _ => propDecidable _) (join T U) (.inl z) (some v) = join (update T z (some v)) U := by
  funext y; rcases y with y | y
  · by_cases e : y = z
    · subst e; simp [join]
    · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using e), join, join, update_of_ne e]
  · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp)]; rfl
theorem join_right (T : Tab V) (U : Tab V') (z v) : @update _ _ (fun _ _ => propDecidable _) (join T U) (.inr z) (some v) = join T (update U z (some v)) := by
  funext y; rcases y with y | y
  · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp)]; rfl
  · by_cases e : y = z
    · subst e; simp [join]
    · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using e), join, join, update_of_ne e]
theorem law_up (c : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T : Tab V) (U : Tab V') : lawWith (lazily μ h) (c.via up) (s, join T U) =
    (lawWith (lazily (fun z => μ (.inl z)) h) c (s, T)).map fun r => (r.1, r.2.1, join r.2.2 U) := by
  induction c generalizing s T with
  | ret a => exact (PMF.pure_map (fun r : α × σ × Tab V => (r.1, r.2.1, join r.2.2 U)) (a, s, T)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with x | x
    · show ((h x s).map _).bind _ = (((h x s).map _).bind _).map _
      rw [PMF.map_bind, PMF.bind_map, PMF.bind_map]; exact congrArg _ (funext fun r => ih r.1 r.2 T)
    · show ((ro μ (.inl x) (join T U)).map _).bind _ = (((ro _ x T).map _).bind _).map _
      rw [PMF.map_bind, PMF.bind_map, PMF.bind_map]
      cases e : T x with
      | some v => rw [ro_some μ (z := .inl x) e, ro_some _ e, PMF.pure_bind, PMF.pure_bind]; exact ih v s T
      | none =>
        rw [ro_none μ (z := .inl x) e, ro_none _ e, PMF.bind_map, PMF.bind_map]
        exact congrArg _ (funext fun v => (congrArg (fun W => lawWith (lazily μ h) ((k v).via up) (s, W)) (join_left T U x v)).trans (ih v s _))
theorem mean_joined (k : (x : Q') → τ → Prog (Q ⊕ Z) (Two R V) (R' x × τ)) (c : Prog (Q' ⊕ Z') (Two R' V') α) (t : τ) (s : σ) (T : Tab V)
    (U : Tab V') (φ : α × τ → ℝ≥0∞) :
    mean (lawWith (lazily (fun z => μ (.inr z)) (under (lazily (fun z => μ (.inl z)) h) k)) c ((t, s, T), U)) (fun r => φ (r.1, r.2.1.1)) =
      mean (lawWith (lazily μ h) ((c.serve memo U).serve (joined k) t) (s, join T U)) fun r => φ (r.1.1.1, r.1.2) := by
  induction c generalizing t s T U with
  | ret a => simp only [lawWith, Prog.serve, mean_pure]
  | draw l f ih => simp only [lawWith, Prog.serve, mean_bind, ih]
  | ask x f ih =>
    rcases x with x | x
    · show _ = mean (lawWith _ (joined k (.inl x) t >>= fun r => ((f r.1).serve memo U).serve (joined k) r.2) _) _
      rw [mean_lawWith_seq]
      simp only [lawWith, lazily, under, joined, law_up, mean_bind, mean_map, ih]
    · simp only [lawWith, lazily, mean_bind, mean_map]
      cases e : U x with
      | some v =>
        rw [ro_some _ e, mean_pure, show (Prog.ask (.inr x) f).serve memo U = (f v).serve memo U by simp only [Prog.serve, memo, e]; rfl]
        exact ih v t s T U
      | none =>
        rw [ro_none _ e, mean_map, show (Prog.ask (.inr x) f).serve memo U = .ask (.inr x) fun v => (f v).serve memo (update U x (some v)) by
          simp only [Prog.serve, memo, e]; rfl]
        show _ = mean (((ro μ (.inr x) (join T U)).map _).bind _) _
        rw [mean_bind, mean_map, ro_none μ (z := .inr x) e, mean_map]
        exact congrArg _ (funext fun v => (ih v t s T _).trans (by rw [← join_right]; rfl))
theorem calls_joined {k : (x : Q') → τ → Prog (Q ⊕ Z) (Two R V) (R' x × τ)} {ν} {c : Prog (Q' ⊕ Z') (Two R' V') α} {m n : ℕ} {t T}
    (h1 : c.Calls Sum.isRight m) (h2 : ((c.serve (keeps ν) T).serve k t).Calls Sum.isRight n) :
    ((c.serve memo T).serve (joined k) t).Calls Sum.isRight (m + n) := by
  induction c generalizing m n t T with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h1 b) (h2 b)
  | ask x f ih =>
    rcases x with x | x
    · change ((k x t).via up >>= fun r => ((f r.1).serve memo T).serve (joined k) r.2).Calls _ _
      change (k x t >>= fun r => ((f r.1).serve (keeps ν) T).serve k r.2).Calls _ _ at h2
      generalize k x t = d at h2
      induction d generalizing n with
      | ret a => exact ih _ (h1.2 _) h2
      | draw l g jh => exact fun b => jh b (h2 b)
      | ask y g jh =>
        rcases y with y | y
        · exact ⟨Nat.zero_le _, fun r => jh r (h2.2 r)⟩
        · exact ⟨h2.1.trans (Nat.le_add_left ..), fun r => (jh r (h2.2 r)).mono (by have := h2.1; simp at this ⊢; omega)⟩
    · cases e : T x <;> simp only [Prog.serve, memo, keeps, e] at h2 ⊢
      · exact ⟨h1.1.trans (Nat.le_add_right ..), fun r => (ih r (h1.2 r) (h2 r)).mono (by have := h1.1; simp at this ⊢; omega)⟩
      · exact (ih _ (h1.2 _) h2).mono (by omega)
theorem path_up {ans : (x : Q ⊕ Z) → Two R V x → Prop} {ans' : (x : Q ⊕ Z ⊕ Z') → Two R (Two V V') x → Prop} {P} {c : Prog (Q ⊕ Z) (Two R V) α}
    (hc : Path (fun _ => True) ans P c) (h1 : ∀ x r, ans (.inl x) r) (h2 : ∀ z r, ans' (.inr (.inl z)) r → ans (.inr z) r) :
    Path (fun _ => True) ans' P (c.via up) := by
  induction c with
  | ret a => exact hc
  | draw l k ih => exact fun b => ih b (hc b)
  | ask x k ih => rcases x with x | x; exacts [⟨trivial, fun r _ => ih r (hc.2 r (h1 ..))⟩, ⟨trivial, fun r a => ih r (hc.2 r (h2 _ _ a))⟩]
end General
variable {p : Setup} {π : Primitives} {α : Type}
abbrev Point (p : Setup) (π : Primitives) := In p π ⊕ Label × Input
abbrev Point.Out : Point p π → Type := Two In.Out fun x => x.1.Out
def Point.law : (z : Point p π) → PMF z.Out | .inl x => x.law | .inr x => unif x.1.Out
def digestAt : (z : Point p π) → z.Out → Digest ⊕ Point p π
  | .inl (.hash _), v | .inl (.nonce ..), v | .inr (.digest, _), v => .inl v
  | z, _ => .inr z
/-- Two points of the tables have one digest. -/
def Collides (T : Tab (Point.Out (p := p) (π := π))) : Prop :=
  ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ digestAt z v = digestAt z' v'
theorem collides_le {h : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)} {c : Prog (Service p.N π ⊕ Point p π) (Two Service.Reply Point.Out) α} {n : ℕ}
    (hc : c.Calls Sum.isRight n) (b) : mean (lawWith (lazily Point.law h) c (b, fun _ => none)) (fun r => ind (Collides r.2.2)) ≤ n ^ 2 / 2 ^ 512 := by
  have := ro_birthday Point.law (digestAt (p := p) (π := π)) (γ := (2 ^ 512)⁻¹) (fun x z w ne => ?_) _ (calls_drawing (h := h) hc b).law
    (fun _ => none) (s₀ := 0) (by simp [Tab.size, Tab.dom])
  · dsimp only at this
    rw [mean_lawWith_serve, under_drawing, ind_neg (by simp)] at this
    refine this.trans_eq ?_
    rw [zero_add, Nat.cast_zero, zero_add, ← mul_assoc, sq, div_eq_mul_inv]
  have dig {i : Fintype Digest} (y : Digest ⊕ Point p π) : mean (@unif Digest i _) (fun v => ind (Sum.inl v = y)) ≤ (2 ^ 512)⁻¹ := by
    rcases y with y | y
    · simp only [Sum.inl.injEq, mean_ind_eq, unif_apply]; rw [← card_Dig]; exact le_of_eq (congrArg (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (Fintype.card_congr (Equiv.refl _)))
    · simp [ind]
  have off (e : ∀ v, digestAt x v = .inr x) : mean (Point.law x) (fun v => ind (digestAt x v = digestAt z w)) ≤ (2 ^ 512)⁻¹ :=
    mean_le _ fun v _ => (ind_neg fun k => by
      rw [e] at k; unfold digestAt at k; split at k <;> first | exact ne (Sum.inr.inj k) | cases k).le.trans zero_le
  rcases x with x | ⟨l, x⟩
  · cases x <;> first | exact off fun _ => rfl | exact dig _
  · cases l <;> first | exact off fun _ => rfl | exact dig _
/-- Each process holds the nonce of its number, and the name of a list with its hello. -/
def Named (F : Tab (In.Out (p := p) (π := π))) (s : Keyed.Typed.State p π) : Prop := ∀ (n : ℕ) x, s.procs[n]? = some x →
  F (.nonce n x.party x.task x.spare.1) = some x.nonce ∧ ∀ b ∈ x.batch,
    F (.hash (.list x.task b.M b.objections)) = some b.sid ∧ b.M x.party = some (x.nonce, x.spare.1)
theorem Once.path {ans n P₀ P₁} {P : α → Prop} {c : Code p π α} (h : Once ans n P₀ P₁ c) (h0 : ∀ a, P₀ a → P a)
    (h1 : ∀ i t e v a, ans (.inr (.nonce n i t e)) v → P₁ i t e v a → P a) : Path (fun _ => True) ans P c := by
  induction c with
  | ret a => exact h0 a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    refine ⟨trivial, fun r a => ?_⟩
    rcases x with x | x; exact ih r (h r)
    cases x <;> first | exact ih r (h r) | skip
    obtain ⟨rfl, h⟩ := h
    exact (h r).mono (fun _ _ => trivial) fun _ => h1 _ _ _ _ _ a
theorem named {enc mat Γ H E} (F) (keys) (x) (s : Keyed.Typed.State p π) (hs : Named F s) :
    Path (fun _ => True) (InTab F) (fun r => Named F r.2) (Keyed.Typed.answer enc mat Γ H E keys x s) := by
  rcases x with x | mv
  · cases x <;> first | exact hs | exact ⟨trivial, fun _ _ => hs⟩
  by_cases c : ∃ i job, mv = .start i job
  · obtain ⟨i, job, rfl⟩ := c
    refine Once.path (once_start keys i job s) (fun r e n x k => hs n x (e ▸ k)) ?_
    rintro _ _ _ _ r a ⟨y, e, rfl, rfl, rfl, rfl, hb⟩ n x k
    rw [e] at k
    rcases lt_trichotomy n s.procs.length with l | rfl | l
    · rw [List.getElem?_append_left l] at k; exact hs n x k
    · simp only [List.getElem?_concat_length, Option.some.injEq] at k; subst k; exact ⟨a, by simp [hb]⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at k; cases k
  refine (path_drive keys mv s fun i job e => c ⟨i, job, e⟩).mono (fun _ _ => trivial) fun r k => ?_
  rcases k with k | ⟨m, x, y, hx, k, h1, h2, h3, h4, h5⟩
  · exact fun n x e => hs n x (k ▸ e)
  intro n w e
  rw [k] at e
  by_cases d : m = n
  · subst d
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at e; cases e
    rw [h1, h2, h3, h4]
    refine ⟨(hs m x hx).1, ?_⟩
    rcases h5 with h5 | ⟨b, h5, h6⟩
    · rw [h5]; exact (hs m x hx).2
    · intro c e; cases h5.symm.trans e; exact h6
  · rw [List.getElem?_set_ne d] at e; exact hs n w e
theorem twin_collides {κ} {F : Tab (Point.Out (p := p) (π := prims κ))} {s : Keyed.Typed.State p (prims κ)} (h : Named (fun x => F (.inl x)) s) (t : Twin κ s) : Collides F := by
  obtain ⟨n, m, ne, x, hx, y, hy, e, b, hb, c, hc, k⟩ := t
  obtain ⟨a1, a2⟩ := h n x hx; obtain ⟨b1, b2⟩ := h m y hy
  obtain ⟨a2, a3⟩ := a2 b hb; obtain ⟨b2, b3⟩ := b2 c hc
  by_cases d : b.M = c.M
  · refine ⟨_, _, _, _, fun q => ne (by injection q with q; injection q), a1, b1, congrArg Sum.inl ?_⟩
    rw [d, e, b3] at a3; exact (Prod.mk.inj (Option.some.inj a3)).1.symm
  · exact ⟨_, _, _, _, fun q => d (by injection q with q; injection q with q; injection q), a2, b2, congrArg Sum.inl k⟩
end Gyre.Party.Bridge
