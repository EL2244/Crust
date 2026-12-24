import GyreHelped.Proof.Layer.Mid
import GyreHelped.Proof.Layer.Agree
import Common.Tools.Coupled
import LowerBounds.Exact.Proof.Law
/-! # The two modes of the middle host agree until a call reaches a shut seed

The mode with keys and the mode without differ only where a shut lock's masks are read at a seed that some call of `G` has
reached, and on a call of `G` at such a seed. Either way the state after the step holds a value of `G` at that seed, which is
`Bad`. Both modes only add values of `G` and closed rounds, so a bad state stays bad. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped ENNReal

section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem leaves_bind' {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact fun v => ih v

theorem leaves_map' {P : β → Prop} (f : α → β) {p : Prog Q R α} (hp : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem leaves_serve' {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (hp : Leaves P p)
    (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind' (h x s) fun r => ih r.1 (hp r.1) r.2

theorem leaves_mono' {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

theorem mem_law_leaves {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (hp : Leaves P p) :
    ∀ a ∈ (law p).support, P a := by
  intro a ha
  rw [LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves hp () r hr
end Leaves

/-- The state `u'` holds every closed round and every value of `G` that `u` holds. -/
def Grows {L : LockField} {N : ℕ} (u u' : MidSt L N) : Prop :=
  (∀ f ∈ u.2, f ∈ u'.2) ∧ ∀ k, u.1.1.table k ≠ none → u'.1.1.table k ≠ none

theorem Grows.refl {L : LockField} {N : ℕ} (u : MidSt L N) : Grows u u := ⟨fun _ h => h, fun _ h => h⟩

theorem Bad.grows {L : LockField} {N : ℕ} {K : Fin N → Fin L.ℓ → L.F} {u u' : MidSt L N} (hb : Bad K u)
    (hg : Grows u u') : Bad K u' := by
  obtain ⟨f, hf, hs, i, hi, ht⟩ := hb
  exact ⟨f, hg.1 f hf, hs, i, hi, hg.2 _ ht⟩

section Steps
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)

/-- The simulator's hand-off and rounds 1 and 2 keep its table of `G`. -/
theorem simulator_keeps_table (x : (W H expandA).Q ⊕ Ask L N)
    (hx : ∀ n j psi psi', x ≠ .inr (.round3 n j psi psi')) (hx' : ∀ d j g, x ≠ .inr (.oracle d j g)) (st : Sim L N) :
    Leaves (fun r => r.2.table = st.table) (simulator H expandA L T (a, image a.2 s) C K held x st) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 n j psi psi' => exact absurd rfl (hx n j psi psi')
  | oracle d j g => exact absurd rfl (hx' d j g)
  | _ =>
    simp only [simulator]
    repeat' (first | exact rfl | split | refine leaves_bind' _ fun _ => ?_)

/-- A hand-off and rounds 1 and 2 of the middle host keep its closed rounds and its table of `G`. -/
theorem viaSim_keeps (x : (W H expandA).Q ⊕ Ask L N)
    (hx : ∀ n j psi psi', x ≠ .inr (.round3 n j psi psi')) (hx' : ∀ d j g, x ≠ .inr (.oracle d j g)) (u : MidSt L N) :
    ∀ r ∈ (law (viaSim H expandA L T a s C K held x u)).support, r.2.2 = u.2 ∧ r.2.1.1.table = u.1.1.table := by
  refine mem_law_leaves (leaves_map' _ ?_)
  exact leaves_mono' (leaves_serve' _ (simulator_keeps_table H expandA L T a s C K held x hx hx' u.1.1) u.1.2)
    fun r hr => ⟨rfl, hr⟩

/-- The closing message of round 3 only adds values of `G`. -/
theorem send3_table (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N)
    (z : Draws3 L N) (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (c : Fin 256 → ℤ) (k : D3 × Fin N × L.F)
    (hk : u.1.1.table k ≠ none) : (send3 L a s C K held gfun n j psi psi' u z r msg e c).2.1 k ≠ none := by
  unfold send3
  split
  · unfold close3
    dsimp only
    split
    · dsimp only; split <;> simp [hk]
    · exact hk
  · exact hk

/-- Round 3 of the middle host only adds closed rounds and values of `G`. -/
theorem finish3With_grows (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
    (u : MidSt L N) (z : Draws3 L N) : Grows u (finish3With H L a s C K held gfun n j psi psi' u z).2 := by
  unfold finish3With
  split
  · split
    · split
      · unfold step3
        dsimp only
        split
        · exact ⟨fun f hf => List.mem_append_left _ hf, fun k hk => send3_table L a s C K held _ _ _ _ _ _ _ _ _ _ _ k hk⟩
        · exact ⟨fun f hf => hf, fun k hk => hk⟩
      · exact Grows.refl u
    · exact Grows.refl u
  · exact Grows.refl u

theorem finish3_grows (mode : Option (Fin N → Fin L.ℓ → L.F)) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
    (u : MidSt L N) (z : Draws3 L N) : Grows u (finish3 H L a s C K held mode n j psi psi' u z).2 :=
  finish3With_grows H L a s C K held _ n j psi psi' u z

/-- A call of `G` in the middle host only adds values of `G`. -/
theorem finishO_grows (mode : Option (Fin N → Fin L.ℓ → L.F)) (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N)
    (v : Fin 640 → Fq) : Grows u (finishO L mode d j g u v).2 := by
  unfold finishO
  split
  · refine ⟨fun f hf => hf, fun k hk => ?_⟩
    dsimp only
    by_cases e : k = (d, j, g)
    · subst e; simp
    · rw [update_of_ne e]; exact hk
  · split
    · exact Grows.refl u
    · refine ⟨fun f hf => hf, fun k hk => ?_⟩
      dsimp only
      by_cases e : k = (d, j, g)
      · subst e; simp
      · rw [update_of_ne e]; exact hk

/-- The closing message with two choices of a shut lock's masks: the same, or a shut lock at which the choices differ. -/
theorem close3_cases (g g' : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N)
    (z : Draws3 L N) (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (c : Fin 256 → ℤ) :
    close3 L a s C K held g n j psi psi' u z r msg e c = close3 L a s C K held g' n j psi psi' u z r msg e c ∨
      ∃ d3 honest lc gap, g d3 honest lc gap ≠ g' d3 honest lc gap ∧
        (close3 L a s C K held g n j psi psi' u z r msg e c).2 =
          (u.1.1.table, some ⟨d3, true, z.1, g d3 honest lc gap, honest, lc, gap⟩) ∧
        (close3 L a s C K held g' n j psi psi' u z r msg e c).2 =
          (u.1.1.table, some ⟨d3, true, z.1, g' d3 honest lc gap, honest, lc, gap⟩) := by
  unfold close3
  dsimp only
  split
  · exact Or.inl rfl
  · by_cases h : g (n, msg, e, psi, psi') (r.S \ C) (lockCorrupt L C held r c)
        (L.pack (packE (digits r.d (r.w1.getD 0)), (r.opened.getD (0, none)).1.1, (r.opened.getD (0, none)).1.2) -
          L.pack (e, psi, psi')) =
      g' (n, msg, e, psi, psi') (r.S \ C) (lockCorrupt L C held r c)
        (L.pack (packE (digits r.d (r.w1.getD 0)), (r.opened.getD (0, none)).1.1, (r.opened.getD (0, none)).1.2) -
          L.pack (e, psi, psi'))
    · left; rw [h]
    · exact Or.inr ⟨_, _, _, _, h, rfl, rfl⟩

/-- Round 3 with two choices of a shut lock's masks: the same outcome, or a shut lock at which the two choices differ,
kept as the last closed round with the table of `G` unchanged. -/
theorem finish3With_cases (g g' : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N)
    (z : Draws3 L N) :
    finish3With H L a s C K held g n j psi psi' u z = finish3With H L a s C K held g' n j psi psi' u z ∨
      ∃ d3 honest lc gap, g d3 honest lc gap ≠ g' d3 honest lc gap ∧
        (finish3With H L a s C K held g n j psi psi' u z).2.2 = u.2 ++ [⟨d3, true, z.1, g d3 honest lc gap, honest, lc, gap⟩] ∧
        (finish3With H L a s C K held g n j psi psi' u z).2.1.1.table = u.1.1.table ∧
        (finish3With H L a s C K held g' n j psi psi' u z).2.2 = u.2 ++ [⟨d3, true, z.1, g' d3 honest lc gap, honest, lc, gap⟩] ∧
        (finish3With H L a s C K held g' n j psi psi' u z).2.1.1.table = u.1.1.table := by
  unfold finish3With
  split
  · split
    · split
      · unfold step3
        dsimp only
        split
        · unfold send3
          split
          · rcases close3_cases L a s C K held g g' n j psi psi' u z _ _ _ _ with h | ⟨d3, honest, lc, gap, hne, h1, h2⟩
            · left; rw [h]
            · right
              refine ⟨d3, honest, lc, gap, hne, ?_, ?_, ?_, ?_⟩
              · simp only [h1]; rfl
              · simp only [h1]
              · simp only [h2]; rfl
              · simp only [h2]
          · exact Or.inl rfl
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- Round 3 in the two modes: the same outcome, or an outcome that is bad in both. -/
theorem finish3_modes (K' : Fin N → Fin L.ℓ → L.F) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
    (u : MidSt L N) (z : Draws3 L N) :
    finish3 H L a s C K held (some K') n j psi psi' u z = finish3 H L a s C K held none n j psi psi' u z ∨
      (Bad K' (finish3 H L a s C K held (some K') n j psi psi' u z).2 ∧
        Bad K' (finish3 H L a s C K held none n j psi psi' u z).2) := by
  unfold finish3
  rcases finish3With_cases H L a s C K held (shutG L (some K') u.1.1.table z) (shutG L none u.1.1.table z) n j psi psi'
    u z with e | ⟨d3, honest, lc, gap, hne, h1, h2, h3, h4⟩
  · exact Or.inl e
  right
  have hi : ∃ i ∈ honest, u.1.1.table (d3, i, z.1 i + lc i - dot L (K' i) gap) ≠ none := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    apply hne
    funext i
    simp only [shutG]
    split
    · rw [hc i (by assumption)]; rfl
    · rfl
  obtain ⟨i, hi, ht⟩ := hi
  refine ⟨⟨_, by rw [h1]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl, i, hi, ?_⟩,
    ⟨_, by rw [h3]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl, i, hi, ?_⟩⟩
  · rw [h2]; simpa [Closed.seed] using ht
  · rw [h4]; simpa [Closed.seed] using ht

/-- A call of `G` in the two modes: the same outcome, or an outcome that is bad in both. -/
theorem finishO_modes (K' : Fin N → Fin L.ℓ → L.F) (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N) (v : Fin 640 → Fq) :
    finishO L (some K') d j g u v = finishO L none d j g u v ∨
      (Bad K' (finishO L (some K') d j g u v).2 ∧ Bad K' (finishO L none d j g u v).2) := by
  unfold finishO
  cases h : hitAt (some K') u.2 d j g with
  | none => left; rfl
  | some w =>
    right
    simp only [hitAt, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, rfl⟩ := h
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨hs, hd, hj, hg⟩ := hp
    have hseed : (f.d3, j, f.seed K' j) = (d, j, g) := by rw [hd, hg]
    refine ⟨⟨f, hmem, by simpa using hs, j, hj, ?_⟩, ?_⟩
    · dsimp only; rw [hseed]; simp
    · show Bad K' (match (none : Option (Fin 640 → Fq)) with
        | some w => (w, (({ u.1.1 with table := update u.1.1.table (d, j, g) (some w) }, u.1.2), u.2))
        | none => match u.1.1.table (d, j, g) with
          | some w => (w, u)
          | none => (v, (({ u.1.1 with table := update u.1.1.table (d, j, g) (some v) }, u.1.2), u.2))).2
      dsimp only
      split
      · rename_i w' hw
        exact ⟨f, hmem, by simpa using hs, j, hj, by rw [hseed, hw]; simp⟩
      · exact ⟨f, hmem, by simpa using hs, j, hj, by dsimp only; rw [hseed]; simp⟩

theorem law_midRound3 (mode : Option (Fin N → Fin L.ℓ → L.F)) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
    (u : MidSt L N) : law (midRound3 H expandA L a s C K held mode n j psi psi' u) =
      (unif (Draws3 L N)).map (finish3 H L a s C K held mode n j psi psi' u) := by
  unfold midRound3
  exact (LowerBounds.Exact.law_map _ _).trans (congrArg _ (LowerBounds.Exact.law_sample _))

theorem law_midOracle (mode : Option (Fin N → Fin L.ℓ → L.F)) (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N) :
    law (midOracle H expandA L mode d j g u) = (unif (Fin 640 → Fq)).map (finishO L mode d j g u) := by
  unfold midOracle
  exact (LowerBounds.Exact.law_map _ _).trans (congrArg _ (LowerBounds.Exact.law_sample _))

/-- Every step of the middle host, in either mode, only adds closed rounds and values of `G`. -/
theorem midParties_grows (mode : Option (Fin N → Fin L.ℓ → L.F)) (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) :
    ∀ r ∈ (law (midParties H expandA L T a s C K held mode x u)).support, Grows u r.2 := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 n j psi psi' =>
    intro r hr
    rw [midParties, law_midRound3, PMF.mem_support_map_iff] at hr
    obtain ⟨z, -, rfl⟩ := hr
    exact finish3_grows H L a s C K held mode n j psi psi' u z
  | oracle d j g =>
    intro r hr
    rw [midParties, law_midOracle, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    exact finishO_grows L mode d j g u v
  | _ =>
    intro r hr
    obtain ⟨h1, h2⟩ := viaSim_keeps H expandA L T a s C K held _ (fun _ _ _ _ => by simp) (fun _ _ _ => by simp) u r hr
    exact ⟨fun f hf => h1 ▸ hf, fun k hk => h2 ▸ hk⟩

/-- The two modes give each outcome that is not bad the same chance. -/
theorem midParties_agree (K' : Fin N → Fin L.ℓ → L.F) (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N)
    (r : Two (W H expandA).R Ask.Reply x × MidSt L N) (hr : ¬ Bad K' r.2) :
    law (midParties H expandA L T a s C K held (some K') x u) r = law (midParties H expandA L T a s C K held none x u) r := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 n j psi psi' =>
    simp only [midParties, law_midRound3]
    refine map_apply_eq_of_agree _ _ _ (fun r => Bad K' r.2) (fun z hz => ?_) r hr
    rcases finish3_modes H L a s C K held K' n j psi psi' u z with e | ⟨b1, b2⟩
    · exact e
    · exact absurd (hz.elim (absurd b1) (absurd b2)) id
  | oracle d j g =>
    simp only [midParties, law_midOracle]
    refine map_apply_eq_of_agree _ _ _ (fun r => Bad K' r.2) (fun v hv => ?_) r hr
    rcases finishO_modes L K' d j g u v with e | ⟨b1, b2⟩
    · exact e
    · exact absurd (hv.elim (absurd b1) (absurd b2)) id
  | _ => rfl

end Steps

/-- **The two modes agree until a call reaches a shut seed.** A test of a run under the middle host with keys is at most the
same test without keys, plus the chance that the run without keys ends in a state where some call of `G` has reached the
seed of an honest holder behind a shut lock. -/
theorem mid_until_bad (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
    (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N) (K' : Fin N → Fin L.ℓ → L.F) {α : Type}
    (p : Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) α) (u : MidSt L N)
    {F : α × MidSt L N → ℝ≥0∞} (hF : ∀ r, F r ≤ 1) :
    mean (lawWith (fun x u => law (midParties H expandA L T a s C K held (some K') x u)) p u) F ≤
      mean (lawWith (fun x u => law (midParties H expandA L T a s C K held none x u)) p u) F +
      mean (lawWith (fun x u => law (midParties H expandA L T a s C K held none x u)) p u) fun r => ind (Bad K' r.2) :=
  mean_lawWith_until_bad (fun x u _ r hr => midParties_agree H expandA L T a s C K held K' x u r hr)
    (fun x u hu r hr => hu.grows (midParties_grows H expandA L T a s C K held none x u r hr)) p u hF


end GyreHelped.Layer
