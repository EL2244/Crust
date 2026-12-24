import RimeCapped.Levers.Proof.Front.TabsAdd
/-! # The relation when seeds are sent, secrets enter and seeds are read off the table -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {b b' k h : ℕ} {t : St ρ} {ω ω' : Hidden ρ} {T T' S : Table D} {g : Dig}
  {u : Rec ρ} {σ : Secret ρ} {z : Spot ρ}

/-- The seeds that are found, for any two tables that agree off the party i. -/
theorem found_spec {β : Type} [Zero β] {P P' : Fin ρ.T → Seed → β → Prop} {sd : Seed} (same : ∀ l, l ≠ i → ∀ x p, P l x p ↔ P' l x p)
    (one : ∀ l, l ≠ i → ∀ x x' p p', P l x p → P l x' p' → x = x') (own : ∀ x p, P i x p → x = sd) :
    (∀ o, Front.found i sd P' = some o → o i = (sd, 0) ∧ ∀ l, l ≠ i → P l (o l).1 (o l).2) ∧
    ∀ sds : Fin ρ.T → Seed, (∀ l, ∃ p, P l (sds l) p) → (Front.found i sd P').map (fun o l => (o l).1) = some sds := by
  have A : ∀ o, Front.found i sd P' = some o → o i = (sd, 0) ∧ ∀ l, l ≠ i → P l (o l).1 (o l).2 := by
    intro o e
    unfold Front.found at e
    split at e
    · rename_i c
      cases e
      exact ⟨dif_pos rfl, fun l hl => by simp only [dif_neg hl]; exact (same l hl _ _).2 (c l hl).choose_spec⟩
    · cases e
  refine ⟨A, fun sds c => ?_⟩
  have c' : ∀ l, l ≠ i → ∃ x : Seed × β, P' l x.1 x.2 := fun l hl => let ⟨p, e⟩ := c l; ⟨(sds l, p), (same l hl _ _).1 e⟩
  obtain ⟨o, e⟩ : ∃ o, Front.found i sd P' = some o := ⟨_, dif_pos c'⟩
  rw [e, Option.map_some]
  refine congrArg some (funext fun l => ?_)
  obtain ⟨p, hp⟩ := c l
  by_cases hl : l = i
  · subst hl; rw [(A o e).1]; exact (own _ _ hp).symm
  · exact one l hl _ _ _ _ ((A o e).2 l hl) hp

namespace Tabs
/-- A record gives way to one that is gone and hides less, and the one cell z₀ that held a value comes to the other table. -/
theorem unhide (h : Tabs i a b t ω T T') (hk : k < t.count) {s s' : Bool} (e : s = false → (t.log k).shown = false)
    (e' : s' = false → (t.log k).shown' = false) {z₀ : Spot ρ} {v : Val D z₀} (hv : T z₀ = some v) (h0 : Hides i t.gid (ω k) (t.log k) z₀)
    (h1 : ¬ Hides i t.gid (ω k) (.gone s s') z₀)
    (h2 : ∀ z, Hides i t.gid (ω k) (t.log k) z → ¬ Hides i t.gid (ω k) (.gone s s') z → z = z₀ ∨ T z = none) :
    Tabs i a b (t.put k (.gone s s')) ω T (update T' z₀ (some v)) ∧
      ∀ z, Hides i t.gid (ω k) (t.log k) z → ¬ Hides i t.gid (ω k) (.gone s s') z → ¬ Keyed i (t.put k (.gone s s')) ω z := by
  have old : ∀ k' z, Hides i t.gid (ω k') ((t.put k (.gone s s')).log k') z → Hides i t.gid (ω k') (t.log k') z := fun k' z c => by
    by_cases q : k' = k
    · subst q; rw [put_log_self] at c; exact c.of_less e e'
    · rwa [put_log_ne q] at c
  have free : ∀ z, Hides i t.gid (ω k) (t.log k) z → ¬ Hides i t.gid (ω k) (.gone s s') z → ¬ Keyed i (t.put k (.gone s s')) ω z := by
    rintro z c c' (⟨d, rfl⟩ | ⟨k', hk', q⟩)
    · exact c
    · cases h.apart k' hk' k hk z (old k' z q) c
      rw [put_log_self] at q; exact c' q
  refine ⟨⟨fun z c => ?_, fun z c => ?_, fun k₁ h₁ k₂ h₂ z c c' => h.apart k₁ h₁ k₂ h₂ z (old _ _ c) (old _ _ c'), h.size, h.clean,
    fun g hg k' hk' => ?_, fun g hg k' hk' => ?_, fun k' hk' z c => ?_, h.aimed, ⟨h.shape.nodup, h.shape.lt, h.shape.gid⟩⟩, free⟩
  · by_cases q : z = z₀
    · subst q; rw [update_self, hv]
    rw [update_of_ne q]
    by_cases r : Keyed i t ω z
    · rw [h.blank z r]
      obtain r | ⟨k', hk', r⟩ := r
      · exact (c (.inl r)).elim
      by_cases p : k' = k
      · subst p
        exact (h2 z r fun w => c (.inr ⟨k', hk', by rwa [put_log_self]⟩)).resolve_left q
      · exact (c (.inr ⟨k', hk', by rwa [put_log_ne p]⟩)).elim
    · exact h.same z r
  · rw [update_of_ne fun q : z = z₀ => free z₀ h0 h1 (q ▸ c)]
    exact h.blank z (c.imp_right fun ⟨k', hk', q⟩ => ⟨k', hk', old _ _ q⟩)
  · by_cases q : k' = k
    · subst q; rw [put_log_self]; trivial
    · rw [put_log_ne q]; exact h.holds g hg k' hk'
  · by_cases q : k' = k
    · subst q; rw [put_log_self]; trivial
    · rw [put_log_ne q]; exact h.guard g hg k' hk'
  · by_cases q : k' = k
    · subst q; rw [put_log_self] at c
      rcases z with y | c' | d
      · exact c.elim
      · cases c' with
        | draw => exact c.2.elim
        | order => exact h.unread k' hk' _ ⟨c.1, e c.2⟩
        | rank => exact h.unread k' hk' _ ⟨c.1, e' c.2⟩
        | _ => exact c.elim
      · exact c.elim
    · rw [put_log_ne q] at c; exact h.unread k' hk' z c
/-- The first seed is sent. The cells of the order that hold it are empty, and no secret names them now. -/
theorem show_low (h : Tabs i a b t ω T T') (hg : t.gid = some g) (hk : k < t.count) (hs : (t.log k).shown = false) {v}
    (hv : T.low g i (ω k).sd = some v) :
    Tabs i a b (t.put k (.gone true (t.log k).shown')) ω T (update T' (cell (.low g i (ω k).sd)) (some v)) ∧
      ∀ vw sds j, sds i = (ω k).sd → T (cell (.order vw sds j)) = none ∧
        ¬ Keyed i (t.put k (.gone true (t.log k).shown')) ω (cell (.order vw sds j)) := by
  have := h.unhide hk (s := true) (s' := (t.log k).shown') (fun _ => hs) id hv ⟨hg, rfl, rfl, hs⟩ (fun c => nomatch c.2.2.2) fun z c c' => by
    rcases z with y | z | d
    · exact c.elim
    · cases z with
      | low => obtain ⟨e, rfl, rfl, -⟩ := c; cases hg.symm.trans e; exact .inl rfl
      | order => exact .inr (h.unread k hk _ c)
      | _ => exact (c' c).elim
    · exact c.elim
  exact ⟨this.1, fun vw sds j e => ⟨h.unread k hk _ ⟨e, hs⟩, this.2 _ ⟨e, hs⟩ fun c => nomatch c.2⟩⟩
/-- The second seed is sent. The cells of the rank that hold it are empty, and no secret names them now. -/
theorem show_high (h : Tabs i a b t ω T T') (hg : t.gid = some g) (hk : k < t.count) (hs : (t.log k).shown' = false) {v}
    (hv : T.high g i (ω k).sd' = some v) :
    Tabs i a b (t.put k (.gone (t.log k).shown true)) ω T (update T' (cell (.high g i (ω k).sd')) (some v)) ∧
      ∀ vw sds j, sds i = (ω k).sd' → T (cell (.rank vw sds j)) = none ∧
        ¬ Keyed i (t.put k (.gone (t.log k).shown true)) ω (cell (.rank vw sds j)) := by
  have := h.unhide hk (s := (t.log k).shown) (s' := true) id (fun _ => hs) hv ⟨hg, rfl, rfl, hs⟩ (fun c => nomatch c.2.2.2) fun z c c' => by
    rcases z with y | z | d
    · exact c.elim
    · cases z with
      | high => obtain ⟨e, rfl, rfl, -⟩ := c; cases hg.symm.trans e; exact .inl rfl
      | rank => exact .inr (h.unread k hk _ c)
      | _ => exact (c' c).elim
    · exact c.elim
  exact ⟨this.1, fun vw sds j e => ⟨h.unread k hk _ ⟨e, hs⟩, this.2 _ ⟨e, hs⟩ fun c => nomatch c.2⟩⟩
/-- A new secret that names new cells alone. -/
theorem enter (h : Tabs i a b t ω T T') (hg : t.gid.isSome)
    (hσ : ∀ z, Hides i t.gid σ (.gone false false) z → T z = none ∧ ¬ Keyed i t ω z) :
    Tabs i a b { t.put t.count (.gone false false) with count := t.count + 1 } (update ω t.count σ) T T' := by
  have A {P : Secret ρ → Rec ρ → Prop} {k : ℕ} (hk : k < t.count + 1) :
      P (update ω t.count σ k) ((t.put t.count (.gone false false)).log k) ↔
        (k < t.count ∧ P (ω k) (t.log k)) ∨ (k = t.count ∧ P σ (.gone false false)) := by
    rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | c
    · simp [put_log_self]
    · simp [put_log_ne c.ne, c, c.ne]
  have B (z) : Keyed i { t.put t.count (.gone false false) with count := t.count + 1 } (update ω t.count σ) z ↔
      Keyed i t ω z ∨ Hides i t.gid σ (.gone false false) z := by
    constructor
    · rintro (c | ⟨k, hk, c⟩)
      · exact .inl (.inl c)
      · exact ((A (P := fun σ u => Hides i t.gid σ u z) hk).1 c).imp (fun c => .inr ⟨k, c⟩) And.right
    · rintro ((c | ⟨k, hk, c⟩) | c)
      · exact .inl c
      · have l := hk.trans t.count.lt_succ_self
        exact .inr ⟨k, l, (A (P := fun σ u => Hides i t.gid σ u z) l).2 (.inl ⟨hk, c⟩)⟩
      · exact .inr ⟨_, t.count.lt_succ_self, (A (P := fun σ u => Hides i t.gid σ u z) t.count.lt_succ_self).2 (.inr ⟨rfl, c⟩)⟩
  refine ⟨fun z c => h.same z fun q => c ((B z).2 (.inl q)), fun z c => ?_, fun k₁ h₁ k₂ h₂ z c c' => ?_, h.size, h.clean,
    fun g e k hk => (A (P := fun σ u => Holds i a g σ T u) hk).2 ?_, fun g e k hk => (A (P := fun _ u => Guard g T u) hk).2 ?_,
    fun k hk z c => ?_, h.aimed, ⟨h.shape.nodup, fun k hk => (h.shape.lt k hk).trans t.count.lt_succ_self, fun _ => hg⟩⟩
  · exact ((B z).1 c).elim (h.blank z) fun c => (h.same z (hσ z c).2).symm.trans (hσ z c).1
  · rcases (A (P := fun σ u => Hides i t.gid σ u z) h₁).1 c with ⟨p, c⟩ | ⟨p, c⟩ <;>
      rcases (A (P := fun σ u => Hides i t.gid σ u z) h₂).1 c' with ⟨p', c'⟩ | ⟨p', c'⟩
    · exact h.apart _ p _ p' z c c'
    · exact ((hσ z c').2 (.inr ⟨_, p, c⟩)).elim
    · exact ((hσ z c).2 (.inr ⟨_, p', c'⟩)).elim
    · exact p.trans p'.symm
  · exact (Nat.lt_succ_iff.1 hk).lt_or_eq.imp (fun c => ⟨c, h.holds g e k c⟩) fun c => ⟨c, trivial⟩
  · exact (Nat.lt_succ_iff.1 hk).lt_or_eq.imp (fun c => ⟨c, h.guard g e k c⟩) fun c => ⟨c, trivial⟩
  · exact ((A (P := fun σ u => Unread i σ u z) hk).1 c).elim (fun c => h.unread k c.1 z c.2) fun c => (hσ z c.2.hides).1
theorem handle (h : Tabs i a b t ω T T') (hk : k < t.count) (hn : k ∉ t.handles) :
    Tabs i a b { t with handles := t.handles ++ [k] } ω T T' :=
  { h with shape := ⟨List.Nodup.append h.shape.nodup (List.nodup_singleton k) (by simpa using hn),
      fun k' c => (List.mem_append.1 c).elim (h.shape.lt k') fun c => List.mem_singleton.1 c ▸ hk, h.shape.gid⟩ }
/-- The seeds that are read off the table of the middle game lie in the game's table, and a list that passes there is this one. -/
theorem found_low (h : Tabs i a b t ω T T') (list : Fin ρ.T → Dig × Dig) {sd p} (hi : T.low g i sd = some ((list i).1, p)) :
    let others := Front.found i sd fun l x p => T'.low g l x = some ((list l).1, some p)
    (∀ o, others = some o → o i = (sd, 0) ∧ ∀ l, l ≠ i → T.low g l (o l).1 = some ((list l).1, some (o l).2)) ∧
    ∀ sds : Fin ρ.T → Seed, (∀ l, ∃ p, T.low g l (sds l) = some ((list l).1, some p)) → others.map (fun o l => (o l).1) = some sds :=
  found_spec (P := fun l x p => T.low g l x = some ((list l).1, some p))
    (fun l hl x p => by
      rw [show T.low g l x = T'.low g l x from h.same _ fun c => c.elim (fun ⟨_, e⟩ => nomatch e) fun ⟨_, _, e⟩ => hl e.2.1])
    (fun l _ x x' p p' e e' => by cases h.clean _ _ _ _ _ e e' rfl rfl; rfl) fun x p e => by cases h.clean _ _ _ _ _ e hi rfl rfl; rfl
theorem found_high (h : Tabs i a b t ω T T') (list : Fin ρ.T → Dig × Dig) {sd p} (hi : T.high g i sd = some ((list i).2, p)) :
    let others := Front.found i sd fun l x p => T'.high g l x = some ((list l).2, some p)
    (∀ o, others = some o → o i = (sd, 0) ∧ ∀ l, l ≠ i → T.high g l (o l).1 = some ((list l).2, some (o l).2)) ∧
    ∀ sds : Fin ρ.T → Seed, (∀ l, ∃ p, T.high g l (sds l) = some ((list l).2, some p)) → others.map (fun o l => (o l).1) = some sds :=
  found_spec (P := fun l x p => T.high g l x = some ((list l).2, some p))
    (fun l hl x p => by
      rw [show T.high g l x = T'.high g l x from h.same _ fun c => c.elim (fun ⟨_, e⟩ => nomatch e) fun ⟨_, _, e⟩ => hl e.2.1])
    (fun l _ x x' p p' e e' => by cases h.clean _ _ _ _ _ e e' rfl rfl; rfl) fun x p e => by cases h.clean _ _ _ _ _ e hi rfl rfl; rfl
end Tabs
end RimeCapped.Levers.Mid
