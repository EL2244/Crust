import RimeCapped.Levers.Proof.Any.Front.Below
/-! # Any T of N: the table of the game beside the table of the direct game -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing} {D : Draws G} {α β : Type}

abbrev Spot₀ (G : Sharing) := Bytes ⊕ Cell G ⊕ Keyed G
instance (priority := high) spotEq₀ : DecidableEq (Spot₀ G) := fun a b => propDecidable (a = b)
abbrev Table₀ (D : Draws G) := Tab (Z := Spot₀ G) (Two (fun _ : Bytes => Out) (Two (Cell.Ans D) Keyed.Ans))
abbrev Table₀.hash (T : Table₀ D) (y : Bytes) : Option Out := T (.inl y)
abbrev Table₀.at (T : Table₀ D) (c : Cell G) : Option (c.Ans D) := T (.inr (.inl c))
abbrev Table₀.key (T : Table₀ D) (c : Keyed G) : Option c.Ans := T (.inr (.inr c))
abbrev Table.at (T : Table D) (c : Cell G) : Option (c.Ans D) := T (cell c)
abbrev Table.seal (T : Table D) (c : Sealed G) : Option c.Ans := T (sealed c)
def run₀ (d : Any.Code D α) (T : Table₀ D) : PMF (α × Table₀ D) := lawWith (ro (oracle₀ D)) d T

theorem up_ne {T : Table D} {z y : Spot G} (h : y ≠ z) (v) : update T z v y = T y := update_of_ne h _ _
theorem up_self {T : Table D} (z : Spot G) (v) : update T z v z = v := update_self ..
theorem up_ne₀ {T : Table₀ D} {z y : Spot₀ G} (h : y ≠ z) (v) : update T z v y = T y := update_of_ne h _ _

/-! ## Labels -/
/-- The inputs of labels. -/
inductive Label (G : Sharing) | tag (vw : Dig) (i l : Party G) | mask (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge)
abbrev Label.cell : Label G → Cell G | tag vw i l => .tag vw i l | mask vw j ct c => .mask vw j ct c
def lab (T : Table₀ D) : Label G → Option Dig | .tag vw i l => T.at (.tag vw i l) | .mask vw j ct c => T.at (.mask vw j ct c)
def Label.ask₀ (D : Draws G) : Label G → Any.Code D Dig
  | tag vw i l => Any.Code.ask D (.tag vw i l) | mask vw j ct c => Any.Code.ask D (.mask vw j ct c)
def Label.ask (D : Draws G) : Label G → Code D Dig | tag vw i l => Code.ask D (.tag vw i l) | mask vw j ct c => Code.ask D (.mask vw j ct c)
def Label.put₀ (T : Table₀ D) (d : Dig) : Label G → Table₀ D
  | tag vw i l => update T (.inr (.inl (.tag vw i l))) (some d) | mask vw j ct c => update T (.inr (.inl (.mask vw j ct c))) (some d)
def Label.put (T : Table D) (d : Dig) : Label G → Table D
  | tag vw i l => update T (Middle.cell (.tag vw i l)) (some d) | mask vw j ct c => update T (Middle.cell (.mask vw j ct c)) (some d)
theorem lab_update {T : Table₀ D} {z : Spot₀ G} (h : ∀ L : Label G, z ≠ .inr (.inl L.cell)) (v) : lab (update T z v) = lab T := by
  funext L
  cases L with
  | tag vw i l => exact update_of_ne (h (.tag vw i l)).symm _ _
  | mask vw j ct c => exact update_of_ne (h (.mask vw j ct c)).symm _ _
theorem lab_put (T : Table₀ D) (L : Label G) (d : Dig) : lab (L.put₀ T d) = update (lab T) L (some d) := by
  funext L'
  by_cases e : L' = L
  · subst e; rw [update_self]; cases L' <;> exact update_self ..
  · rw [update_of_ne e]
    cases L <;> cases L' <;> exact update_of_ne (by simpa using e) _ _
theorem key_put (T : Table₀ D) (L : Label G) (d : Dig) (c : Keyed G) : (L.put₀ T d).key c = T.key c := by
  cases L <;> exact update_of_ne (by simp) _ _
theorem seal_put (T : Table D) (L : Label G) (d : Dig) (c : Sealed G) : (L.put T d).seal c = T.seal c := by
  cases L <;> exact update_of_ne (by simp) _ _

/-! ## The relation -/
/-- The tables agree at all inputs but those of tags and masks, where the labels lead from one to the other. At most b labels are drawn, and no two are
equal. -/
structure Near (b : ℕ) (T : Table₀ D) (T' : Table D) : Prop where
  hash : ∀ y, T.hash y = T'.hash y
  cell : ∀ c, T.at c = T'.at c
  own : ∀ i d, T.key (.own i d) = T'.seal (.own i d)
  tag : ∀ vw i l, T'.seal (.tag vw i l) = (lab T (.tag vw i l)).bind fun d => T.key (.tag (min i l) (max i l) d)
  mask : ∀ vw j ct c i l, T'.seal (.mask vw j ct c i l) = (lab T (.mask vw j ct c)).bind fun d => T.key (.mask i l d)
  tags : ∀ i l d, T.key (.tag i l d) ≠ none → ∃ L, lab T L = some d
  masks : ∀ i l d, T.key (.mask i l d) ≠ none → ∃ L, lab T L = some d
  inj : ∀ L L' d, lab T L = some d → lab T L' = some d → L = L'
  size : {L | lab T L ≠ none}.encard ≤ b
namespace Near
variable {b b' : ℕ} {T : Table₀ D} {T' : Table D} (h : Near b T T')
include h
theorem mono (hb : b ≤ b') : Near b' T T' := { h with size := h.size.trans (Nat.cast_le.2 hb) }
/-- A change that leaves the labels, tags and masks as they are. -/
theorem frame {S : Table₀ D} {S' : Table D} (e : lab S = lab T) (e1 : ∀ i l d, S.key (.tag i l d) = T.key (.tag i l d))
    (e2 : ∀ i l d, S.key (.mask i l d) = T.key (.mask i l d)) (e3 : ∀ vw i l, S'.seal (.tag vw i l) = T'.seal (.tag vw i l))
    (e4 : ∀ vw j ct c i l, S'.seal (.mask vw j ct c i l) = T'.seal (.mask vw j ct c i l)) (hash : ∀ y, S.hash y = S'.hash y)
    (cell : ∀ c, S.at c = S'.at c) (own : ∀ i d, S.key (.own i d) = S'.seal (.own i d)) : Near b S S' :=
  ⟨hash, cell, own, fun _ _ _ => by simp only [e, e1, e3, h.tag], fun _ _ _ _ _ _ => by simp only [e, e2, e4, h.mask],
    fun i l d => by rw [e, e1]; exact h.tags i l d, fun i l d => by rw [e, e2]; exact h.masks i l d, e ▸ h.inj, e ▸ h.size⟩
theorem put_hash (y : Bytes) (v : Out) : Near b (update T (.inl y) (some v)) (update T' (.inl y) (some v)) := by
  refine h.frame (lab_update (by simp) _) (fun _ _ _ => update_of_ne (by simp) _ _) (fun _ _ _ => update_of_ne (by simp) _ _)
    (fun _ _ _ => update_of_ne (by simp) _ _) (fun _ _ _ _ _ _ => update_of_ne (by simp) _ _) (fun y' => ?_)
    (fun c => (update_of_ne (by simp) _ _).trans ((h.cell c).trans (up_ne (by simp) _).symm))
    fun i d => (update_of_ne (by simp) _ _).trans ((h.own i d).trans (up_ne (by simp) _).symm)
  by_cases e : y' = y
  · subst e; exact (update_self ..).trans (up_self (T := T') (.inl y') (some v)).symm
  · exact (update_of_ne (by simpa using e) _ _).trans ((h.hash y').trans (up_ne (by simpa using e) _).symm)
theorem at_update (c : Cell G) (v : c.Ans D) (c' : Cell G) :
    Table₀.at (update T (.inr (.inl c)) (some v)) c' = Table.at (update T' (Middle.cell c) (some v)) c' := by
  by_cases e : c' = c
  · subst e; exact (update_self ..).trans (up_self (T := T') (Middle.cell c') (some v)).symm
  · exact (update_of_ne (by simpa using e) _ _).trans ((h.cell c').trans (up_ne (by simpa using e) _).symm)
theorem put_cell {c : Cell G} (hc : ∀ L : Label G, c ≠ L.cell) (v : c.Ans D) :
    Near b (update T (.inr (.inl c)) (some v)) (update T' (Middle.cell c) (some v)) :=
  h.frame (lab_update (fun L => by simpa using hc L) _) (fun _ _ _ => update_of_ne (by simp) _ _) (fun _ _ _ => update_of_ne (by simp) _ _)
    (fun _ _ _ => update_of_ne (by simp) _ _) (fun _ _ _ _ _ _ => update_of_ne (by simp) _ _)
    (fun y => (update_of_ne (by simp) _ _).trans ((h.hash y).trans (up_ne (by simp) _).symm)) (h.at_update c v)
    fun i d => (update_of_ne (by simp) _ _).trans ((h.own i d).trans (up_ne (by simp) _).symm)
theorem put_own (i : Party G) (d v : Dig) : Near b (update T (.inr (.inr (.own i d))) (some v)) (update T' (sealed (.own i d)) (some v)) := by
  refine h.frame (lab_update (by simp) _) (fun _ _ _ => update_of_ne (by simp) _ _) (fun _ _ _ => update_of_ne (by simp) _ _)
    (fun _ _ _ => update_of_ne (by simp) _ _) (fun _ _ _ _ _ _ => update_of_ne (by simp) _ _)
    (fun y => (update_of_ne (by simp) _ _).trans ((h.hash y).trans (up_ne (by simp) _).symm))
    (fun c => (update_of_ne (by simp) _ _).trans ((h.cell c).trans (up_ne (by simp) _).symm)) fun i' d' => ?_
  by_cases e : i' = i ∧ d' = d
  · obtain ⟨rfl, rfl⟩ := e; exact (update_self ..).trans (up_self (T := T') (sealed (.own i' d')) (some v)).symm
  · exact (update_of_ne (by simpa using e) _ _).trans ((h.own i' d').trans (up_ne (by simpa using e) _).symm)
/-- A new label that differs from all old ones. -/
theorem put_label {L : Label G} (hL : lab T L = none) {d : Dig} (hd : ∀ L', lab T L' ≠ some d) : Near (b + 1) (L.put₀ T d) (L.put T' d) := by
  have old {L' d'} (e : lab T L' = some d') : lab (L.put₀ T d) L' = some d' := by
    rw [lab_put, update_of_ne (fun c => by rw [c, hL] at e; cases e), e]
  refine ⟨fun y => ?_, fun c => ?_, fun i d' => by rw [key_put, seal_put, h.own], fun vw i l => ?_, fun vw j ct c i l => ?_,
    fun i l d' c => ?_, fun i l d' c => ?_, fun L₁ L₂ d' e₁ e₂ => ?_, ?_⟩
  · cases L <;> exact (update_of_ne (by simp) _ _).trans ((h.hash y).trans (up_ne (by simp) _).symm)
  · cases L <;> exact h.at_update _ _ c
  · simp only [key_put, seal_put, h.tag, lab_put]
    by_cases e : .tag vw i l = L
    · subst e
      rw [update_self, hL, Option.bind_none, Option.bind_some]
      by_contra c
      exact (h.tags _ _ d (Ne.symm c)).elim hd
    · rw [update_of_ne e]
  · simp only [key_put, seal_put, h.mask, lab_put]
    by_cases e : .mask vw j ct c = L
    · subst e
      rw [update_self, hL, Option.bind_none, Option.bind_some]
      by_contra c
      exact (h.masks _ _ d (Ne.symm c)).elim hd
    · rw [update_of_ne e]
  · rw [key_put] at c; exact (h.tags i l d' c).imp fun _ => old
  · rw [key_put] at c; exact (h.masks i l d' c).imp fun _ => old
  · rw [lab_put] at e₁ e₂
    by_cases c₁ : L₁ = L <;> by_cases c₂ : L₂ = L
    · exact c₁.trans c₂.symm
    · rw [c₁, update_self] at e₁; rw [update_of_ne c₂, ← e₁] at e₂; exact (hd _ e₂).elim
    · rw [c₂, update_self] at e₂; rw [update_of_ne c₁, ← e₂] at e₁; exact (hd _ e₁).elim
    · rw [update_of_ne c₁] at e₁; rw [update_of_ne c₂] at e₂; exact h.inj _ _ _ e₁ e₂
  · refine le_trans (Set.encard_le_encard (t := insert L {L | lab T L ≠ none}) fun L' c => ?_) ((Set.encard_insert_le _ _).trans ?_)
    · by_cases e : L' = L
      · exact .inl e
      · rw [Set.mem_setOf_eq, lab_put, update_of_ne e] at c; exact .inr c
    · rw [Nat.cast_add_one]; gcongr; exact h.size
theorem put_tag {vw : Dig} {i l : Party G} {d : Dig} (hd : lab T (.tag vw i l) = some d) (v : Tag) :
    Near b (update T (.inr (.inr (.tag (min i l) (max i l) d))) (some v)) (update T' (sealed (.tag vw i l)) (some v)) := by
  have e : lab (update T (.inr (.inr (.tag (min i l) (max i l) d))) (some v)) = lab T := lab_update (by simp) _
  refine ⟨fun y => (update_of_ne (by simp) _ _).trans ((h.hash y).trans (up_ne (by simp) _).symm),
    fun c => (update_of_ne (by simp) _ _).trans ((h.cell c).trans (up_ne (by simp) _).symm),
    fun i d => (update_of_ne (by simp) _ _).trans ((h.own i d).trans (up_ne (by simp) _).symm), fun vw' i' l' => ?_,
    fun vw j ct c i l => ?_, fun i' l' d' c => ?_, fun i' l' d' c => ?_, e ▸ h.inj, e ▸ h.size⟩ <;> rw [e]
  · by_cases c : Label.tag vw' i' l' = .tag vw i l
    · cases c; rw [hd]; exact (up_self _ _).trans (by simp)
    · refine (update_of_ne (by simpa using c) _ _).trans ((h.tag vw' i' l').trans (Option.bind_congr fun d' c' => ?_))
      exact (up_ne₀ (fun q => by cases (by simpa using q : _ ∧ _ ∧ d' = d).2.2; exact c (h.inj _ _ _ c' hd)) _).symm
  · exact (update_of_ne (by simp) _ _).trans ((h.mask ..).trans (Option.bind_congr fun _ _ => (up_ne₀ (by simp) _).symm))
  · by_cases q : d' = d
    · exact ⟨_, q ▸ hd⟩
    · exact h.tags i' l' d' fun z => c ((update_of_ne (by simp [q]) _ _).trans z)
  · exact h.masks i' l' d' fun z => c ((update_of_ne (by simp) _ _).trans z)
theorem put_mask {vw j ct c} {d : Dig} (hd : lab T (.mask vw j ct c) = some d) (i l : Party G) (v : Masked) :
    Near b (update T (.inr (.inr (.mask i l d))) (some v)) (update T' (sealed (.mask vw j ct c i l)) (some v)) := by
  have e : lab (update T (.inr (.inr (.mask i l d))) (some v)) = lab T := lab_update (by simp) _
  refine ⟨fun y => (update_of_ne (by simp) _ _).trans ((h.hash y).trans (up_ne (by simp) _).symm),
    fun c => (update_of_ne (by simp) _ _).trans ((h.cell c).trans (up_ne (by simp) _).symm),
    fun i d => (update_of_ne (by simp) _ _).trans ((h.own i d).trans (up_ne (by simp) _).symm), fun vw i l => ?_,
    fun vw' j' ct' c' i' l' => ?_, fun i' l' d' c => ?_, fun i' l' d' c => ?_, e ▸ h.inj, e ▸ h.size⟩ <;> rw [e]
  · exact (update_of_ne (by simp) _ _).trans ((h.tag ..).trans (Option.bind_congr fun _ _ => (up_ne₀ (by simp) _).symm))
  · by_cases q : Sealed.mask vw' j' ct' c' i' l' = .mask vw j ct c i l
    · cases q; rw [hd]; exact (up_self _ _).trans (by simp)
    · refine (update_of_ne (by simpa using q) _ _).trans ((h.mask ..).trans (Option.bind_congr fun d' z => (up_ne₀ (fun w => ?_) _).symm))
      obtain ⟨rfl, rfl, rfl⟩ : i' = i ∧ l' = l ∧ d' = d := by simpa using w
      cases h.inj _ _ _ z hd; exact q rfl
  · exact h.tags i' l' d' fun z => c ((update_of_ne (by simp) _ _).trans z)
  · by_cases q : d' = d
    · exact ⟨_, q ▸ hd⟩
    · exact h.masks i' l' d' fun z => c ((update_of_ne (by simp [q]) _ _).trans z)
/-- A new label meets an old one with a chance of at most b 2^-512. -/
theorem mean_old : mean (unif Dig) (fun d => ind (∃ L, lab T L = some d)) ≤ b / 2 ^ 512 := by
  rw [← card_Dig]
  refine mean_unif_set {d | ∃ L, lab T L = some d} b (le_trans ?_ h.size)
  refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le (fun L => (lab T L).getD 0) _)
  rintro d ⟨L, e⟩
  exact ⟨L, by simp [e], by simp [e]⟩
end Near
theorem near_start : Near (D := D) 0 (fun _ => none) fun _ => none := by
  have e : lab (D := D) (fun _ => none) = fun _ => none := funext fun L => by cases L <;> rfl
  constructor <;> simp [e]
end RimeCapped.Levers.Any.Middle
