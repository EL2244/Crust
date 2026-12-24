import ExactSeeds.SlotBatch.Statement.Table
import ExactSeeds.SlotBatch.Proof.Layout
/-! # The carried coefficients that the wires of a batch read -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Table
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire)
open SeedEngine.Proof.Plain (merge_isSome single_isSome)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {T : Fin D.n × Fin 1280 → Prop} {k k' : SeedEngine.Kind D.base.H D.base.σ}
/-- The wire reads carried coefficients of the set `T` only. -/
structure Within (T : Fin D.n × Fin 1280 → Prop) (w : D.setting.Wire k) : Prop where
  reads : ∀ s c e, (w.carried s c e).isSome → s = .large ∧ T c

theorem Within.add {w w' : D.setting.Wire k} (h : Within T w) (h' : Within T w') : Within T (w.add w') :=
  ⟨fun s c e x => (merge_isSome x).elim (h.1 s c e) (h'.1 s c e)⟩
theorem Within.map {w : D.setting.Wire k} (h : Within T w) (m : D.setting.Replies → k.Map k') : Within T (w.map m) :=
  ⟨fun s c e x => h.1 s c e (by simpa [Wire.map] using x)⟩
theorem within_public (c : D.setting.Replies → k.W) : Within T (Wire.public' (G := D.setting) D.base.base c) :=
  ⟨fun _ _ _ h => by simp [Wire.public'] at h⟩
theorem within_seeds (g) : Within T (Wire.seeds (G := D.setting) (k := k) D.base.base g) := ⟨fun _ _ _ h => by simp [Wire.seeds] at h⟩
theorem within_linear {α : Type} [Fintype α] {w : α → D.setting.Wire k} (h : ∀ a, Within T (w a)) (c z) :
    Within T (linear w c z) := by
  unfold linear
  induction (univ : Finset α).toList with
  | nil => exact within_public _
  | cons a l ih => exact ((h a).map _).add ih
theorem within_kept (p o) : Within T (Design.kept p o) := (within_seeds _).add (within_public _)
variable (y : D.Order)
theorem within_column (c) : Within T (column y c) := within_seeds _
theorem within_rows (s c z) : Within T (rows y s c z) := within_linear (fun x => within_column y (s, x)) _ _
theorem within_bit (ρ x) : Within T (bitWire y ρ x) := within_linear (fun a => by split <;> exact within_kept ..) _ _
theorem within_part (Q i t) : Within T (partWire y Q i t) := within_rows y _ _ _
theorem within_power (u l e) : Within T (powerWire y u l e) := by
  unfold powerWire
  split_ifs
  exacts [within_public _, within_linear (fun v : Use => within_rows y (.digit v) _ _) _ _, within_kept _ _]
theorem within_drawn (l) : Within T (drawnWire (D := D) l) := within_seeds _
theorem within_leader (l d i) : Within T (leaderBit y l d i) := within_seeds _
theorem within_out (s x w) (h : outWire y s x = some w) : Within T w := by
  replace h := (Option.ite_none_right_eq_some.1 h).2
  unfold outForm at h
  split at h
  · cases h; exact (within_part ..).map _
  · cases h; exact (within_part ..).map _
  · split_ifs at h
    cases h
    exact ((within_drawn _).add (within_public _)).add (within_seeds _)
  · cases h; exact (within_linear (fun _ => within_power ..) _ _).map _
  · cases h; exact (within_rows ..).map _
  · cases h; exact ((within_rows ..).add (within_public _)).map _
  · cases h; exact within_bit ..
  · cases h; exact within_bit ..
  · cases h; exact within_bit ..
  · cases h
theorem within_side (ι) : Within T (side y ι) := by
  obtain ⟨_, c | l, rfl⟩ := ι <;> simp only [side] <;> split_ifs
  exacts [((within_column ..).map _).add (within_public _), within_public _, (within_drawn _).add (within_public _),
    within_public _]
theorem within_nonce (x) : Within (fun c => c = x ∧ Carries y x) (nonceWire y x) := by
  unfold nonceWire
  dsimp only
  split_ifs with c
  · exact ⟨fun s c' e h => by cases single_isSome (G := D.setting) h; exact ⟨rfl, rfl, c⟩⟩
  all_goals exact within_part ..
/-- A difference reads the carried coefficients of its attempt only. -/
theorem within_diff (l : Fin D.n) : Within (fun c => c.1.val = l / 1536 ∧ Carries y c) (diffWire y l) :=
  (within_linear (fun _ => ⟨fun s c e h => let ⟨a, b, d⟩ := (within_nonce y _).1 s c e h; ⟨a, b ▸ rfl, b ▸ d⟩⟩) _ _).add
    (within_rows ..)

variable {y}
/-- A carried coefficient has an address, in the slot of its attempt. -/
theorem reads_carried (near : ∀ p ∈ y.r.attempts, p.1.2 < D.n ∧ p.2.2 < D.n) {x} (hx : Carries y x) :
    ∃ a, (program y).reads .large x = some a ∧ a.slot = y.slots.carried x.1 := by
  have mem : y.r.attempts.getD x.1 default ∈ y.r.attempts := by
    rw [List.getD_eq_getElem _ _ hx.1]
    exact List.getElem_mem _
  have : ∃ a, address y x = some a := ⟨_, dif_pos (by split_ifs; exacts [(near _ mem).1, (near _ mem).2])⟩
  obtain ⟨a, ha⟩ := this
  exact ⟨_, congrArg (Option.map _) ((if_pos ⟨rfl, hx⟩).trans ha), rfl⟩
theorem Within.placed {w : D.setting.Wire k} (h : Within T w) {t : D.base.σ} {b : Prop}
    (reads : ∀ c, T c → ∃ a, (program y).reads .large c = some a ∧ a.slot = t) : (program y).Placed b (inSlot t w) :=
  ⟨fun s c e x => by obtain ⟨rfl, m⟩ := h.1 s c e x; exact reads c m, fun _ l => l.elim⟩
theorem Within.free {w : D.setting.Wire k} (h : Within (fun _ => False) w) (t : D.base.σ) {b : Prop} :
    (program y).Placed b (inSlot t w) := h.placed nofun
end ExactSeeds.SlotBatch.Prep.Proof.Table
