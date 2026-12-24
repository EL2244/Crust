import LargeTables.Witness.Frame.Parts
import LargeTables.Witness.Frame.Sizes
import LargeTables.Witness.Gates
import MoulinTables.Proof.Engine.Circuits

/-! # The frame of a row: four lanes in eight bits, batches of up to 576 and pair keys -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Function Classical LargeTables.Proof LargeTables.Proof.Lanes SeedEngine LargeTables.Run
open MoulinTables.Run (circuitsCounted)

section Shapes
variable {H σ : Type} [Fintype σ] (k : Ring H σ) (s₀ : σ) {z : ℕ} (zs : Fin z ↪ σ) (b : k.Lane)
/-- The shapes of a ring, for slot 1 and the slots of a bundle. -/
def shapes : Shaped → k.Shape
  | .laned => k.lanesOn univ | .plain => k.plainOn univ s₀ b | .lanes => k.lanesOn {s₀} | .one => k.plainOn {s₀} s₀ b | .whole => ⟨{s₀}, 0⟩
  | .traceless => k.tracelessOn {s₀} | .low => k.lowOn (univ.map zs)
omit [Fintype σ] in
theorem single_iff {P : Type} [Zero P] {m : σ → P} {E : P → Prop} : ((∀ s ∉ ({s₀} : Finset σ), m s = 0) ∧ E (m s₀)) ↔ ∃ y, E y ∧ m = Pi.single s₀ y := by
  refine ⟨fun h => ⟨_, h.2, funext fun s => ?_⟩, fun ⟨y, e, h⟩ => h ▸ ⟨fun s hs => Pi.single_eq_of_ne (by simpa using hs) _, by simpa using e⟩⟩
  by_cases e : s = s₀
  · simp [e]
  · rw [Pi.single_eq_of_ne e, h.1 s (by simpa using e)]
theorem shapes_within (m : σ → k.P) : (m ∈ (shapes k s₀ zs b .laned).domain ↔ ∀ s, ∃ x, m s = k.inn x) ∧
    (m ∈ (shapes k s₀ zs b .plain).domain ↔ ∃ a : k.A, ∀ s, m s = algebraMap _ _ a) ∧ (m ∈ (shapes k s₀ zs b .lanes).domain ↔ ∃ x, m = Pi.single s₀ (k.inn x)) ∧
    (m ∈ (shapes k s₀ zs b .one).domain ↔ ∃ a : k.A, m = Pi.single s₀ (algebraMap _ _ a)) ∧ (m ∈ (shapes k s₀ zs b .whole).domain ↔ ∃ y, m = Pi.single s₀ y) ∧
    (m ∈ (shapes k s₀ zs b .traceless).domain ↔ ∃ y, k.tr y = 0 ∧ m = Pi.single s₀ y) ∧ (m ∈ (shapes k s₀ zs b .low).domain ↔ ∀ s ∉ Set.range zs, m s = 0) := by
  have all {E : k.P → Prop} (z : E 0) : ((∀ s ∉ ({s₀} : Finset σ), m s = 0) ∧ ∀ s, E (m s)) ↔ ∃ y, E y ∧ m = Pi.single s₀ y :=
    (and_congr_right fun h => ⟨fun a => a s₀, fun a s => by
      by_cases e : s = s₀
      · exact e ▸ a
      · rw [h s (by simpa using e)]; exact z⟩).trans (single_iff s₀)
  refine ⟨k.laned_lanesOn.2 m, (k.plain_plainOn s₀ b).2 m, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shapes, k.mem_lanesOn, all (E := fun y => ∃ x, y = k.inn x) ⟨0, (map_zero _).symm⟩]
    exact ⟨fun ⟨_, ⟨x, e⟩, h⟩ => ⟨x, e ▸ h⟩, fun ⟨x, h⟩ => ⟨_, ⟨x, rfl⟩, h⟩⟩
  · rw [shapes, k.mem_plainOn (mem_singleton_self _)]
    refine (Iff.trans (by simp) (single_iff s₀ (m := m) (E := fun y => ∃ a : k.A, y = algebraMap k.A k.P a))).trans ?_
    exact ⟨fun ⟨_, ⟨x, e⟩, h⟩ => ⟨x, e ▸ h⟩, fun ⟨x, h⟩ => ⟨_, ⟨x, rfl⟩, h⟩⟩
  · rw [shapes, k.mem_whole]; simpa using single_iff s₀ (m := m) (E := fun _ => True)
  · rw [shapes, k.mem_tracelessOn b, all (E := fun y => k.tr y = 0) (map_zero _)]
  · rw [shapes, k.mem_lowOn]; simp only [mem_map, mem_univ, true_and, Set.mem_range]
end Shapes
/-- The points of the holders in K. -/
def pointsIn {H σ : Type} (k : Kind H σ) (φ : k.Λ ≃+* K) : Points H K := ⟨fun j => φ (algebraMap _ _ (k.pts.x j)), fun j l ne => by
  rw [← map_sub, ← map_sub]; exact ((k.pts.apart j l ne).map _).map _⟩
theorem slotIn {H σ : Type} (k : Kind H σ) (φ : k.Λ ≃+* K) (s : σ) : (pointsIn k φ).Slot (φ (algebraMap _ _ (k.slots.a s))) := fun j => by
  show IsUnit (φ _ - φ _)
  rw [← map_sub, ← map_sub]; exact ((k.slots.slot s j).map _).map _
/-- An injection between finite types, by their sizes. -/
def into (α β : Type) [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β := by simp) : α ↪ β := (Function.Embedding.nonempty_of_card_le h).some
/-- One point of each ring. -/
abbrev Four := GR 0 × GR 16 × GR 63 × Fq
variable {z : Size} (ok : z.Ok)
/-- Slot 1, and the slots of a bundle. -/
def slotOne : Fin z.κ := ⟨0, by have := ok.slots; omega⟩
def bundleSlots : Fin z.κz ↪ Fin z.κ := Fin.castLEEmb ok.slots.2.2.1
/-- The frame, with n names for weights and n positions in a stream. -/
@[reducible] def frame (chain : Bool) (n : ℕ) : Frame (large ok chain) where
  wide := circuitsCounted.1.choose
  narrow := circuitsCounted.2.1.choose
  kit := gatesExist.1.choose
  key := gatesExist.2.1.choose
  compare := gatesExist.2.2.choose
  σ := Fin z.κ
  base := slotOne ok
  bits := galoisKind (fits ok) 0
  short := galoisKind (fits ok) 16
  long := galoisKind (fits ok) 63
  res := residueKind (fitsQ ok)
  downS := galoisDown (fits ok) 16
  downL := galoisDown (fits ok) 63
  cut := galoisMap (fits ok) h1763
  up := ⟨upHom, fun _ y => up_el _ y, fun _ y => up_el _ y⟩
  first := (0 : Fin 4)
  only := ()
  K := K
  toK := (exists_toK (fits ok)).some
  ptsK := pointsIn _ (exists_toK (fits ok)).some
  enc := .refl K
  seed := exists_seed.some
  toQ := .refl Fq
  ptsQ := (residueRing (fitsQ ok)).pts
  slotsQ := (residueRing (fitsQ ok)).slots
  κz := z.κz
  zslot := bundleSlots ok
  most := 576
  sets := z.sets
  us := 576 * 64
  rhos := 144
  spot := into (Fin 576) (Fin z.sets × Fin z.κ × Fin 4) (by simpa using ok.room.1)
  uAt := into (Fin 576 × Fin 256) (Fin (576 * 64) × Fin 4)
  rhoAt := into (Fin 576) (Fin 144 × Fin 4)
  keys := z.keys
  keyAt := into Entry (Fin z.keys × Fin z.κ × Fin 4) (by simpa using ok.room.2.1)
  maskAt := into Bool (Fin z.κ × Fin 4) (by have := ok.slots; simp; omega)
  maskLane := into Bool (Fin 4)
  dealers r := arc ok (z.f + 1) ((z.f + 1) * (finSumFinEquiv r).val)
  top := 18
  nodeAt m := (m, slotOne ok)
  shown d := univ.filter fun j : Fin z.N => j.val < d + 1
  Key := Sym2 (Fin z.N)
  St := Fin n → Four
  Listed := Fin n → Four
  Dg := Fin 64 → Fin 256
  Mac := Fin 256 → ZMod 2
  A := Fin n
  B := Unit
  members k := univ.filter (· ∈ k)
  shapeB := shapes _ (slotOne ok) (bundleSlots ok) (0 : Fin 4)
  shapeS := shapes _ (slotOne ok) (bundleSlots ok) (0 : Fin 4)
  shapeL := shapes _ (slotOne ok) (bundleSlots ok) (0 : Fin 4)
  shapeQ := shapes _ (slotOne ok) (bundleSlots ok) ()

variable (chain : Bool) (n : ℕ)
theorem frame_ok : (frame ok chain n).Ok := by
  have hh := ok.holders; have hp := ok.panels; have hs := ok.slots
  have σ : Fintype.card (frame ok chain n).σ = z.κ := Fintype.card_fin _
  have f' : (frame ok chain n).setting.f' = z.f + z.κ - 1 := by show z.f + Fintype.card (Fin z.κ) - 1 = _; rw [Fintype.card_fin]
  have shown {d : ℕ} (h : d < z.N) : #((frame ok chain n).shown d) = d + 1 := Fin.card_filter_val_lt.trans (min_eq_right h)
  have within (ρ h) : ((frame ok chain n).shape ρ h).used = (match h with | .laned | .plain | .low => univ | _ => {(frame ok chain n).base}) ∧
      ∀ m, m ∈ ((frame ok chain n).shape ρ h).domain ↔ (frame ok chain n).Within ρ m h := by
    cases ρ <;> refine ⟨by cases h <;> rfl, fun m => ?_⟩ <;>
      obtain ⟨a, b, c, d, e, f, g⟩ := shapes_within _ (frame ok chain n).base (frame ok chain n).zslot _ m <;> cases h
    exacts [a, b, c, d, e, f, g, a, b, c, d, e, f, g, a, b, c, d, e, f, g, a, b, c, d, e, f, g]
  refine ⟨⟨circuitsCounted.1.choose_spec.1, circuitsCounted.2.1.choose_spec.1, gatesExist.1.choose_spec.1, gatesExist.2.1.choose_spec.1,
    gatesExist.2.2.choose_spec.1⟩, ⟨?_, fun ρ => ⟨within ρ .laned, within ρ .plain⟩, fun a b e => congrArg Prod.fst e, shown (by show z.f < z.N; omega), ?_⟩,
    ⟨hh.2.2.2.1, by show 2 ≤ z.T; omega, ?_, slotIn _ _ _, ⟨rfl, rfl⟩, fun y b => up_out y b, hs.2.2.2⟩, within, ⟨rfl, fun y => (ZMod.natCast_zmod_val _).symm,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun a => map_intCast (red h1763) a, ⟨fun r => card_arc ok (by omega) _, by show z.f + 1 ≤ 127; omega⟩, ?_⟩
  · rw [f']; exact hh.1.trans_eq (Fintype.card_fin _).symm
  · rw [f']; exact shown (by omega)
  · show ∀ T ∈ [z.T, z.T₁, z.T₂], z.f + Fintype.card (Fin z.κ) ≤ T
    simp only [Fintype.card_fin, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega
  · rw [f', σ, shown (by omega)]; omega
theorem frame_sized : (frame ok chain n).Sized := by
  refine ⟨?_, ?_, cardK, (galoisKind_spec (fits ok) 0).1, (galoisKind_spec (fits ok) 16).1, (galoisKind_spec (fits ok) 63).1, (residueKind_spec (fitsQ ok)).1, by norm_num⟩
  · show Fintype.card (Fin 64 → Fin 256) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (pow_mul 2 8 64).symm
  · show Fintype.card (Fin 256 → ZMod 2) = _
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
theorem frame_capped : Capped (frame ok chain n) := by
  have hh := ok.holders; have hs := ok.slots
  obtain ⟨-, w1, ⟨w2, -, w3⟩, w4⟩ := circuitsCounted.1.choose_spec
  obtain ⟨-, n1, ⟨n2, -, n3⟩, n4⟩ := circuitsCounted.2.1.choose_spec
  obtain ⟨-, k1, ⟨k2, -, k3⟩, ⟨k4, -, k5⟩, k6, k7⟩ := gatesExist.1.choose_spec
  obtain ⟨-, y1, ⟨y2, -, y3⟩, y4⟩ := gatesExist.2.1.choose_spec
  obtain ⟨-, c1, -, c2⟩ := gatesExist.2.2.choose_spec
  refine ⟨⟨w1.trans (by norm_num), n1.trans (by norm_num), k1, y1.trans_le (by norm_num)⟩, ⟨w2.trans (by norm_num), n2.trans (by norm_num), k2,
    k4.trans (by norm_num), y2.trans (by norm_num), c1.trans (by norm_num)⟩, ⟨fun g => (w3 g).1.trans (by norm_num), fun g => (n3 g).1.trans (by norm_num),
    fun g => (k3 g).1, fun g => (k5 g).1, fun g => (y3 g).1, fun g => (c2 g).1⟩, ⟨fun b => (w4 b).1.trans (by norm_num), fun b => (n4 b).1.trans (by norm_num),
    k6, k7, y4⟩, ⟨by norm_num, ok.room.2.2.1, by norm_num, by norm_num, ok.room.2.2.2, by show z.κz ≤ 32; omega, (Fintype.card_fin _).trans_le (by omega),
    by show z.T ≤ 128; omega, by norm_num⟩, ?_⟩
  have g (m) : (galoisKind (fits ok) m).w ≤ 8 ∧ Fintype.card (galoisKind (fits ok) m).Lane ≤ 4 ∧ (galoisKind (fits ok) m).d ≤ 32 ∧ (galoisKind (fits ok) m).ℓ ≤ 256 :=
    ⟨le_rfl, (Fintype.card_fin 4).le, (galoisKind_spec (fits ok) m).2.2.1.le, (galoisKind_spec (fits ok) m).2.2.2.le⟩
  rintro (_ | _ | _ | _)
  exacts [g 0, g 16, g 63, ⟨show 1 ≤ 8 by norm_num, Fintype.card_unit.trans_le (by norm_num), (residueKind_spec (fitsQ ok)).2.2.1.trans_le (by norm_num),
    (residueKind_spec (fitsQ ok)).2.2.2.trans_le (by norm_num)⟩]
theorem frame_depth (X : (frame ok chain n).Rules) {o P} (e : X.program o = some P) : P.depth ≤ 282 := by
  obtain ⟨-, -, ⟨-, w, -⟩, -⟩ := circuitsCounted.1.choose_spec
  obtain ⟨-, -, ⟨-, v, -⟩, -⟩ := circuitsCounted.2.1.choose_spec
  obtain ⟨-, -, ⟨-, k₁, -⟩, ⟨-, k₂, -⟩, -⟩ := gatesExist.1.choose_spec
  obtain ⟨-, -, ⟨-, y, -⟩, -⟩ := gatesExist.2.1.choose_spec
  obtain ⟨-, -, c, -⟩ := gatesExist.2.2.choose_spec
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
  cases o <;> simp only [Frame.sketch] at hs <;> (try split_ifs at hs) <;> cases hs
  all_goals first
    | (show max _ _ + 5 ≤ 282; exact Nat.add_le_add_right (max_le (w.trans (by norm_num)) (v.trans (by norm_num))) 5)
    | (show _ + _ + 3 ≤ 282; exact Nat.add_le_add_right ((Nat.add_le_add k₁ k₂).trans (by norm_num)) 3)
    | (show _ + 6 ≤ 282; exact Nat.add_le_add_right (y.trans (by norm_num)) 6)
    | (show _ + 3 ≤ 282; exact Nat.add_le_add_right (c.trans (by norm_num)) 3)

end LargeTables.Witness
