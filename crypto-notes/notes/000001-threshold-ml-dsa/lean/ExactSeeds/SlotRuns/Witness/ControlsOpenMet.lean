import ExactSeeds.SlotRuns.Witness.ControlsOpen
import ExactSeeds.SlotRuns.Proof.Premises
/-! # The control on `x₀` at the sizes of the design -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine Open
variable {Γ : Profile} {κ : ℕ} {C : Finset (Fin Γ.N)}

/-- A valid profile with the design's test slots, two or more slots, and at most `f` corrupt holders. -/
structure TwoSlots (Γ : Profile) (κ : ℕ) (C : Finset (Fin Γ.N)) : Prop where
  (valid : Γ.Valid) (design : Γ.σ = design) (two : 2 ≤ κ) (room : Γ.N + κ ≤ 256) (few : #C ≤ Γ.f)
/-- An engine at the sizes of the design on `κ` slots that meets all premises and admits all layouts. -/
structure Unpacked (G : Engine Γ) (κ : ℕ) (C : Finset (Fin Γ.N)) : Prop where
  (fits : G.Fits C (q ^ 11)) (sized : G.Sized) (most : G.most = 2 ^ 16) (kappa : G.kappa = κ) (admits : ∀ L, G.admits L)
theorem TwoSlots.engine (h : TwoSlots Γ κ C) : ∃ G : Engine Γ, Unpacked G κ C := by
  obtain ⟨G, z, most, -, -, k, -, -, -, all, -, -, -, -, fits⟩ := Proof.premisesMet Γ κ false false false false h.valid h.design
    (by have := h.two; omega) h.room nofun nofun
  obtain ⟨U, fits⟩ := fits C h.few
  exact ⟨{ G with plus := U }, fits, ⟨z.two, z.short, z.long, z.digest, z.mac, z.most⟩, most, k, all⟩
theorem TwoSlots.count (h : TwoSlots Γ κ C) (P : Part) : 1 < Γ.σ.count P := by rw [h.design]; cases P <;> decide
theorem TwoSlots.online (h : TwoSlots Γ κ C) : ∃ O : Finset (Fin Γ.N), #O = Γ.T := by
  obtain ⟨O, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin Γ.N))) (n := Γ.T) (by have := h.valid.online; simp; omega)
  exact ⟨O, e⟩
variable {G : Engine Γ}
theorem Unpacked.slots (e : Unpacked G κ C) (h : TwoSlots Γ κ C) : ∃ n n' : G.Sl, n ≠ n' :=
  Fintype.exists_pair_of_one_lt_card (h.two.trans_eq e.kappa.symm)
/-- A view of an attempt with the layout `L` and the weights `w`. -/
def seenOn (L : G.Lay) (w : (c : Rg) → G.Wt c) : G.Seen :=
  ⟨(0, 0), (0, 0), (0, 0), (0, 0), Classical.arbitrary _, L, fun _ => G.base, [], 0, ∅, 0, w, 0⟩
/-- A view of a run on `k` attempts under the online set `O`, which holds `s` on each attempt. -/
def sightOn (O : Finset G.H) (k : ℕ) (s : G.Seen) : G.Sight :=
  ⟨⟨[], O, ∅, (List.range k).map ((0, ·)), [(0, 0)], false⟩, ⟨[], []⟩, [], 0, 0, Classical.arbitrary _, s.wt, fun _ => s⟩
/-- The layout with the wires modulo `p` of each test slot in the slot `g`, and all others in the first slot. -/
def shortOn (g : PerSlot G.Sl) : Layout G.Sl := ⟨fun _ _ => G.base, g, g, fun _ _ => G.base, fun _ _ => G.base, fun _ => G.base, fun _ => G.base,
  fun _ => G.base⟩
/-- Some coins give a row a weight other than zero. -/
theorem weight_ne (V : G.Valid) (z : G.Sized) (x : Seat Γ.σ) : ∃ w, G.weight .short w (.shift x) ≠ 0 := by
  by_contra! all
  have := V.weights false .first .short (Pi.single (.shift x) 1) (fun e => by simpa using congrFun e (.shift x)) fun y n => (n trivial).elim
  rw [funext fun w => ind_pos (sum_eq_zero fun y _ => ?_), mean_const, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul,
    z.short] at this
  · exact absurd this (by norm_num)
  · by_cases e : y = .shift x
    · rw [e, all, zero_mul]
    · rw [Pi.single_eq_of_ne e, map_zero, map_zero, mul_zero]
/-- Some coin modulo `p` meets no node. -/
theorem coin_exists (z : G.Sized) : ∃ y, ¬ SeedEngine.Meets (G.node .short) y := by
  by_contra! all
  have := (card_le_card (show univ ⊆ (range 15).image (G.node .short) from fun y _ => by
    obtain ⟨m, hm, e⟩ := all y
    exact mem_image.2 ⟨m, mem_range.2 hm, (sub_eq_zero.1 (by simpa using e)).symm⟩)).trans card_image_le
  rw [card_univ, z.short] at this
  exact absurd this (by norm_num)

/-- **The premises of the control on `x₀` can be met.** Under a profile that folds there are an engine at the sizes of the design, a view that
opens modulo `p` in two slots with coins that meet no node, and two lists of values with the same left factors in one slot and another left
factor in the second. -/
theorem one_mask_met (h : TwoSlots Γ κ C) (slow : Γ.fast = false) : ∃ G : Engine Γ, Unpacked G κ C ∧ ∀ t₀, ∃ (u : G.Sight) (a : Fin G.most)
    (n n' : G.Sl) (d d' : Dealt G) (p : Product Γ.σ .short), n ≠ n' ∧ #u.req.O = Γ.T ∧ u.Holds t₀ a (.opened .short n) ∧
      u.Holds t₀ a (.opened .short n') ∧ (∀ i, ¬ SeedEngine.Meets (G.node .short) ((u.seen a).z .short i)) ∧
      (∀ p, (u.seen a).lay.1.Has .short p n → left .short n (u.seen a) (d.at none) p = left .short n (u.seen a) (d'.at none) p) ∧
      (u.seen a).lay.1.Has .short p n' ∧ left .short n' (u.seen a) (d.at none) p ≠ left .short n' (u.seen a) (d'.at none) p := by
  obtain ⟨G, e⟩ := h.engine
  obtain ⟨n, n', ne⟩ := e.slots h
  obtain ⟨O, hO⟩ := h.online
  let x (P : Part) : Seat Γ.σ := ⟨P, 0, (h.count P).le⟩
  obtain ⟨w, hw⟩ := weight_ne e.fits.engine e.sized (x .kept)
  obtain ⟨z, hz⟩ := coin_exists e.sized
  let s : G.Seen := { seenOn ⟨shortOn fun P _ => if P = .kept then n' else n, e.admits _⟩ (update (Classical.arbitrary _) .short w) with
    z := fun | .short => fun _ => z | _ => 0 }
  refine ⟨G, e, fun t₀ => ⟨{ sightOn O 1 s with view := [.tops 0, .shifts 0, .marks 0, .shifts 0, .marks 0], sub := G.levels true },
    ⟨0, e.most ▸ Nat.two_pow_pos 16⟩, n, n', ⟨0, 0⟩, ⟨fun | .short => (fun | .a _ .kept .. => 1 | _ => 0) | _ => 0, 0⟩,
    .inr ⟨x .kept, (0 : Fin 24)⟩, ne, hO,
    open_exists slow t₀ (sightOn O 1 s) rfl nofun _ _ _ (c := .short) nofun ⟨.inr ⟨x .low, (0 : Fin 24)⟩, rfl⟩,
    open_exists slow t₀ (sightOn O 1 s) rfl nofun _ _ _ (c := .short) nofun ⟨.inr ⟨x .kept, (0 : Fin 24)⟩, rfl⟩, fun _ => hz, ?_, rfl,
    left_shift_ne s n' (by simpa [s, seenOn] using hw) (show (0 : Fp) ≠ 1 by decide)⟩⟩
  rintro (_ | ⟨⟨_ | _ | _, j⟩, i⟩) hp
  exacts [rfl, rfl, absurd hp ne.symm, rfl]
/-- Three holders with one corrupt, all online, on two slots are such a case. -/
theorem twoSlots_folds : ∃ Γ C, TwoSlots Γ 2 C ∧ Γ.fast = false ∧ Γ.f = 1 ∧ #C = 1 :=
  ⟨⟨3, 1, 3, 3, 2, design, false, false, false, false, false, fun O _ P => O ⊆ P⟩, {0}, ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp,
    fun O _ => ⟨subset_rfl, fun _ _ _ _ h p p' => lt_of_lt_of_le (by rw [h]; simp) (card_le_card (subset_inter p p'))⟩, by simp⟩,
    rfl, le_rfl, by simp, by simp⟩, rfl, rfl, rfl⟩
/-- Four holders with one corrupt, all online and with checks that do not fold, are another. -/
theorem twoSlots_fast : ∃ Γ C, TwoSlots Γ 2 C ∧ Γ.fast = true ∧ Γ.f = 1 ∧ #C = 1 :=
  ⟨⟨4, 1, 4, 4, 2, design, false, false, true, false, false, fun O _ P => O ⊆ P⟩, {0}, ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp,
    fun O _ => ⟨subset_rfl, fun _ _ _ _ h p p' => lt_of_lt_of_le (by rw [h]; simp) (card_le_card (subset_inter p p'))⟩, by simp⟩,
    rfl, le_rfl, by simp, by simp⟩, rfl, rfl, rfl⟩
end ExactSeeds.SlotRuns.Witness
