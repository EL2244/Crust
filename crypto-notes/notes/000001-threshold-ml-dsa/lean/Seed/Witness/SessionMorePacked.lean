import Seed.Witness.SessionFrame
/-! # The session's premises at 128 parties, with f + 1 values in each column -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Seed.Session
variable {F S U V P : Type} [Field F] (p : Setup F S U V P) [Fintype F] [Fintype V]

/-- The entries of the dealers in M alone. -/
def restrict (M : Finset F) : Entries p →ₗ[F] (M → Pairs p) where
  toFun y j v := y v j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- A layout exists as soon as the f + 1 rows of c columns have room for the pads and masks of M. -/
theorem exists_layout {f c : ℕ} (M : Finset F) (h : #M * Module.finrank F (Pairs p) ≤ (f + 1) * c) :
    ∃ (a : Entries p →ₗ[F] (Fin (f + 1) → Fin c → F)) (b : (Fin (f + 1) → Fin c → F) → Entries p),
      ∀ y : Entries p, (∀ v, ∀ j ∉ M, y v j = 0) → b (a y) = y := by
  obtain ⟨e, he⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := M → Pairs p)
    (M' := Fin (f + 1) → Fin c → F)).1 (by simpa [Module.finrank_pi_fintype] using h)
  refine ⟨e ∘ₗ restrict p M, fun x v j => if hj : j ∈ M then Function.invFun e x ⟨j, hj⟩ v else 0, fun y hy => ?_⟩
  funext v j
  simp only [LinearMap.comp_apply, Function.leftInverse_invFun he _]
  split_ifs with hj
  · rfl
  · exact (hy v j hj).symm

variable (Pr K : Type) [Fintype K] [Nonempty K] (k c : ℕ)
/-- The frame of the first witness with c columns, which hold the entries of the dealers alone. -/
def packed (attempt : Pr → S) (point : Pr → F) : Frame p Pr (plainKinds K) K (Weights p k) (Fin c) k where
  attempt := attempt
  point := point
  seed _ := ()
  lasting _ := choice ‹_›
  coins _ _ _ _ := choice ‹Nonempty K›
  base :=
    { run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk, fileId := fun c h x => (c, h, x)
      echoed := Prod.mk, slice := id, root := id, longKey := fun _ => ()
      kem := ⟨fun _ => ((), ()), fun _ c => (c, c), fun _ c => c⟩
      check := fun g => hankel k g ∘ₗ (rowVec p).toLinearMap
      streamed := fun s M i => pick (p.f s) (M.erase i), low := pick
      decCoin := fun s => decoder (p.f s), decShown := fun s _ => decoder (p.f s), decCol := fun s _ => decoder (p.f s)
      flat := fun s M => if h : #M * Module.finrank F (Pairs p) ≤ (p.f s + 1) * c then
        (exists_layout p M h).choose else 0
      unflat := fun s M => if h : #M * Module.finrank F (Pairs p) ≤ (p.f s + 1) * c then
        (exists_layout p M h).choose_spec.choose else 0 }

variable {p Pr K k c} [Fintype Pr] [Fintype S] [Fintype U] [Fintype P]
theorem packed_ok {attempt : Pr → S} {point : Pr → F} {N B : ℕ} {ε : ℝ} (hp : p.Ok N ε)
    (hq : ∀ s, 2 * p.f s + 1 ≤ p.T s ∧ #(p.committee s) + p.f s < 2 * p.T s ∧
      (#(p.committee s)).choose (p.f s + 2) ≤ B)
    (hpt : ∀ π, point π ∈ p.committee (attempt π)) (hs : ∀ s (l l' : Fin (p.f s + 1)), (l.val : F) = l'.val → l = l')
    (hc : ∀ s, #(p.committee s) * Module.finrank F (Pairs p) ≤ (p.f s + 1) * c) :
    (packed p Pr K k c attempt point).Ok N B ε (1 / Fintype.card F ^ k) where
  setup := hp
  quorum := hq
  point := hpt
  exact r i j := ⟨fun _ _ _ _ c hc => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl, rfl⟩
  check := ⟨by positivity, fun d y hd => le_of_eq (by
    exact hankelUniversal F k (k + rowLen p) (rowLen p) (by omega) (rowVec p d) y (by simpa using hd))⟩
  streamed s M i hi hf := pick_spec (by rw [card_erase_of_mem hi]; omega)
  low _ _ h := pick_spec h
  sound s _ := ⟨decoder_sound _, decoder_sound _, decoder_sound _⟩
  slots := hs
  flat s M hM y h1 _ := by
    have h := (Nat.mul_le_mul_right _ (card_le_card hM)).trans (hc s)
    simp only [packed, dif_pos h]
    exact (exists_layout p M h).choose_spec.choose_spec y h1

theorem card_pts128 : #(pts 128) = 128 := by
  rw [pts, card_image_of_injOn, card_range]
  intro i hi j hj e
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  simp only [coe_range, Set.mem_Iio] at hi hj
  omega
/-- 128 parties with f = 42 and T = 86 meet the premises, with 36 rows in the check and 3 columns for each value of a
party's pads and masks, since 128 ≤ 3 · 43. -/
theorem largest_ok (n : ℕ) (row : U → V) (keyed : V → Prop) :
    (packed (sized 128 42 86 row keyed) (pts 128 × Fin n) Key 36
      (3 * Module.finrank Zp (Pairs (sized 128 42 86 row keyed))) (fun _ => ()) fun π => π.1.val).Ok
      128 (Nat.choose 128 44) (1 / 3329 ^ 21) (1 / 3329 ^ 36) := by
  have := packed_ok (p := sized 128 42 86 row keyed) (Pr := pts 128 × Fin n) (K := Key) (k := 36)
    (c := 3 * Module.finrank Zp (Pairs (sized 128 42 86 row keyed)))
    (attempt := fun _ => ()) (point := fun π => π.1.val) (N := 128) (B := Nat.choose 128 44) (ε := 1 / 3329 ^ 21)
    ⟨by positivity, fun _ => ⟨fun h => by
      obtain ⟨i, hi, e⟩ := mem_image.1 h
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
      have := mem_range.1 hi
      omega, card_pts128.le, (by omega : 42 < 86)⟩, (text_ok row keyed).2.2⟩
    (fun _ => ⟨(by omega : 2 * 42 + 1 ≤ 86), by change #(pts 128) + 42 < 2 * 86; rw [card_pts128]; omega,
      by change (#(pts 128)).choose (42 + 2) ≤ _; rw [card_pts128]⟩) (fun π => π.1.2)
    (fun _ l l' e => by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      have h : l.val < 42 + 1 := l.2
      have h' : l'.val < 42 + 1 := l'.2
      exact Fin.ext (by omega))
    fun _ => by change #(pts 128) * _ ≤ (42 + 1) * _; rw [card_pts128]; omega
  simpa only [ZMod.card, Nat.cast_ofNat] using this
end Seed.Witness.Session
