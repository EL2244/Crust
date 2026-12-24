import OutsideTables.Witness.Controls.SumsTokens
import OutsideTables.Witness.Rings

/-! # The premises of the controls on sums can be met -/
noncomputable section
namespace OutsideTables.Wire.Controls.Sums
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Row Fp Kit prime statistic index)
open MoulinCores (bits)
open OutsideTables.Witness (row row_ok)
open Witness (Four Six basis six circ circ_onto card_six)

/-- A kit with zero pieces and `E_hi = 0` is refused at the index `j` for some `E_lo`. -/
theorem refused (m : ℕ) (j : ℤ) : ∃ e, ¬ (⟨⟨0, 0⟩, 0, (e, 0)⟩ : Kit m).Passes .three j := by
  refine ⟨2 ^ 15 * ((j + 5) % 128).toNat, ?_⟩
  have c : (⟨⟨0, 0⟩, 0, (2 ^ 15 * ((j + 5) % 128).toNat, 0)⟩ : Kit m).cell .three = ((j + 5) % 128).toNat := by
    have z : MoulinTables.scaledSum (0 : Fin m → Fp × Fp) 0 = 0 := by simp [MoulinTables.scaledSum, MoulinTables.scaled]
    simp only [Kit.cell, z, zero_add, add_zero, Row.cells]
    rw [ZMod.val_cast_of_lt (by omega)]; omega
  simp only [Kit.Passes, c, Row.cells, Row.k₀]
  omega
theorem circ_one : Injective (circ ((1, 0) : Four × Four)) := fun a b e =>
  basis.equivFun.injective (by simpa [circ, six] using congrArg Prod.fst e)

/-- Witness: with three helpers of which one is corrupt, three signers of which two are corrupt, the fields of proofs/outside-tables.md, any key and any pick, some items, oracles and
a list of six positions, not shown to come from a run, meet the premises of the controls on sums together. All attempts have the same keepers, a corrupt
one and an honest one, the first position passes on its true number and the others are refused, and each value of `λ` is a sum `∑ c_j y_j` over four known values. -/
theorem sums_met (key : Key) (π : Pick) : ∃ (p : Profile) (R : Rings p) (s : Scene R) (g : Tables R) (l : Listing p) (t t₀ : p.Place) (y : Fin 4 → R.L),
    p.M = 3 ∧ p.T = 3 ∧ #s.C = 1 ∧ #s.Cs = 2 ∧ s.key = key ∧ Fintype.card R.K = 2 ^ 256 ∧ Fintype.card R.L = prime ^ 4 ∧ Fintype.card R.Tok = prime ^ 6 ∧
    Fine s.C s.C' s.Cs R (bits 256) (1 / prime ^ 4) ∧ #l.signers = p.T ∧ l.items.Nodup ∧ l.positions.length = 6 ∧ (l.signers \ s.Cs).Nonempty ∧
    (∀ i < 6, s.Has (l.at i).kit ∧ p.keeper (.attempt (l.at i).attempt) = p.keeper (.attempt (l.at 0).attempt) ∧
      s.verdict (l.at i).kit (s.number (l.at i) π.chal) = decide (i = 0)) ∧
    p.keeper (.attempt (l.at 0).attempt) t ∈ s.C ∧ p.keeper (.attempt (l.at 0).attempt) t₀ ∉ s.C ∧ (g .locks).2 ≠ 0 ∧
    (∀ κ t b, (g (.guards κ)).2.2 t b ≠ 0) ∧ Injective (R.circ ((g (.guards 0)).1.2 t)) ∧ ∀ x, ∃ c : Fin 4 → Fp, x = ∑ j, c j • y j := by
  let p := row 2 1 3 3 2 3 8
  obtain ⟨R₀, -, cK, -, -, ok⟩ := Witness.rings_exist p 0 (by decide) (by decide)
  have cL : Fintype.card Four = prime ^ 4 := by rw [← Nat.card_eq_fintype_card, GaloisField.card prime 4 (by norm_num)]
  have cT : @Fintype.card Six (.ofFinite _) = prime ^ 6 := (@Nat.card_eq_fintype_card _ (.ofFinite _)).symm.trans card_six
  let R : Rings p := { R₀ with
    L := Four, Tok := Six, fieldL := inferInstance, finL := inferInstance, alg := inferInstance, groupT := inferInstance, finT := .ofFinite _
    modT := inferInstance, circ := circ }
  have ok' : R.Ok (bits 256) (1 / prime ^ 4) := ⟨ok.senders, ok.apart, ok.one, (algebraMap Fp Four).injective, circ_onto, ok.large.1,
    MoulinTables.Wire.Witness.inv_card (cT ▸ by norm_num), ok.large.2.2.1, by show 1 / (Fintype.card Four : ℝ) ≤ _; rw [cL]; simp⟩
  let d : Fp := statistic key.2 (⟨⟨0, 0⟩, 0, 0, 0⟩ : MoulinTables.Nonce p.seeds) π.chal + (⟨⟨0, 0⟩, 0, 0⟩ : Kit p.seeds).mask
  obtain ⟨e, he⟩ := refused p.seeds (index p.seeds d)
  let s : Scene R := ⟨{(0 : Fin 3)}, {(0 : Fin 3)}, {(1 : Fin 3), (2 : Fin 3)}, key,
    { items := { kits κ := ⟨⟨0, 0⟩, 0, if κ = 0 then (0, 123) else (e, 0)⟩ } }, fun _ => {}, fun _ => 8⟩
  let g : Tables R := fun
    | .locks => (1, 1) | .guards _ => ((0, fun _ => (1, 0)), (0, fun _ _ => 1)) | .oracle z => z.law.support_nonempty.choose
    | .rows _ | .parts _ | .seeds _ | .makers _ | .pads _ | .mac .. => 0
  let l : Listing p := ⟨univ, [], 0, 0, (List.range 6).map fun i => ⟨3 * i, 0, Nat.pair 0 i⟩⟩
  have at' (i) (hi : i < 6) : l.at i = ⟨3 * i, 0, Nat.pair 0 i⟩ := by interval_cases i <;> rfl
  have two : #({1, 2} : Finset (Fin 3)) = 2 := by decide
  have kp (i : ℕ) (t : Fin 2) : p.keeper (.attempt (3 * i)) t = Fin.ofNat 3 t := by
    show Fin.ofNat 3 t + Fin.ofNat 3 (3 * i) = _
    rw [show Fin.ofNat 3 (3 * i) = 0 from Fin.ext (Nat.mul_mod_right 3 i), add_zero]
  refine ⟨p, R, s, g, l, (0 : Fin 2), (1 : Fin 2), basis, rfl, rfl, rfl, two, rfl, cK, cL, cT,
    ⟨row_ok (by decide) (by decide) (by decide) (by decide), ok', Subset.rfl, rfl, two.trans_lt (by decide : 2 < 3)⟩,
    rfl, ?_, rfl, ⟨(0 : Fin 3), (by decide : (0 : Fin 3) ∈ univ \ {1, 2})⟩, fun i hi => ⟨?_, ?_, ?_⟩, (kp 0 0).symm ▸ (by decide : Fin.ofNat 3 (0 : Fin 2) ∈ ({0} : Finset (Fin 3))),
    (kp 0 1).symm ▸ (by decide : Fin.ofNat 3 (1 : Fin 2) ∉ ({0} : Finset (Fin 3))), one_ne_zero, fun _ _ _ => one_ne_zero, circ_one,
    fun x => ⟨basis.repr x, (basis.sum_repr x).symm⟩⟩
  · simp [l, Listing.items, List.range, List.range.loop]
  · rw [at' i hi]; simp only [Scene.Has, Nat.unpair_pair]; exact ⟨by show i < 8; omega, by show i < 8; omega⟩
  · rw [at' i hi, at' 0 (by norm_num)]; exact funext fun t => (kp i t).trans (kp 0 t).symm
  · rw [at' i hi]
    by_cases z : i = 0
    · subst z
      exact (decide_eq_true (by simp only [s, Kit.Passes, Row.cells, Row.k₀, show Nat.pair 0 0 = 0 from rfl, if_true]; omega)).trans (by simp)
    · have : Nat.pair 0 i ≠ 0 := fun c => z (by simpa using congrArg (·.unpair.2) c)
      refine (decide_eq_false ?_).trans (by simp [z])
      simp only [s, if_neg this]; exact he

end OutsideTables.Wire.Controls.Sums
