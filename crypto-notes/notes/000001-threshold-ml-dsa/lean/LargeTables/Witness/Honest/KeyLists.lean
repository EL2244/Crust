import LargeTables.Witness.Honest.KeyValues

/-! # Key generation at one point: the second batch and the four lists -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame Over Over.Bad
open MoulinTables (KeyTest gram)
open MoulinCores (sideSquares)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {X : F.Rules} {C' : Finset p.Party} {key : KeyOnly.Key} {f : F.setting.Func} {g₁ g₂ : F.Dg} {w₁ w₂ : F.setting.Vals}
/-- The slots of a list. -/
def slotsOfList (y : p.Party → F.Entries) (a : F.σ) : F.Entries := Entries.at y (.inr a)
/-- The start of the second batch: public wires, and zeros. -/
def secondStart (P : F.setting.Program) : F.setting.Vals := (fun ρ x => match P.role ρ x with | .known y => y | _ => 0, 0)

variable (ok : Setup F X ∅ C') (h₁ : f.made g₁ = some ((F.firstBatch.program (X .first)).outs C' w₁ 0)) (a : Firsts key w₁)
include ok h₁ a
theorem opened_value (fine : Fine key) (e : Entry) : ((opened (slotsOfList fun l => firstList (f.outs l g₁))).value (F.keyAt e).1 (F.keyAt e).2.1 (F.keyAt e).2.2 : ℤ) =
    coefficient key.2 e + 4 := by
  have u := (used_all ok.frame .long).1.ge (mem_univ (F.keyAt e).2.1)
  have range := coefficient_le (key := key) ⟨fine.1, fine.2.1⟩ e
  rw [show slotsOfList _ = _ from (has_first ok h₁).slots ok.frame]
  simp only [Opened.value, opened, firstList, point_slot]
  rw [slotsAt_outs ok h₁ (ρ := .long) (x := .packed _) ⟨_, rfl, rfl⟩ u, slotsAt_outs ok h₁ (ρ := .long) (x := .r _) ⟨_, rfl, rfl⟩ u, a.zero.1, Pi.zero_apply, add_zero,
    a.packed, ← Int.toNat_of_nonneg (a := coefficient key.2 e + 4) (by omega), Int.cast_natCast, ZMod.val_natCast, long_size ok.frame, Nat.mod_eq_of_lt (by omega)]
theorem opened_number (i : Bool) {Y : ℕ} (hY : (Y : ℤ) = if i then sideSquares (gram key.2) else gram key.2 0) (lt : Y < 2 ^ 64) :
    (opened (slotsOfList fun l => firstList (f.outs l g₁))).number i = Y := by
  have base {ρ} (k : Shaped) : F.base ∈ (F.shape ρ k).used := Rules.base_used ok.frame k
  have hg := slotsAt_outs ok h₁ (ρ := .long) (x := .gram 0) ⟨_, rfl, rfl⟩ (base .one)
  have hs := slotsAt_outs ok h₁ (ρ := .long) (x := .squares) ⟨_, rfl, rfl⟩ (base .one)
  have hm := slotsAt_outs ok h₁ (ρ := .long) (x := .masks) ⟨_, rfl, rfl⟩ (base .lanes)
  rw [a.gram, Pi.single_eq_same] at hg; rw [a.squares, Pi.single_eq_same] at hs
  generalize sideSquares (gram key.2) = Y₁ at hs hY
  generalize gram key.2 0 = Y₀ at hg hY
  have apart {i j : Bool} (ne : i ≠ j) : F.lane (F.maskLane i) .long ≠ F.lane (F.maskLane j) .long := fun e => ne (F.maskLane.injective (F.downL.lane.symm.injective e))
  have : F.long.out (opened (slotsOfList fun l => firstList (f.outs l g₁))).2 (F.lane (F.maskLane i) .long) = (Y : F.long.A) := by
    rw [show slotsOfList _ = _ from (has_first ok h₁).slots ok.frame]
    simp only [opened, firstList, point_slot, hg, hs, hm, map_add, Pi.add_apply, a.masks, Bad.out_int, Ring.out_inn]
    rw [← Int.cast_natCast (R := F.long.A) Y, hY, zero_add]
    cases i
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne (apart Bool.false_ne_true), if_neg Bool.false_ne_true, mul_one, mul_zero, add_zero]
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne (apart Bool.false_ne_true.symm), if_pos rfl, mul_one, mul_zero, zero_add]
  rw [Opened.number, this, ZMod.val_natCast, long_size ok.frame, Nat.mod_eq_of_lt lt]
/-- Both numbers lie under their caps. -/
theorem number_le (fine : Fine key) (i : Bool) : (opened (slotsOfList fun l => firstList (f.outs l g₁))).number i ≤ cap i := by
  have g0 : 0 ≤ gram key.2 0 := add_nonneg (MoulinTables.KeyValues.cross_pos _) (mul_nonneg (by norm_num) (MoulinTables.KeyValues.cross_pos _))
  have s0 : 0 ≤ sideSquares (gram key.2) := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨t₀, t₁⟩ := fine.2.2
  cases i
  · rw [opened_number ok h₁ a false (Y := (gram key.2 0).toNat) (by simp [g0]) (by omega)]; simp only [cap]; omega
  · rw [opened_number ok h₁ a true (Y := (sideSquares (gram key.2)).toNat) (by simp [s0]) (by omega)]; simp only [cap]; omega
/-- The carried wires of the second batch are zero. -/
theorem given_second (o : F.Opened) (L : F.Layout) {mem : Memory F} (hm : ∀ j, mem j g₁ = f.outs j g₁) (j ρ x) :
    ((F.secondBatch g₁ o).program L).given j (fun _ _ => none) (mem j) ρ x = some 0 := by
  have carried (ρ) (z : F.Wires ρ) (ro : ((F.secondBatch g₁ o).program L).role ρ z = .carried ρ g₁ z (F.same ρ))
      (sh : ((F.secondBatch g₁ o).program L).shape ρ z = F.shape ρ .laned) (out : (F.firstBatch.program (X .first)).output ρ z)
      (sl : (F.firstBatch.program (X .first)).shape ρ z = F.shape ρ .laned) (z0 : w₁.1 ρ z = 0) :
      ((F.secondBatch g₁ o).program L).given j (fun _ _ => none) (mem j) ρ z = some 0 := by
    simp [Program.given, ro, sh, hm, outs_eq h₁, Program.outs, out, sl, Frame.same, z0, Ring.fill_zero]
  cases ρ <;> cases x <;> first
    | rfl | exact carried .res _ rfl rfl ⟨_, rfl, rfl⟩ rfl (a.zero.2.2.1 ..) | exact carried .bit _ rfl rfl ⟨_, rfl, rfl⟩ rfl (a.maskBit _)
    | (simp only [Program.given, Sketch.program, secondBatch]; split_ifs <;> rfl)
theorem starts_second (o : F.Opened) (L : F.Layout) {mem : Memory F} (hm : ∀ j, mem j g₁ = f.outs j g₁) :
    Given ((F.secondBatch g₁ o).program L) (fun _ _ => none) mem ∧
      Starts ((F.secondBatch g₁ o).program L) (fun _ _ => none) mem 0 (secondStart ((F.secondBatch g₁ o).program L)) := by
  have e := given_second ok h₁ a o L hm
  refine ⟨⟨fun j ρ x => by rw [e]; rfl, fun ρ x => by simp only [e, Option.getD_some]; exact (Ring.Has.zero _ _ _).fits⟩, fun ρ x => ?_⟩
  simp only [secondStart, e, Option.getD_some]
  cases ((F.secondBatch g₁ o).program L).role ρ x <;> simp only [Pi.zero_apply, map_zero, sum_const_zero, zero_mem]
  all_goals exact funext fun s => by simp [Ring.Shape.values, Ring.extend_zero]

variable (fine : Fine key) {o : F.Opened} (ho : o = opened (slotsOfList fun l => firstList (f.outs l g₁)))
  (hw : ((F.secondBatch g₁ o).program (X (.second g₁ o))).Begins w₂) (z₂ : (∀ t b, w₂.1 .res (.r t b) = 0) ∧ ∀ k, w₂.1 .bit (.maskBit k) = 0)
  (h₂ : f.made g₂ = some (((F.secondBatch g₁ o).program (X (.second g₁ o))).outs C' (((F.secondBatch g₁ o).program (X (.second g₁ o))).last w₂) 0))
include fine ho hw z₂ h₂
omit hw h₂ in
theorem copy_key (e : Entry) : copyOf w₂ o e = coefficient key.2 e := by
  rw [copyOf, z₂.1, Pi.zero_apply, map_zero, sub_zero, ← Int.cast_natCast, ho, opened_value ok h₁ a fine]; push_cast; ring
theorem copy_slot (e : Entry) (s) : F.toQ (slotsAt f g₂ .res (.copy e) s) = coefficient key.2 e := by
  rw [slotsAt_outs ok h₂ (ρ := .res) (x := .copy e) ⟨_, rfl, rfl⟩ ((used_all ok.frame .res).2.ge (mem_univ s)), second_copy ok.frame hw, RingEquiv.apply_symm_apply,
    copy_key ok h₁ a fine ho z₂]
/-- List 2 passes its tests, under any weights. -/
theorem passes_second (c : Frame.Weights) : Frame.Passes (slotsOfList fun l => secondList (f.outs l g₁) (f.outs l g₂) c) o := by
  rw [show slotsOfList _ = _ from (has_second ok h₁ h₂ c).slots ok.frame]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · have less := second_less ok.frame hw (fun b s => ⟨0, by rw [z₂.2, map_zero]; rfl⟩) (F.maskAt i).1
    have same : (secondList (slotOuts f g₁ (F.maskAt i).1) (slotOuts f g₂ (F.maskAt i).1) c).less = _ := (Program.line_congr _ fun t ht => ?_).trans less
    · have bits : number (fun k => bitAt w₂ (.maskBit k) (F.maskAt i)) = 0 := by simp [bitAt, z₂.2, MoulinCores.Circuits.number]
      have le : o.number i ≤ cap i := ho ▸ number_le ok h₁ a fine i
      have small : cap i < 2 ^ 63 := by cases i <;> norm_num [cap]
      have c₁ := compare_le (R := 0) (Y := o.number i) (y := cap i) (D := o.number i) (by norm_num) (by omega) small (by cases i <;> norm_num [cap])
        (by rw [zero_add, Nat.mod_eq_of_lt (by omega)]) (by omega)
      rw [if_pos le] at c₁
      have c₂ : compared o i 0 + (if o.number i < cap i then 1 else 0) = 1 := c₁
      have c₃ := congrArg (Over.up F) c₂
      rw [map_add, map_one, apply_ite (Over.up F), map_one, map_zero] at c₃
      rw [same, Ring.out_inn, sum_eq_single_of_mem i (by simp) (fun j hj ne => absurd (F.maskAt.injective (mem_filter.1 hj).2) ne), Prod.mk.eta, bits, up_val]
      exact c₃
    · obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 ht
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
      obtain rfl := List.mem_singleton.1 hz
      exact slotsAt_outs ok h₂ (ρ := .bit) (x := .compareGate u.1) ⟨_, rfl, rfl⟩ ((used_all ok.frame .bit).1.ge (mem_univ _))
  · obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ∑ e, (c k e).val * (coefficient key.2 e + 4).toNat := ⟨_, rfl⟩
    have range (e) := coefficient_le (key := key) ⟨fine.1, fine.2.1⟩ e
    have cast {R : Type} [CommRing R] : (B : R) = ∑ e, ((c k e).val : R) * ((coefficient key.2 e + 4 : ℤ) : R) := by
      rw [hB, Nat.cast_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [Nat.cast_mul, ← Int.cast_natCast (R := R) (Int.toNat _), Int.toNat_of_nonneg (by have := range e; omega)]
    have small : B ≤ 2816 * (Common.q * 8) := by
      rw [hB]
      refine (sum_le_card_nsmul _ _ (Common.q * 8) fun e _ => Nat.mul_le_mul (ZMod.val_lt _).le (by have := range e; omega)).trans (by simp)
    have u (ρ) := (used_all ok.frame ρ).2.ge (mem_univ F.base)
    have eq (e) : slotsAt f g₁ .long (.equal e) F.base = ((coefficient key.2 e + 4 : ℤ) : F.long.P) := by
      rw [slotsAt_outs ok h₁ (ρ := .long) (x := .equal e) ⟨_, rfl, rfl⟩ (u _), a.equal]
    have m₁ : slotsAt f g₁ .long (.m k) F.base = 0 := by rw [slotsAt_outs ok h₁ (ρ := .long) (x := .m k) ⟨_, rfl, rfl⟩ (u _), a.zero.2.1]; rfl
    have m₂ : slotsAt f g₁ .res (.m k) F.base = 0 := by rw [slotsAt_outs ok h₁ (ρ := .res) (x := .m k) ⟨_, rfl, rfl⟩ (u _), a.zero.2.2.2]; rfl
    have q : Common.q = 8380417 := rfl
    simp only [secondList, point_slot, eq, m₁, m₂, add_zero, map_zero, copy_slot ok h₁ a fine ho hw z₂ h₂]
    rw [← cast, ← map_natCast (algebraMap F.long.A F.long.P), Ring.out_algebraMap, ZMod.val_natCast, long_size ok.frame, Nat.mod_eq_of_lt (by omega), cast]
    exact sum_congr rfl fun e _ => by rw [ZMod.natCast_zmod_val]; push_cast; ring
/-- Lists 3 and 4 show the public key. -/
theorem shows_key : ((seedOf (slotsOfList fun l => thirdList (f.outs l g₁)), key.1.2),
    imageOf (slotsOfList fun l => fourthList (f.outs l g₂) key.1.2 l)) = key.pub := by
  have all := copy_slot ok h₁ a fine ho hw z₂ h₂
  have sd (t) : slotsAt f g₁ .bit (.seed t) F.base = _ := (slotsAt_outs ok h₁ (ρ := .bit) (x := .seed t) ⟨_, rfl, rfl⟩ (Rules.base_used ok.frame .whole)).trans (a.seed t)
  have s₃ : slotsOfList (fun l => thirdList (f.outs l g₁)) = _ := (has_third ok h₁).slots ok.frame
  have s₄ : slotsOfList (fun l => fourthList (f.outs l g₂) key.1.2 l) = _ := (has_fourth ok h₂ key.1.2).slots ok.frame
  refine Prod.ext (Prod.ext ?_ rfl) (funext fun l => ?_)
  · simp only [s₃]; simp only [seedOf, thirdList, point_slot, sd, Kind.glue, Module.Basis.sum_repr, RingEquiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  · have pos : 0 < F.κz := Nat.pos_of_dvd_of_pos ok.frame.messages.bundles (by norm_num)
    have le := Nat.mod_le l.val F.κz
    show imageOf _ l = _
    rw [s₄, imageOf, sum_eq_single_of_mem (⟨l.val % F.κz, Nat.mod_lt _ pos⟩ : Fin F.κz) (by simp) (fun ς hς ne => absurd (Fin.ext (mem_filter.1 hς).2) ne),
      sum_eq_single_of_mem (⟨l.val - l.val % F.κz, by omega⟩ : Fin (6 * 256)) (by simp; omega)
        (fun i hi ne => absurd (Fin.ext (by have := (mem_filter.1 hi).2; simp only at this ⊢; omega)) ne)]
    simp only [fourthAt, if_pos (Nat.dvd_sub_mod l.val), point_slot, all]
    rw [sum_eq_single (⟨l.val % F.κz, Nat.mod_lt _ pos⟩ : Fin F.κz) (fun ς _ ne => sum_eq_zero fun _ _ => by
        rw [prod_eq_zero (mem_erase.2 ⟨fun e => ne (F.zslot.injective e).symm, mem_univ _⟩) (by rw [sub_self, zero_mul]), zero_mul]) (by simp),
      sum_eq_single_of_mem l (by simp; omega) (fun i hi ne => absurd (Fin.ext (by have := (mem_filter.1 hi).2; simp only at this ⊢; omega)) ne),
      prod_eq_one fun u hu => Ring.mul_inverse_cancel _ (F.slotsQ.apart _ _ (ne_of_mem_erase hu).symm), one_mul]
    rfl
/-- The stored points are those of the key, with zeros at C'. -/
theorem stored_points (j : p.Party) : keyOf (f.outs j g₁) (f.outs j g₂) = Wire.keyPoints C' key.2 (fun _ => {}) j := by
  simp only [keyOf, Wire.keyPoints]
  congr 1
  · funext ς i
    by_cases hi : F.κz ∣ i.val
    · have made : (F.secondBatch g₁ o).made .res (.turn ς i) = some (.low, _, true) := if_pos hi
      have out : ((F.secondBatch g₁ o).program (X (.second g₁ o))).output .res (.turn ς i) := ⟨_, made, rfl⟩
      have used : (((F.secondBatch g₁ o).program (X (.second g₁ o))).shape .res (.turn ς i)).used = univ := by
        simp only [Sketch.program, made]; exact (ok.frame.shapes .res .low).1
      simp only [Wire.bundled, if_pos hi, point_outs h₂ out, used]
      rw [Over.toQ_fill ok.frame, second_turn ok.frame hw ς hi, Over.modq_rot]
      simp only [RingEquiv.apply_symm_apply, copy_key ok h₁ a fine ho z₂, Pi.zero_apply, map_zero]
      rfl
    · have made : (F.secondBatch g₁ o).made .res (.turn ς i) = none := if_neg hi
      simp [Wire.bundled, hi, point, Func.outs, h₂, Program.outs, Sketch.program, made]
  · funext k
    have used : ((F.firstBatch.program (X .first)).shape .long (.gram k)).used = {F.base} := (ok.frame.shapes .long .one).1
    rw [point_outs h₁ (ρ := .long) (x := .gram k) ⟨_, rfl, rfl⟩, used, a.gram]
    exact congrFun (Ring.fill_congr (fun s hs => by rw [mem_singleton.1 hs, Pi.single_eq_same]) fun _ _ => rfl) j

end LargeTables.Witness.Honest
