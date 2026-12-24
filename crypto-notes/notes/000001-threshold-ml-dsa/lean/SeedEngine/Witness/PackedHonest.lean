import SeedEngine.Witness.PackedProgram

/-! # The packed program in an honest batch, and on nine slots among 25 holders -/
noncomputable section
namespace SeedEngine.Witness.Wide
open Finset Function Classical Common Setting Proof.Plain
open scoped ENNReal

variable (Z : Wide)

/-- The plan with any known streams. The coordinator reads the lane of a place in the element of its slot. -/
def plan (known : Z.setting.Table) : Z.setting.Plan where
  prog := Z.program
  known := known
  lasting _ l := l.elim
  priv _ := ()
  salt _ := 0
  name ν := ν
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (Finite.equivFin Z.setting.Msg m).val
  lead := ⟨0, lt_of_lt_of_le Z.one (Z.plus.2.ge.trans ((card_le_univ _).trans_eq (Fintype.card_fin _)))⟩
  back p b y := if h : p.1.1 = b.1 then Z.back p.1.1 p.1.2.2 (cast (congrArg (fun s => (Z.carrier s).T) h.symm) y) else 0

/-- **The plan fits.** All joined values read back. -/
theorem plan_fits (known) : (Z.plan known).Fits Z.profile where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read _ m _ _ _ := decode_encode m
  back := by
    rintro ⟨⟨k, s, c⟩, r⟩ _ ⟨⟩ τ
    refine (dif_pos rfl).trans (Eq.trans (congrArg (Z.back k c) ?_) (Z.back_way k (fun c => τ (⟨k, s, c⟩, r)) c))
    exact (joined_eq (lanes_injective (k, r) s) (members (k, r) s) _).trans
      (sum_congr rfl fun c _ => congrArg (fun a : (Z.kind k).Pack (Z.carrier k) => a.map _) (dif_pos rfl))

/-- The drawn value `i` of a cell, on the streams `t`. -/
def value (t : Z.setting.Sets → Z.setting.Stream) (x : Z.Cell) (i : Fin 3) : (Z.kind x.1).P := ∑ U, (Z.kind x.1).up ((t U).1 x i)

/-- The kept wire holds the product. -/
theorem kept_value (h : Z.setting.Hand) (a named) (x : Z.Cell) :
    Z.program.wire (Z.kept x) none h (Z.program.run h a named 2) = Z.value h.t x 0 * Z.value h.t x 1 := by
  let k := Z.kind x.1
  have up (w) (hw : w ∈ k.W) : k.up (k.pr w) = w :=
    sub_eq_zero.1 (Z.exact x.1 _ (sub_mem (k.up_mem _) hw) (by rw [map_sub, k.pr_up, sub_self]))
  have mem (i) : Z.value h.t x i ∈ k.W := sum_mem fun _ _ => k.up_mem _
  have role : Z.program.role (x, false) = .kept univ ⟨[(Z.drawn x 0, Z.drawn x 1)], []⟩ := rfl
  have drawn (i e) : Z.program.wire (Z.drawn x i) none h e = Z.value h.t x i := wire_drawn_none ..
  refine (wire_kept Z.program none h _ role).trans ?_
  rw [run_formed Z.program h a named (p := (x, false)) le_rfl one_le_two trivial]
  simp only [Program.truth, role, Program.form, Program.linear, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, drawn,
    Pi.one_apply, one_mul, add_zero]
  rw [up _ (sub_mem (mul_mem (mem 0) (mem 1)) (masked_mem Z.program h (x, false))), add_sub_cancel]

theorem nodeChance_le : Z.program.nodeChance ≤ 1 / 2 ^ 244 := by
  have res (c : Z.setting.Rg) : 2 ^ 252 ≤ residues (Z.setting.ring c).Λ := by
    cases c with
    | two => exact le_of_le_of_eq (Nat.pow_le_pow_right two_pos (by norm_num)) (residues_galoisField 2 256).symm
    | odd => show _ ≤ residues FieldF; rw [residues_galoisField]; norm_num
    | more r => exact le_of_le_of_eq (Nat.pow_le_pow_right two_pos (by norm_num)) large.residues_eq.symm
  have three : Fintype.card (Ring3 Unit Unit) = 3 := rfl
  refine (sum_le_card_nsmul _ _ (5 * (15 / 2 ^ 252)) fun c _ => ?_).trans ?_
  · refine mul_le_mul' (le_of_eq (Nat.cast_ofNat (n := 5))) (ENNReal.div_le_div_left ?_ _)
    exact_mod_cast res c
  · rw [card_univ, three, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, show (252 : ℕ) = 8 + 244 from rfl, pow_add,
      ← ENNReal.mul_div_mul_left 1 (2 ^ 244) (c := 2 ^ 8) (by simp) (by simp)]
    exact ENNReal.div_le_div_right (by norm_num) _

variable {Z}

/-- **An honest batch passes** but for chance `2⁻²⁴⁴`, for all known and hidden streams. In each cell the points of the honest holders
share the product of the two drawn values with degree `f`. -/
theorem packed_passes (spare : Z.program.Spare) (known hid : Z.setting.Table) :
    mean (lawWith (real Z.profile).answer ((Z.plan known).run Z.profile) (Real.first hid, fun _ => none)) (fun r =>
      let t := (hid.mix known).src r.1.1
      ind (¬ ∀ x : Z.Cell, ∃ y, (Z.kind x.1).pts.Shares ((Z.kind x.1).slot x.2.1) Set.univ Z.f y (Z.value t x 0 * Z.value t x 1) ∧
        ∀ j ∉ Z.corrupt, ((r.1.2.2 j).bind fun o => (o.held x.1 x.2).map (·.point)) = some (y j))) ≤ 1 / 2 ^ 244 := by
  refine le_trans (mean_mono _ fun r _ => ind_mono (mt fun k x => ?_))
    ((passes _ Z.setting_ok _ _ (Z.plan known) (good spare) (Z.plan_fits known) hid).trans Z.nodeChance_le)
  obtain ⟨-, -, g, y, sh, out⟩ := k.resolve_right (by
    rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
    exacts [k trivial, Z.unlinked k])
  refine ⟨y x.1 x.2, (sh x.1 x.2 _ rfl).congr (fun _ _ => rfl) (Z.kept_value _ _ _ x), fun j hj => ?_⟩
  rw [out j ⟨mem_univ j, hj⟩]
  rfl

/-- 25 holders with `f = 8`, nine slots, and keys from the groups of the first 12 and the last 13 holders. -/
def nine (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (h : C ⊆ plus.1) : Wide where
  N := 25
  f := 8
  κ := 9
  one := by norm_num
  room := by norm_num
  corrupt := C
  plus := plus
  within := h
  family := {B | #B = 10 ∧ ∃ O ⊆ B, #O = 9 ∧ (O ⊆ Iio 12 ∨ Disjoint O (Iio 12))}

/-- **Nine slots among 25 holders.** For each corrupt set and each `C⁺` the rule on spare parties holds, so the claims above hold with
72 bits, 72 values modulo 16 and nine residues in the bundles of a round. -/
theorem nine_slots (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (h : C ⊆ plus.1) :
    (nine C plus h).program.Spare ∧ Close (nine C plus h).profile := by
  have spare : (nine C plus h).program.Spare :=
    spare_25 _ _ rfl (Fintype.card_fin 9) (Fintype.card_fin 25) rfl (Iio (12 : Fin 25)) fun B =>
      (@mem_filter _ _ (_) _ _).trans (and_iff_right (mem_univ B))
  exact ⟨spare, packed_at_size spare⟩

end SeedEngine.Witness.Wide
