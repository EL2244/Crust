import MoulinCores.Statement.Honest

/-! # Two real rows meet the bounds on a profile

The first row is of the first kind: 13 of 25 holders sign alone beside 12 corrupt ones, and all of them open each of two blocks. The second
is of the second kind: 17 of 25 sign beside 8, each of two stages is cut into 17 blocks, and a run of nine signers in a cycle opens each
block. Both take cells of 11 bits, whose rounded sum `J` is sent back in 10 bits, and a range of 256 on each side of the cut. There a hidden bit picks the lift. -/
noncomputable section
namespace MoulinCores.Witness
open Common Finset Classical

/-- A rounding with the range 256 on each side. Near the cut, a set bit takes the lift on the other side. -/
def wobble (x : Fq) (b : Bool) : ℤ :=
  if b ∧ x.val < 256 then x.val + q else if b ∧ q ≤ x.val + 256 then x.val - q else x.val

theorem wobble_range (x : Fq) (b : Bool) : (wobble x b : Fq) = x ∧ -(256 : ℤ) ≤ wobble x b ∧ wobble x b < q + 256 := by
  have h : x.val < q := ZMod.val_lt x
  have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  unfold wobble
  split_ifs with h1 h2
  · exact ⟨by push_cast; rw [ZMod.natCast_zmod_val]; simpa using hq, by omega, by omega⟩
  · exact ⟨by push_cast; rw [ZMod.natCast_zmod_val]; simpa using hq, by omega, by omega⟩
  · exact ⟨by push_cast; exact ZMod.natCast_zmod_val x, by omega, by omega⟩

/-- A row among 25 holders, with two stages. A crew is any set of `T` holders. -/
@[reducible] def row (f T k slots : ℕ) (slot : Place → Fin slots) (stage : Fin slots → ℕ)
    (openers : {S : Finset (Fin 25) // #S = T} → Fin slots → Finset (Fin 25)) : Profile where
  N := 25
  f := f
  T := T
  k := k
  r := 11
  r₂ := 10
  slots := slots
  last := 1
  dev := deviation k (max 1 (T - f))
  Crew := {S : Finset (Fin 25) // #S = T}
  Named := Unit
  Coins := Place → Bool
  signers := (·.1)
  slot := slot
  stage := stage
  openers := openers
  below _ := 256
  above _ := 256
  coins _ _ := unif _
  lift _ _ J ξ ω i := wobble (ξ i + 16 * ((q - 1) / 2 ^ 11 * J i : ℕ)) (ω i)

/-- 13 of 25 sign alone beside 12. -/
@[reducible] def alone : Profile := row 12 13 320 2 (fun i => if i.val < 768 then 0 else 1) (·.val) fun S _ => S.1
/-- The signer at the place `b + t` of the cycle. -/
def turnAt (b : Fin 34) (t : Fin 9) : Fin 17 := ⟨(b.val + t.val) % 17, Nat.mod_lt _ (by norm_num)⟩
/-- The slot of a place: its half of `w` names the stage, and the places of a half go to 17 blocks in turn. -/
def slotAt (i : Place) : Fin 34 := ⟨i.val / 768 * 17 + i.val % 768 % 17, by have := i.2; omega⟩
theorem turnAt_injective (b : Fin 34) : Function.Injective (turnAt b) := fun t t' h => by
  have := congrArg Fin.val h; have := t.2; have := t'.2
  simp only [turnAt] at *
  exact Fin.ext (by omega)
/-- The run of nine signers that opens a block. -/
def nine (S : {S : Finset (Fin 25) // #S = 17}) (b : Fin 34) : Finset (Fin 25) :=
  univ.map ⟨fun t => S.1.orderEmbOfFin S.2 (turnAt b t), (S.1.orderEmbOfFin S.2).injective.comp (turnAt_injective b)⟩
theorem card_nine (S b) : #(nine S b) = 9 := by simp [nine]
theorem mem_nine {S b j} : j ∈ nine S b ↔ ∃ t, S.1.orderEmbOfFin S.2 (turnAt b t) = j := by simp [nine]
/-- 17 of 25 sign beside 8. -/
@[reducible] def inRuns : Profile := row 8 17 480 34 slotAt (·.val / 17) nine

/-- **The row 13 of 25 beside 12 is in bounds.** -/
theorem alone_ok : alone.Ok where
  scale := .inl rfl
  sizes := ⟨by norm_num, by norm_num, fun c => c.2⟩
  widths := ⟨le_rfl, le_rfl⟩
  stages b := by have : b.val < 2 := b.2; show b.val ≤ 1; omega
  openers c _ := ⟨Subset.rfl, c.2.ge⟩
  places c j hj := by rw [filter_true_of_mem fun _ _ => hj, card_univ, Fintype.card_fin]; norm_num
  range _ _ _ _ _ _ _ := wobble_range _ _

theorem opens_many : ∀ m : Fin 17, 768 ≤ #{i : Fin 1536 | ∃ t : Fin 9, (i.val / 768 * 17 + i.val % 768 % 17 + t.val) % 17 = m.val} := by
  decide +kernel

/-- **The row 17 of 25 beside 8 is in bounds.** -/
theorem inRuns_ok : inRuns.Ok where
  scale := .inr (.inr rfl)
  sizes := ⟨by norm_num, by norm_num, fun c => c.2⟩
  widths := ⟨le_rfl, le_rfl⟩
  stages b := by have : b.val < 34 := b.2; show b.val / 17 ≤ 1; omega
  openers c b := ⟨fun j hj => by obtain ⟨t, rfl⟩ := mem_nine.1 hj; exact c.1.orderEmbOfFin_mem c.2 _, (card_nine c b).ge⟩
  places c j hj := by
    obtain ⟨m, rfl⟩ : j ∈ Set.range (c.1.orderEmbOfFin c.2) := by rw [range_orderEmbOfFin]; exact hj
    refine (opens_many m).trans (card_le_card fun i hi => ?_)
    obtain ⟨t, ht⟩ := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ _, mem_nine.2 ⟨t, congrArg _ (Fin.ext ht)⟩⟩
  range _ _ _ _ _ _ _ := wobble_range _ _

/-- **On the second row, not all signers open a block,** and any two signers open some block together. -/
theorem inRuns_runs (c : inRuns.Crew) : (∀ b, #(inRuns.openers c b) = 9) ∧
    ∀ j ∈ inRuns.signers c, ∀ l ∈ inRuns.signers c, ∃ b, j ∈ inRuns.openers c b ∧ l ∈ inRuns.openers c b := by
  refine ⟨card_nine c, fun j hj l hl => ?_⟩
  · obtain ⟨m, rfl⟩ : j ∈ Set.range (c.1.orderEmbOfFin c.2) := by rw [range_orderEmbOfFin]; exact hj
    obtain ⟨n, rfl⟩ : l ∈ Set.range (c.1.orderEmbOfFin c.2) := by rw [range_orderEmbOfFin]; exact hl
    obtain ⟨b, ⟨t, ht⟩, u, hu⟩ := (by decide +kernel : ∀ m n : Fin 17, ∃ b, (∃ t, turnAt b t = m) ∧ ∃ u, turnAt b u = n) m n
    exact ⟨b, mem_nine.2 ⟨t, congrArg _ ht⟩, mem_nine.2 ⟨u, congrArg _ hu⟩⟩

/-- **The rule reads its coins.** On both rows and at each place, one residue has the lifts 0 and `q`, and another has `q - 1` and `-1`. -/
theorem lift_varies (i : Place) :
    (alone.lift () () 0 0 (fun _ => false) i = 0 ∧ alone.lift () () 0 0 (fun _ => true) i = q ∧
      alone.lift () () 0 (-1) (fun _ => false) i = q - 1 ∧ alone.lift () () 0 (-1) (fun _ => true) i = -1) ∧
    inRuns.lift = alone.lift := by
  refine ⟨?_, rfl⟩
  simp only [alone, row, Pi.zero_apply, Pi.neg_apply, Pi.one_apply, mul_zero, Nat.cast_zero, add_zero]
  decide +kernel

/-- **The windows are not empty, and the format has room.** On both rows the error of the cells and the largest `c t₀` leave room for a second
part of the noise up to 22,000 in size. -/
theorem room : ∀ p ∈ [alone, inRuns], (∀ i, ∃ x, p.Inside i x) ∧ 5 ≤ p.r ∧ p.r ≤ 13 ∧ 2 * (49 * 4096 + 22000) + p.cellError < 2 * 261888 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have v : (4000000 : Fq).val = 4000000 := by decide +kernel
  refine ⟨⟨fun i => ⟨4000000, ?_⟩, by norm_num, by norm_num, by decide +kernel⟩, fun i => ⟨4000000, ?_⟩, by norm_num, by norm_num, by decide +kernel⟩ <;>
    simp only [Profile.Inside, v] <;> norm_num

end MoulinCores.Witness
