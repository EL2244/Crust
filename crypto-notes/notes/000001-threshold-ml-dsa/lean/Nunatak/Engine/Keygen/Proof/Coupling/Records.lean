import Nunatak.Engine.Keygen.Proof.Coupling.RecordsKey
import Nunatak.Engine.Keygen.Proof.Coupling.RecordsTape
/-! # The records can be matched

For fixed digits and seed, the honest pair's other values map one to one onto values from which the corrupt party's view is
read (`Ctx.normal`): the statements that it receives, the images of the streams that mask the levels that it receives, and
the images of the values `pv` behind the finals that it receives. So a record whose digits and seed complete the ideal key
can be coupled with a fresh record that has the same image. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {Yb : Type}

theorem dealtTwo_injective (xA xB : Digits) : Injective (dealtTwo xA xB) := fun _ _ h =>
  funext fun p => sub_right_injective (congrFun h p)

theorem dOf_injective (o : Dealt) (xC : Digits) : Injective (dOf o xC) := fun _ _ h => by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [dOf, ofCoeffs, coeff] using congrFun (congrArg Prod.fst h) i
  · simpa [dOf, ofCoeffs, coeff] using congrFun (congrArg Prod.snd h) i

theorem three (q : Fin 3) : q = 0 ∨ q = 1 ∨ q = 2 := by revert q; decide

namespace Ctx
variable (F : Str32 → Name → Yb × KRec G) (c : Party) (x : Ctx G) (v : Plain G)

/-- The image of the stream `ST₁` of proof `q`. -/
def maskOf (q : Fin 3) : Tape G :=
  mask q (x.coins q).pts (x.u F c v q) (x.w F c v q) (weightSeq (x.coins q).w) (x.pv F c v q) (x.st₁ F c v q)
/-- The image of the value `pv` of proof `q`. -/
def lastOf (q : Fin 3) : G.E := lastValue q (x.coins q).pts (fun _ => 1) (x.w F c v q) (x.pv F c v q)
/-- The values from which the corrupt party's view of the honest pair's record is read. -/
def normal : Dealt × ModPair × (Fin 3 → Tape G) :=
  (if x.lacker 0 = c then x.o₂ F c v else v.dealt,
    if x.lacker 0 = c then x.d₁ F c v else if x.lacker 1 = c then x.d₂ F c v else v.piece,
    fun q => if x.lacker (PState.firstPair q) = c then x.maskOf F c v q
      else if x.lacker (PState.secondPair q) = c then update (v.proof q) 0 (x.lastOf F c v q) else v.proof q)

variable {F c x v} {v' : Plain G} {K K' : Piece} {q : Fin 3}

theorem rcd_self (h : x.lacker K = c) : x.rcd F c v K = v := if_pos h
theorem rcd_other (h : x.lacker K ≠ c) : x.rcd F c v K = x.rcd F c v' K := (if_neg h).trans (if_neg h).symm
theorem lacker_ne (h : x.lacker K = c) (hK : K' ≠ K) : x.lacker K' ≠ c := fun e =>
  hK (Fin.rev_injective (x.roles.injective (e.trans h.symm)))
theorem pairs_ne (q : Fin 3) : PState.firstPair q ≠ PState.secondPair q := by revert q; decide

/-- A field that agrees at two records of the honest pair agrees at the records of each piece. -/
theorem rcd_congr {α : Type} (f : Plain G → α) (h : f v = f v') (K : Piece) : f (x.rcd F c v K) = f (x.rcd F c v' K) := by
  by_cases e : x.lacker K = c
  · rw [rcd_self e, rcd_self e, h]
  · rw [rcd_other e]

/-- The relations of an honest prover's proof hold. -/
theorem holds (hq : x.roles q ≠ c) :
    Check.Holds (shape q) (x.u F c v q) (x.w F c v q) (x.l₁ F c v q) (x.l₂ F c v q) := by
  rcases three q with rfl | rfl | rfl
  · show Check.Holds (shape 0) (u₀ _) (v₀ _) (negDealt _) (negDealt (x.o₂ F c v))
    rw [o₂, if_neg (Ne.symm hq)]
    exact Honest.holds_dealer _ _ _
  · exact Honest.holds_signer _ _ _
  · exact Honest.holds_signer _ _ _

/-- The second verifier's factors read the record of its pair key with the prover. -/
theorem w_other (h : x.lacker (PState.secondPair q) ≠ c) : x.w F c v q = x.w F c v' q := by
  rcases three q with rfl | rfl | rfl
  exacts [congrArg (fun r : Plain G => v₀ r.digit) (rcd_other h), congrArg (fun r : Plain G => vOf r.digit) (rcd_other h), congrArg (fun r : Plain G => vOf r.digit) (rcd_other h)]

theorem l₂_of_stmt (h : x.stmt F c v q = x.stmt F c v' q) : x.l₂ F c v q = x.l₂ F c v' q := by
  rcases three q with rfl | rfl | rfl
  exacts [congrArg negDealt (Sum.inl_injective h), congrArg negPiece (Sum.inr_injective h),
    congrArg negPiece (Sum.inr_injective h)]

/-- The first verifier's tables are fixed if the corrupt party is the first verifier. -/
theorem first_other (h : x.lacker (PState.secondPair q) = c) :
    x.u F c v q = x.u F c v' q ∧ x.l₁ F c v q = x.l₁ F c v' q := by
  have h1 := rcd_other (F := F) (v := v) (v' := v') (lacker_ne h (pairs_ne q))
  rcases three q with rfl | rfl | rfl
  · exact ⟨congrArg (fun r : Plain G => u₀ r.digit) h1, congrArg (fun r : Plain G => negDealt r.dealt) h1⟩
  · exact ⟨congrArg (fun r : Plain G => uOf r.dealt) h1, congrArg (fun r : Plain G => negPiece r.piece) h1⟩
  · exact ⟨congrArg uOf ((if_pos h.symm).trans (if_pos h.symm).symm), congrArg (fun r : Plain G => negPiece r.piece) h1⟩

/-- The statement that a corrupt second verifier receives is read from the image. -/
theorem stmt_of_normal (h : x.normal F c v = x.normal F c v') (hq : x.lacker (PState.firstPair q) = c) :
    x.stmt F c v q = x.stmt F c v' q := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (·.2.1) h
  rcases three q with rfl | rfl | rfl
  · have hq : x.lacker 0 = c := hq
    simp only [normal, if_pos hq] at h1
    exact congrArg Sum.inl h1
  · have hq : x.lacker 0 = c := hq
    simp only [normal, if_pos hq] at h2
    exact congrArg Sum.inr h2
  · have hq : x.lacker 1 = c := hq
    simp only [normal, if_pos hq, if_neg (lacker_ne hq (show (0 : Piece) ≠ 1 by decide))] at h2
    exact congrArg Sum.inr h2

/-- For fixed digits and seed, the image is one to one. -/
theorem normal_injective (hd : v.digit = v'.digit) (hr : v.rho = v'.rho) (h : x.normal F c v = x.normal F c v') :
    v = v' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (·.2.1) h
  have h3 := fun q => congrArg (·.2.2 q) h
  have dg := rcd_congr (F := F) (c := c) (x := x) Plain.digit hd
  have e1 : v.dealt = v'.dealt := by
    by_cases h0 : x.lacker 0 = c
    · have hD : c ≠ x.roles 0 := (lacker_ne h0 (show (2 : Piece) ≠ 0 by decide)).symm
      simp only [normal, if_pos h0, o₂, if_neg hD, dg 1, rcd_self h0, hd] at h1
      exact dealtTwo_injective _ _ h1
    · simpa only [normal, if_neg h0] using h1
  have dl := rcd_congr (F := F) (c := c) (x := x) Plain.dealt e1
  have eo : x.o₂ F c v = x.o₂ F c v' := by simp only [o₂, dg, dl]
  have e2 : v.piece = v'.piece := by
    by_cases h0 : x.lacker 0 = c
    · simp only [normal, if_pos h0, d₁, dg 2, rcd_self h0, e1] at h2
      exact dOf_injective _ _ h2
    by_cases h1 : x.lacker 1 = c
    · simp only [normal, if_neg h0, if_pos h1, d₂, dg 2, rcd_self h1, eo] at h2
      exact dOf_injective _ _ h2
    · simpa only [normal, if_neg h0, if_neg h1] using h2
  have eu : ∀ q, x.u F c v q = x.u F c v' q := fun q => by
    rcases three q with rfl | rfl | rfl
    exacts [congrArg u₀ (dg 0), congrArg uOf (dl 0), congrArg uOf eo]
  have ew : ∀ q, x.w F c v q = x.w F c v' q := fun q => by
    rcases three q with rfl | rfl | rfl
    exacts [congrArg v₀ (dg 1), congrArg vOf (dg 2), congrArg vOf (dg 2)]
  refine Plain.ext hd e1 e2 hr (funext fun q => ?_)
  have h3 := h3 q
  by_cases ha : x.lacker (PState.firstPair q) = c
  · have hp : x.pv F c v q = x.pv F c v' q := congrArg (fun r : Plain G => r.proof q 0) (rcd_other (lacker_ne ha (pairs_ne q).symm))
    simp only [normal, if_pos ha, maskOf, eu, ew, hp, st₁, rcd_self ha] at h3
    exact mask_injective _ _ _ _ _ _ h3
  by_cases hb : x.lacker (PState.secondPair q) = c
  · simp only [normal, if_neg ha, if_pos hb, lastOf, ew, pv, rcd_self hb] at h3
    funext j
    by_cases hj : j = 0
    · have := congrFun h3 0
      rw [update_self, update_self] at this
      rw [hj]; exact lastValue_injective _ _ _ _ this
    · simpa only [update_of_ne hj] using congrFun h3 j
  · simpa only [normal, if_neg ha, if_neg hb] using h3

/-- The digits of the three records are those of the honest pair's record, shifted by a fixed value. -/
theorem digits_sum (v₀ : Plain G) (h0 : v₀.digit = 0) :
    (x.rcd F c v 0).digit + (x.rcd F c v 1).digit + (x.rcd F c v 2).digit =
      v.digit + ((x.rcd F c v₀ 0).digit + (x.rcd F c v₀ 1).digit + (x.rcd F c v₀ 2).digit) := by
  obtain ⟨K, hK⟩ : ∃ K, x.lacker K = c := ⟨(x.roles.symm c).rev, by simp [lacker]⟩
  have o : ∀ K' ≠ K, x.rcd F c v K' = x.rcd F c v₀ K' := fun K' h => rcd_other (lacker_ne hK h)
  rcases three K with rfl | rfl | rfl
  · rw [rcd_self (K := 0) hK, rcd_self (K := 0) hK, o 1 (by decide), o 2 (by decide), h0]; abel
  · rw [rcd_self (K := 1) hK, rcd_self (K := 1) hK, o 0 (by decide), o 2 (by decide), h0]; abel
  · rw [rcd_self (K := 2) hK, rcd_self (K := 2) hK, o 0 (by decide), o 1 (by decide), h0]; abel

theorem seq_levels (v : Plain G) (q : Fin 3) : (fun i => seq (x.levels F c v q i)) =
    Check.level G.φ G.nodes (shape q) (x.u F c v q) (x.w F c v q) (x.l₁ F c v q) (x.l₂ F c v q) (weightSeq (x.coins q).w)
      (seq (x.st₁ F c v q)) (x.pv F c v q) (x.coins q).pts :=
  funext fun i => Honest.seq_cut_level q _ _ _ _ _ _ _ _ i

/-- Two records with one image show the same values to a corrupt second verifier. -/
theorem second_of_normal (h : x.normal F c v = x.normal F c v') (hq : x.roles q ≠ c)
    (ha : x.lacker (PState.firstPair q) = c) :
    x.stmt F c v q = x.stmt F c v' q ∧ x.levels F c v q = x.levels F c v' q ∧
      (¬ Check.IsNode G.nodes ((x.coins q).pts 4) → x.final₁ F c v q = x.final₁ F c v' q) := by
  have hs := stmt_of_normal h ha
  have hb := lacker_ne ha (pairs_ne q).symm
  have hw : x.w F c v' q = x.w F c v q := w_other hb
  have hp : x.pv F c v' q = x.pv F c v q := congrArg (fun r : Plain G => r.proof q 0) (rcd_other hb)
  have h3 := congrArg (·.2.2 q) h
  simp only [normal, if_pos ha, maskOf, hw, hp] at h3
  refine ⟨hs, funext fun i => ?_, fun hn => ?_⟩
  · simp only [levels, levelAt, hw, hp]
    rw [level_of_mask h3]
  · have hh := holds (F := F) (v := v') hq
    rw [hw, ← l₂_of_stmt hs] at hh
    simp only [final₁]
    rw [pair₁_of_mask (holds hq) hh h3 hn]

/-- Two records with one image show the same values to a corrupt first verifier. -/
theorem first_of_normal (h : x.normal F c v = x.normal F c v') (hq : x.roles q ≠ c)
    (hb : x.lacker (PState.secondPair q) = c) (hn : ¬ Check.IsNode G.nodes ((x.coins q).pts 4)) :
    x.final₂ F c v q = x.final₂ F c v' q := by
  have ha := lacker_ne hb (pairs_ne q)
  obtain ⟨hu, hl⟩ := first_other (F := F) (v := v') (v' := v) hb
  have ht : x.st₁ F c v' q = x.st₁ F c v q := congrArg (fun r : Plain G => r.proof q) (rcd_other ha)
  have h3 := congrArg (·.2.2 q 0) h
  simp only [normal, if_neg ha, if_pos hb, update_self, lastOf] at h3
  have hh := holds (F := F) (v := v') hq
  rw [hu, hl] at hh
  simp only [final₂, seq_levels, hu, hl, ht]
  rw [pair₂_of_last (holds hq) hh h3 hn]
end Ctx

/-- A record as its digits and seed, and the rest. -/
def Plain.split : Plain G ≃ (Digits × Rho) × Dealt × ModPair × (Fin 3 → Tape G) where
  toFun r := ((r.digit, r.rho), r.dealt, r.piece, r.proof)
  invFun z := ⟨z.1.1, z.2.1, z.2.2.1, z.1.2, z.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The records can be matched.** The size of the field is not read. -/
theorem recordsMatch (_hE : 2 ^ 16 < Fintype.card G.E) : RecordsMatch G Yb := by
  intro F c x
  let v₀ : Plain G := ⟨0, 0, 0, 0, 0⟩
  rw [← keyLaw_eq (x.known F c (c + 1)).rho (x.known F c (c + 2)).rho
    ((x.rcd F c v₀ 0).digit + (x.rcd F c v₀ 1).digit + (x.rcd F c v₀ 2).digit)]
  refine (joint_fibres Plain.split (x.normal F c) (fun v v' e h =>
    Ctx.normal_injective (congrArg Prod.fst e) (congrArg Prod.snd e) h) _).mono fun v b h => ?_
  refine ⟨fun q hq ha => Ctx.second_of_normal h.1 hq ha, fun q hq hb hn => Ctx.first_of_normal h.1 hq hb hn, ?_, ?_⟩
  · rw [h.2, xor_xor, xor_xor]; rfl
  · rw [h.2, Ctx.digits_sum (v := v) v₀ rfl]; rfl

end Nunatak.Engine.Keygen.Couple
