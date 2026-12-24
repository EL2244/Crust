import Model.Batch.PackedReal
import Model.Batch.PackedQ
import Model.Batch.PackedExample
set_option exponentiation.threshold 400
set_option linter.unusedSectionVars false
namespace MM.Packed.True'
open Lean.Grind MM Sys MM.Index Lay Fields

def openSet (G : List (Fin 129)) (dg x : Nat) : List (Fin 129) := (run G.length x (G.length - dg - 1)).map fun j => G.getD j 0

theorem openSet_ok {G : List (Fin 129)} (hG : G.Nodup) {dg : Nat} (h : dg + 2 ≤ G.length) (x : Nat) :
    Open G (openSet G dg x) dg := by
  have lt : ∀ j ∈ run G.length x (G.length - dg - 1), j < G.length := fun j hj => ((mem_run x (by omega)).1 hj).1
  have g : ∀ j (hj : j < G.length), G.getD j 0 = G[j] := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have len : (openSet G dg x).length = G.length - dg - 1 := by simp only [openSet, List.length_map, run_length]
  refine ⟨hG, nodup_map_of_injOn _ (run_nodup x (by omega)) fun a ha b hb e => ?_, fun y hy => ?_,
    fun e => by rw [e] at len; simp at len; omega, by omega⟩
  · rw [g a (lt a ha), g b (lt b hb)] at e
    exact (List.getElem_inj hG).1 e
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    rw [g j (lt j hj)]; exact List.getElem_mem _

noncomputable def lay (T : Task) (S CS CW : List (Fin 129)) (live : Nat → Nat)
    (usp : Nat → List (List (FP × WAtom) × List (FP × WAtom))) (pb pbW : Nat → FP → FP) (word : Nat → Nat → FP) (us : Nat → FP)
    (ς γ γ1 γ2 : EP) (s1 s2 : Nat → EP) : Layout FP EP (Fin 129) T where
  pt i := nat i.1
  sl g := nat (if g = 0 then 0 else 128 + g)
  S := S
  B a := match a with | .inl x => openSet S T.fb x | .inr x => openSet (S.take T.w) T.f x
  c0 := ((2 : FP) ^ 8)⁻¹
  live := live
  att v := (List.range T.K).find? (live · = v)
  rm := Real.rm T
  msk i := Real.at' T (Real.rm T i) (Real.jOf T i)
  mxd := Real.at' T 5
  non := Real.at' T 6
  fin := Real.at' T 11
  usp := usp
  pb := pb
  pbW := pbW
  word := word
  us := us
  Xe := XP
  Φ := Example.trueFold T.M2
  CS := CS
  CW := CW
  ς := ς
  γ := γ
  γ1 := γ1
  γ2 := γ2
  s1 := s1
  s2 := s2

theorem sep129 {G : List (Fin 129)} (hG : G.Nodup) (h0 : ∀ i ∈ G, 1 ≤ i.1) {κ : Nat} (hκ : κ ≤ 64) :
    Sep (fun i : Fin 129 => (nat i.1 : FP)) (fun g => nat (if g = 0 then 0 else 128 + g)) G κ := by
  have hP : Fields.P = 16291530649 := rfl
  refine ⟨Distinct.of_inj hG fun i _ j _ e => Fin.ext (nat_inj (by omega) (by omega) e), fun a ha b hb e => ?_, fun i hi g hg e => ?_⟩
  · have := nat_inj (by split <;> omega) (by split <;> omega) e
    split at this <;> split at this <;> omega
  · have := h0 i hi
    have := nat_inj (by omega) (by split <;> omega) e
    split at this <;> omega

theorem lay_ok (T : Task) (hm : T.m ≤ 128) {S CS CW H : List (Fin 129)} (hS : S.Nodup) (hl : S.length = T.m)
    (h0 : ∀ i ∈ S, 1 ≤ i.1) (cs : CS.Nodup ∧ (∀ i ∈ CS, 1 ≤ i.1) ∧ CS.length = T.f ∧ ∀ j ∈ S, j ∉ H → j ∈ CS)
    (cw : CW.Nodup ∧ (∀ i ∈ CW, 1 ≤ i.1) ∧ CW.length = T.f ∧ ∀ j ∈ S.take T.w, j ∉ H → j ∈ CW)
    {live : Nat → Nat} (hlive : T.Live live)
    {usp : Nat → List (List (FP × WAtom) × List (FP × WAtom))} (hu : ∀ t, (usp t).length = 11 ∧ ∀ p ∈ usp t, ∀ x ∈ p.1 ++ p.2,
      match x.2 with | .nc p g => p < T.b ∧ g < T.κ | .sh j => j < 2816)
    {pb pbW : Nat → FP → FP} (p1 : ∀ n, IsPoly (T.fb + 1) (pb n)) (p2 : ∀ n, IsPoly (T.f + 1) (pbW n))
    (word : Nat → Nat → FP) (us : Nat → FP) {ς : EP} (hς : ς ≠ 0) (γ γ1 : EP) {γ2 : EP}
    (hγ : ∀ j, 1 ≤ j → j ≤ T.M2 → γ2 ≠ XP.emb (nat j)) (s1 s2 : Nat → EP) :
    (lay T S CS CW live usp pb pbW word us ς γ γ1 γ2 s1 s2).Ok H ∧
      (lay T S CS CW live usp pb pbW word us ς γ γ1 γ2 s1 s2).P.Fit1 ∧
      (lay T S CS CW live usp pb pbW word us ς γ γ1 γ2 s1 s2).P.Fit2 := by
  have hP : Fields.P = 16291530649 := rfl
  have z := T.sizes hm
  have o := T.open_sets 0
  have w := T.hwm
  have w2 := T.hw
  have m12 := T.M2_le hm
  have m2 : 1 ≤ T.M2 := by omega
  have nW : (S.take T.w).Nodup := hS.sublist (List.take_sublist _ _)
  have lW : (S.take T.w).length = T.w := by rw [List.length_take]; omega
  refine ⟨⟨sep129 hS h0 (by omega), hl, fun a => ?_, rfl, ?_, hlive, fun v i => ?_, Real.rm_range, fun i => Real.at_ok rfl _ _,
      Real.at_ok rfl 5, Real.at_ok rfl 6, Real.at_ok rfl 11, fun t => (hu t).2, p1, p2, spec_fields.1.1,
      ⟨Example.trueFold_ok m2 (by omega), rfl, rfl⟩, ⟨cs.1, sep129 cs.1 cs.2.1 (by omega), cs.2.2⟩,
      ⟨cw.1, sep129 cw.1 cw.2.1 (by omega), cw.2.2⟩, hς, hγ⟩,
    Real.lengths rfl rfl rfl rfl fun t => (hu t).1⟩
  · cases a with
    | inl x => exact openSet_ok hS (by omega) _
    | inr x => exact openSet_ok nW (by omega) _
  · have : (2 : FP) ^ 8 ≠ 0 := by decide +kernel
    have := Field.mul_inv_cancel this
    show ((2 : FP) ^ 8)⁻¹ * 2 ^ 8 = 1
    grind
  · constructor
    · intro e
      exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some e), show live i = v by simpa using List.find?_some e⟩
    · rintro ⟨hi, rfl⟩
      show (List.range T.K).find? (fun x => decide (live x = live i)) = some i
      cases e : (List.range T.K).find? fun x => decide (live x = live i) with
      | none => exact absurd (List.find?_eq_none.1 e i (List.mem_range.2 hi)) (by simp)
      | some j => rw [hlive.inj j i (List.mem_range.1 (List.mem_of_find?_eq_some e)) hi (by simpa using List.find?_some e)]

end MM.Packed.True'
