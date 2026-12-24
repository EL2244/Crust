import Refine.MoulinMajorityFull.Proof.CircuitStart
import Refine.MoulinMajorityFull.Proof.KeyMakingDefs
import Refine.MoulinMajorityFull.Proof.KeyRunOnQ0
open Moulin.Proof MoulinMajority
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

theorem scalesOf_reads {cls : Params} {k : Moulin.Proof.Class} (h : ClassReads cls k) : ScalesOf cls k.row := by
  intro b
  obtain ⟨-, h1, h2, -⟩ := h
  unfold scaleAt at2 at *
  have e0 : cls.scales.val[0]! = cls.scales.val.get ⟨0, by simp [cls.scales.property]⟩ := by
    rw [getElem!_pos _ _ (by simp [cls.scales.property])]; rfl
  have e1 : cls.scales.val[1]! = cls.scales.val.get ⟨1, by simp [cls.scales.property]⟩ := by
    rw [getElem!_pos _ _ (by simp [cls.scales.property])]; rfl
  split_ifs with hb hb'
  · omega
  · rw [e1]; exact h2
  · rw [e0]; exact h1
  · omega

theorem scales_small {cls : Params} {k : Moulin.Proof.Class} (h : ClassReads cls k) (b : ℕ) : (scaleAt cls b).natAbs < 2 ^ 31 := by
  rw [scalesOf_reads h b]
  cases k <;> split_ifs <;> simp [Class.row]

theorem dealtVal_congr (d : Bool → ℕ) (p q : Bool → ℕ → Moulin.Fp) (h0 : ∀ w < d false, p false w = q false w)
    (h1 : ∀ k < d true, p true k = q true k) (w : ℕ) : Prog.dealtVal d p w = Prog.dealtVal d q w := by
  unfold Prog.dealtVal
  split_ifs with a b
  · exact h0 w a
  · exact h1 _ (by omega)
  · rfl

theorem start_fine {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts0 : dealt.Points}
    (hpts : DealtAt t i o pts0) : (startModel pts0 (ptsG t i o)).Fine (ptsG t i o) := by
  subst htask
  have hc0 : 37135 ≤ ((Task.keygen (G := G) ρ).plan.count (Task.keygen (G := G) ρ) false).1 := by
    simp [Plan.count, Task.plan]; omega
  have hc1 : 10147 ≤ ((Task.keygen (G := G) ρ).plan.count (Task.keygen (G := G) ρ) true).1 := by
    simp [Plan.count, Task.plan]
  unfold startModel
  split
  · exact fine_start true _ (by simp [key_dealt])
  · next e =>
    have f := fine_start false (Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt dealt.Sizes.KEY false) ++
      (pts0.kept : alloc.vec.Vec field.Fp).val.take 10147) (sizesDealt dealt.Sizes.KEY)) (signs := 30984) (d := sizesDealt dealt.Sizes.KEY) (by rw [key_dealt]; norm_num)
    refine { f with dealt := fun w hw => ⟨(f.dealt w hw).1, fun ys => ?_⟩ }
    obtain ⟨hk, -, hp⟩ := hpts
    have d0 : sizesDealt dealt.Sizes.KEY false = 37135 := by rw [key_dealt]; rfl
    have d1 : sizesDealt dealt.Sizes.KEY true = 10147 := by rw [key_dealt]; rfl
    split_ifs at hp with hd
    · obtain ⟨⟨hl, hv⟩, -⟩ := hp
      obtain ⟨hkl, hkv⟩ := hk
      have hl' : 37135 ≤ (pts0.plain : alloc.vec.Vec field.Fp).val.length := hl ▸ hc0
      have hkl' : 10147 ≤ (pts0.kept : alloc.vec.Vec field.Fp).val.length := hkl ▸ hc1
      have hF : ∀ w < 37135, Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt dealt.Sizes.KEY false) ++
          (pts0.kept : alloc.vec.Vec field.Fp).val.take 10147) (sizesDealt dealt.Sizes.KEY) false w =
          ptsG (Task.keygen (G := G) ρ) i o false w := by
        intro w hw'
        simp only [Prog.ptsOf, d0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
          (hv w (by omega)).2]
        all_goals simp only [ptsG, plainTw, Bool.false_eq_true, ↓reduceIte, rd_tab, if_pos (lt_of_lt_of_le hw' hc0)]
      have hT : ∀ k < 10147, Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt dealt.Sizes.KEY false) ++
          (pts0.kept : alloc.vec.Vec field.Fp).val.take 10147) (sizesDealt dealt.Sizes.KEY) true k =
          ptsG (Task.keygen (G := G) ρ) i o true k := by
        intro k hk'
        simp only [Prog.ptsOf, d0, ↓reduceIte]
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp only [List.length_take, min_eq_left hl', Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, (hkv k (by omega)).2]
        all_goals simp only [ptsG, keptTw, ↓reduceIte, rd_tab, if_pos (lt_of_lt_of_le hk' hc1)]
      exact dealtVal_congr (sizesDealt dealt.Sizes.KEY) _ _ (fun w hw => hF w (by rwa [d0] at hw))
        (fun k hk => hT k (by rwa [d1] at hk)) w
    · exact absurd hp e

theorem ts_keeps (m : Prog) : m.testSquares.wait = m.wait ∧ m.testSquares.wires = m.wires ∧ m.testSquares.lists = m.lists ∧
    m.testSquares.used = m.used ∧ m.testSquares.dealt = m.dealt ∧ m.testSquares.signs = m.signs ∧
    m.testSquares.follows = m.follows ∧ m.testSquares.claims = m.claims ∧ m.testSquares.taken = m.taken ∧
    m.testSquares.landed = m.landed ∧ m.testSquares.values = m.values := by
  unfold Prog.testSquares; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem three_facts {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts0 : dealt.Points}
    (hpts : DealtAt t i o pts0) (r : Broadcast G) :
    (threeModel pts0 (ptsG t i o) r).Fine (ptsG t i o) ∧ (threeModel pts0 (ptsG t i o) r).Rooted ∧
    (∀ w, (threeModel pts0 (ptsG t i o) r).wait w = false) ∧
    (threeModel pts0 (ptsG t i o) r).values.length = 30984 ∧ (threeModel pts0 (ptsG t i o) r).landed = 30984 ∧
    (threeModel pts0 (ptsG t i o) r).count = 30984 ∧ (threeModel pts0 (ptsG t i o) r).products = 30984 ∧
    (threeModel pts0 (ptsG t i o) r).signs = 30984 ∧ (threeModel pts0 (ptsG t i o) r).taken false = 30984 ∧
    (threeModel pts0 (ptsG t i o) r).taken true = 33 ∧ (threeModel pts0 (ptsG t i o) r).dealt = sizesDealt dealt.Sizes.KEY ∧
    (threeModel pts0 (ptsG t i o) r).wires = 47283 ∧ (threeModel pts0 (ptsG t i o) r).lists = [] ∧
    (threeModel pts0 (ptsG t i o) r).kept.length ≤ 30984 ∧ (threeModel pts0 (ptsG t i o) r).used = ∅ := by
  have hS := start_fine htask hpts
  obtain ⟨e1, e2, e3, e4⟩ := startModel_facts pts0 (ptsG t i o)
  have hSd := startModel_dealt pts0 (ptsG t i o)
  have hSc : (startModel pts0 (ptsG t i o)).claims = (List.range 30984).map fun k => ⟨[(k, k)], none, false, none⟩ := by
    unfold startModel; split <;> simp [Prog.start]
  have hSo : (startModel pts0 (ptsG t i o)).wires = 47283 ∧ (startModel pts0 (ptsG t i o)).lists = [] ∧
      (startModel pts0 (ptsG t i o)).used = ∅ ∧ (∀ w, (startModel pts0 (ptsG t i o)).wait w = false) ∧
      (startModel pts0 (ptsG t i o)).landed = 0 := by
    unfold startModel; split <;> simp [Prog.start, key_dealt]
  have pre : (startModel pts0 (ptsG t i o)).PreTake true 33 := by
    simp only [Prog.PreTake, startModel_taken, hSd, key_dealt]; simp
  obtain ⟨-, f1, -, -, -⟩ := take_calls hS pre
  have hcl : ((startModel pts0 (ptsG t i o)).take true 33).2.claims.length = 30984 := by
    show (startModel pts0 (ptsG t i o)).claims.length = _; rw [hSc]; simp
  have pl : ((startModel pts0 (ptsG t i o)).take true 33).2.PreLand (landedSums 30984 r) := by
    show (startModel pts0 (ptsG t i o)).values.length + _ = ((startModel pts0 (ptsG t i o)).take true 33).2.claims.length
    rw [e3, hcl]; simp [landedSums]
  have f2 := f1.land pl
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ :=
    ts_keeps (((startModel pts0 (ptsG t i o)).take true 33).2.land (landedSums 30984 r))
  have hro := (rooted_squares (pts := ptsG t i o) (m := ((startModel pts0 (ptsG t i o)).take true 33).2.land (landedSums 30984 r))
    (by show 0 < ((startModel pts0 (ptsG t i o)).take true 33).2.claims.length; rw [hcl]; norm_num)
    ⟨by show (startModel pts0 (ptsG t i o)).signs ≤ (startModel pts0 (ptsG t i o)).dealt false
        rw [e1, hSd, key_dealt]; norm_num, by show (startModel pts0 (ptsG t i o)).signs < 2 ^ 31; rw [e1]; norm_num⟩).1
  refine ⟨f2.testSquares, hro, fun w => by rw [threeModel, k1]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [threeModel, k11]; show ((startModel pts0 _).values ++ _).length = _; rw [e3]; simp [landedSums]
  · rw [threeModel, k10]; exact hcl
  · rw [threeModel, Prog.count, k8]; exact hcl
  · rw [threeModel, Prog.products, k8]; show ((startModel pts0 _).claims.map _).sum = _
    rw [hSc, List.map_map]
    simp only [Function.comp_def, List.length_singleton]
    rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, mul_one]
  · rw [threeModel, k6]; exact e1
  · rw [threeModel, k9]; simp [Prog.land, Prog.take, startModel_taken]
  · rw [threeModel, k9]; simp [Prog.land, Prog.take, startModel_taken]
  · rw [threeModel, k5]; exact hSd
  · rw [threeModel, k2]; exact hSo.1
  · rw [threeModel, k3]; exact hSo.2.1
  · unfold threeModel Prog.testSquares
    split
    · show (startModel pts0 _).kept.length ≤ _; rw [e2]; simp
    · simp only [List.length_map, List.length_range]
      show (startModel pts0 _).signs ≤ _; rw [e1]
  · rw [threeModel, k4]; exact hSo.2.2.1

end Refine.MoulinMajorityFull.Key
