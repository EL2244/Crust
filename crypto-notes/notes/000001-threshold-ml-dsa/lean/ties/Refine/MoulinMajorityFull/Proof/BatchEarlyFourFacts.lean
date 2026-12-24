import Refine.MoulinMajorityFull.Proof.BatchCircuit
import Refine.MoulinMajorityFull.Proof.BatchEarlyThree
import Refine.MoulinMajorityFull.Proof.KeyRunOnFacts
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

def threeB (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (k : ℕ) (r : Broadcast G) : Prog :=
  ((afterTakes (startOf sz pts0 pt) k).land (landedSums sz.signs.val r)).testSquares

theorem startOf_fine {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {t : MoulinMajority.Task G} (htb : t = .batch S key K) {i : Party G}
    {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0 ∨ (pts0.plain : alloc.vec.Vec field.Fp).val = []) :
    (startOf sz pts0 (Key.ptsG t i o)).Fine (Key.ptsG t i o) := by
  obtain ⟨hsg, hms, hkp, -, -⟩ := hsz
  have d0 : sizesDealt sz false = t.plan.signs + t.plan.masks := by simp [sizesDealt, hsg, hms]
  have d1 : sizesDealt sz true = t.plan.kept := by simp [sizesDealt, hkp]
  have hc0 : t.plan.signs + t.plan.masks ≤ (t.plan.count t false).1 := by subst htb; simp [Plan.count, Task.plan]; omega
  have hc1 : t.plan.kept ≤ (t.plan.count t true).1 := by subst htb; simp [Plan.count, Task.plan]
  unfold startOf
  split
  · exact fine_start true _ (by rw [d0, hsg]; omega)
  · next e =>
    have f := fine_start false (Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt sz false) ++
      (pts0.kept : alloc.vec.Vec field.Fp).val.take sz.kept.val) (sizesDealt sz)) (signs := sz.signs.val)
      (d := sizesDealt sz) (by rw [d0, hsg]; omega)
    refine { f with dealt := fun w hw => ⟨(f.dealt w hw).1, fun ys => ?_⟩ }
    rcases hpts with hpts | hpl
    · obtain ⟨hk, -, hp⟩ := hpts
      split_ifs at hp with hd
      · obtain ⟨⟨hl, hv⟩, -⟩ := hp
        obtain ⟨hkl, hkv⟩ := hk
        have hF : ∀ w < t.plan.signs + t.plan.masks, Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take
            (sizesDealt sz false) ++ (pts0.kept : alloc.vec.Vec field.Fp).val.take sz.kept.val) (sizesDealt sz) false w =
            Key.ptsG t i o false w := by
          intro w hw'
          simp only [Prog.ptsOf, d0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
            (hv w (by omega)).2]
          all_goals simp only [Key.ptsG, Key.plainTw, Bool.false_eq_true, ↓reduceIte, Key.rd_tab, if_pos (lt_of_lt_of_le hw' hc0)]
        have hT : ∀ k < t.plan.kept, Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt sz false) ++
            (pts0.kept : alloc.vec.Vec field.Fp).val.take sz.kept.val) (sizesDealt sz) true k = Key.ptsG t i o true k := by
          intro k hk'
          simp only [Prog.ptsOf, d0, ↓reduceIte]
          rw [List.getD_append_right _ _ _ _ (by simp)]
          simp only [List.length_take, hl, Nat.min_eq_left hc0, Nat.add_sub_cancel_left]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, (hkv k (by omega)).2]
          all_goals simp only [Key.ptsG, Key.keptTw, ↓reduceIte, Key.rd_tab, if_pos (lt_of_lt_of_le hk' hc1)]
        exact Key.dealtVal_congr (sizesDealt sz) _ _ (fun w hw => hF w (by rwa [d0] at hw))
          (fun k hk => hT k (by rwa [d1] at hk)) w
      · exact absurd hp e
    · exact absurd hpl e
theorem startOf_fields (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) :
    (startOf sz pts0 pt).signs = sz.signs.val ∧ (startOf sz pts0 pt).kept = [] ∧ (startOf sz pts0 pt).values = [] ∧
    (startOf sz pts0 pt).dealt = sizesDealt sz ∧ (startOf sz pts0 pt).taken = (fun b => if b then 0 else sz.signs.val) ∧
    (startOf sz pts0 pt).claims = (List.range sz.signs.val).map (fun k => ⟨[(k, k)], none, false, none⟩) ∧
    (startOf sz pts0 pt).wires = sizesDealt sz false + sizesDealt sz true + 1 ∧ (startOf sz pts0 pt).lists = [] ∧
    (startOf sz pts0 pt).used = ∅ ∧ (∀ w, (startOf sz pts0 pt).wait w = false) ∧ (startOf sz pts0 pt).landed = 0 := by
  unfold startOf; split <;> simp [Prog.start]

theorem threeB_facts {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {t : MoulinMajority.Task G} (htb : t = .batch S key K) (hK : 0 < K ∧ K ≤ 32)
    {i : Party G}
    {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0 ∨ (pts0.plain : alloc.vec.Vec field.Fp).val = []) (r : Broadcast G) :
    let M := threeB sz pts0 (Key.ptsG t i o) (5632 * K) r
    M.Fine (Key.ptsG t i o) ∧ M.Rooted ∧ (∀ w, M.wait w = false) ∧ M.values.length = 62716 * K ∧
    M.landed = 62716 * K ∧ M.count = 62716 * K ∧ M.products = 62716 * K ∧ M.signs = 62716 * K ∧
    M.taken false = 62716 * K ∧ M.taken true = 5632 * K + 2816 ∧ M.dealt = sizesDealt sz ∧
    M.wires = sizesDealt sz false + sizesDealt sz true + 1 ∧ M.lists = [] ∧ M.used = ∅ := by
  intro M
  have hS := startOf_fine htb hsz hpts
  obtain ⟨e1, e2, e3, eD, eT, eC, eW, eL, eU, eWt, eLd⟩ := startOf_fields sz pts0 (Key.ptsG t i o)
  obtain ⟨hsg, hms, hkp, -, -⟩ := hsz
  have hsg' : sz.signs.val = 62716 * K := by rw [hsg, htb]; rfl
  have hms' : sz.masks.val = 3981 * K := by rw [hms, htb]; rfl
  have hkp' : sz.kept.val = 6130 * K + 2816 := by rw [hkp, htb]; rfl
  have pre1 : (startOf sz pts0 (Key.ptsG t i o)).PreTake true (5632 * K) := by
    simp only [Prog.PreTake, eT, eD, sizesDealt, hkp', if_true]; omega
  obtain ⟨-, f1, c1, -, -⟩ := take_calls hS pre1
  have pre2 : ((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * K)).2.PreTake true 2816 := by
    simp only [Prog.PreTake, Prog.take, Function.update_self, eT, eD, sizesDealt, hkp', if_true]; omega
  obtain ⟨-, f2, c2, -, -⟩ := take_calls f1 pre2
  have hcl : (afterTakes (startOf sz pts0 (Key.ptsG t i o)) (5632 * K)).claims.length = 62716 * K := by
    show (startOf sz pts0 (Key.ptsG t i o)).claims.length = _; rw [eC, List.length_map, List.length_range, hsg']
  have pl : (afterTakes (startOf sz pts0 (Key.ptsG t i o)) (5632 * K)).PreLand (landedSums sz.signs.val r) := by
    show (startOf sz pts0 _).values.length + _ = (afterTakes (startOf sz pts0 (Key.ptsG t i o)) (5632 * K)).claims.length
    rw [e3, hcl]; simp [landedSums, hsg']
  have f3 := f2.land pl
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ :=
    Key.ts_keeps ((afterTakes (startOf sz pts0 (Key.ptsG t i o)) (5632 * K)).land (landedSums sz.signs.val r))
  have hro := (rooted_squares (pts := Key.ptsG t i o)
    (m := (afterTakes (startOf sz pts0 (Key.ptsG t i o)) (5632 * K)).land (landedSums sz.signs.val r))
    (by show 0 < (afterTakes (startOf sz pts0 (Key.ptsG t i o)) (5632 * K)).claims.length; rw [hcl]; omega)
    ⟨by show (startOf sz pts0 _).signs ≤ (startOf sz pts0 _).dealt false
        rw [e1, eD, sizesDealt, if_neg (by decide), hsg', hms']; omega,
      by show (startOf sz pts0 _).signs < 2 ^ 31; rw [e1, hsg']; omega⟩).1
  refine ⟨f3.testSquares, hro, fun w => by simp only [M, threeB, k1]; simp [Prog.land], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp only [M, threeB, k2, k3, k4, k5, k6, k9, k10, k11]; simp [Prog.land, Prog.take, afterTakes,
    Prog.count, Prog.products, e1, e2, e3, eD, eT, eC, eW, eL, eU, hsg', landedSums, Prog.testSquares, apply_ite Prog.claims])
  simp only [Function.comp_def, List.length_singleton, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul,
    mul_one]
theorem four_ready {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {t : MoulinMajority.Task G} (htb : t = .batch S key K) (hK : 0 < K ∧ K ≤ 32)
    {i : Party G} {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0 ∨ (pts0.plain : alloc.vec.Vec field.Fp).val = []) (r : Broadcast G)
    {c : program.Program} {cx : program.Wires}
    (hcx : IsW c cx ((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * K)).1) :
    let m := threeB sz pts0 (Key.ptsG t i o) (5632 * K) r
    m.waiting = 0 ∧ 62716 * K ≤ m.signs ∧ m.PreTake false (3136 * K) ∧ m.Fits (2816 * K + newRoom K) ∧
      m.Spare (3136 * K) ∧ Circ.Holds m cx (5632 * K) (fun _ => Key.ptsG t i o true) := by
  dsimp only
  obtain ⟨hF, -, hw, hvl, hl, hc, hp, hs, htf, htt, hd, hwi, hli, hu⟩ := threeB_facts htb hK hsz hpts r
  have hsz' := hsz
  obtain ⟨hsg, hms, hkp, -, -⟩ := hsz'
  have hsg' : sz.signs.val = 62716 * K := by rw [hsg, htb]; rfl
  have hms' : sz.masks.val = 3981 * K := by rw [hms, htb]; rfl
  have hkp' : sz.kept.val = 6130 * K + 2816 := by rw [hkp, htb]; rfl
  have d0 : sizesDealt sz false = 66697 * K := by simp [sizesDealt, hsg', hms']; ring
  have d1 : sizesDealt sz true = 6130 * K + 2816 := by simp [sizesDealt, hkp']
  refine ⟨?_, by rw [hs], ?_, ?_, ?_, ?_⟩
  · simp only [Prog.waiting, hc, hvl]; omega
  · simp only [Prog.PreTake, htf, hd, d0]; omega
  · refine ⟨?_, ?_⟩
    · rw [hwi, d0, d1]; simp only [newRoom]; omega
    · rw [hli]; simp only [newRoom, List.length_nil]; omega
  · simp only [Spare, hc, hp]; omega
  · have hS := startOf_fine htb hsz hpts
    obtain ⟨-, -, -, eD, eT, -, -, -, -, -, -⟩ := startOf_fields sz pts0 (Key.ptsG t i o)
    have pre1 : (startOf sz pts0 (Key.ptsG t i o)).PreTake true (5632 * K) := by
      simp only [Prog.PreTake, eT, eD, d1, if_true]; omega
    obtain ⟨-, f1, -, h1, -⟩ := take_calls hS pre1
    have pre2 : ((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * K)).2.PreTake true 2816 := by
      simp only [Prog.PreTake, Prog.take, Function.update_self, eT, eD, d1, if_true]; omega
    obtain ⟨g2, -, -, -, -⟩ := take_calls f1 pre2
    have h3 := (h1.grows g2).land (landedSums sz.signs.val r)
    have h4 : (threeB sz pts0 (Key.ptsG t i o) (5632 * K) r).Has ((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * K)).1
        (5632 * K) (fun _ => after ((startOf sz pts0 (Key.ptsG t i o)).taken true) (Key.ptsG t i o true)) := by
      unfold threeB Prog.testSquares
      split
      · exact h3
      · exact ⟨h3.len, h3.listed, h3.val⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hcx.1]; rfl
    · rw [← hcx.1]
      refine h4.congr fun ys j hj => ?_
      simp [after, eT]
    · rintro ⟨j, -, e⟩
      rw [hw] at e
      exact Bool.false_ne_true e
theorem threeB_follows {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {sz : dealt.Sizes} {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0) (hi : i ∈ t.dealers) (hn : 0 < t.plan.signs + t.plan.masks) (pt : Bool → ℕ → Fp)
    (k : ℕ) (r : Broadcast G) : (threeB sz pts0 pt k r).follows = false := by
  obtain ⟨-, -, hp⟩ := hpts
  rw [if_pos hi] at hp
  have hne : (pts0.plain : alloc.vec.Vec field.Fp).val ≠ [] := by
    intro e; have := hp.1.1; rw [e] at this; cases t <;> simp [Plan.count] at this
  simp only [threeB, Key.ts_keeps]
  unfold startOf
  rw [if_neg hne]
  simp [afterTakes, Prog.land, Prog.take, Prog.start]
end Refine.MoulinMajorityFull.Batch
