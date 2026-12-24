import Faest.Proof.SepHybridSim
/-! The hybrid argument for a tree distinguisher with a further oracle. -/
namespace Faest.Sep.Hybrid
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge

variable {C : Ctx} {X : Sig}

theorem treeTo_real (E : C.Ciph) (p : Prog C.TreeSig Bool) :
    (p.lift (treeTo C E)).lift (C.withE E).treeReal = p.lift (C.treeRealE E) := by
  rw [lift_lift]; congr 1; funext q
  cases q with
  | ro q => exact lift_ask (S := (C.withE E).TreeSig) _ _
  | tree mu δ => simp only [treeTo, lift_bind, lift_pure]; rw [lift_ask]; rfl

theorem treeTo_ideal (E : C.Ciph) (p : Prog C.TreeSig Bool) :
    (p.lift (treeTo C E)).lift (C.withE E).treeIdeal = p.lift C.treeIdeal := by
  rw [lift_lift]; congr 1; funext q
  cases q with
  | ro q => exact lift_ask (S := (C.withE E).TreeSig) _ _
  | tree mu δ =>
    simp only [treeTo, lift_bind, lift_pure]
    rw [lift_ask, (same_ideal E).tree mu δ, bind_assoc']
    exact bind_pure' _

theorem treeTo_trees (E : C.Ciph) {p : Prog C.TreeSig Bool} {n} (h : p.AtMost C.isTree n) :
    (p.lift (treeTo C E)).AtMost (C.withE E).isTree n :=
  AtMost.lift (S := C.TreeSig) (fun q => by
    cases q
    · exact atMost_ask (S := (C.withE E).TreeSig) _
    · exact (atMost_ask (S := (C.withE E).TreeSig) _).map _) h

noncomputable def prpX (hV : ViaCalls C) (B : C.RAdv X C.TreeSig Bool) (h J : Nat) : C.RAdv X PrpSig Bool :=
  (B.simulate (pass (hV h J).choose) ([], 0)).bind fun r => .pure r.1

noncomputable def prpList (hV : ViaCalls C) (qs : Nat) (B : C.RAdv X C.TreeSig Bool) : List (C.RAdv X PrpSig Bool) :=
  (List.range C.nh).flatMap fun h => (List.range (C.P.tau * qs)).map (prpX hV B h)

variable (hV : ViaCalls C) (B : C.RAdv X C.TreeSig Bool)

theorem inWorld_prpX (h J E x) : (prpX hV B h J).inWorld E x =
    (C.withE E).prpAdv ((C.withE E).muAdv ((B.inWorld E x).lift (treeTo C E)) h) J := by
  rw [prpX, inWorld_bind, inWorld_pass, prpAdv, muAdv, lift_lift, simulate_lift]
  congr 2; funext q s; exact (hV h J).choose_spec.1 q s E

theorem prpList_length (qs) : (prpList hV qs B).length = C.nh * (C.P.tau * qs) := by
  rw [prpList, Tree.Sz.length_flatMap_const _ (n := C.P.tau * qs) (by simp), List.length_range]

theorem prpList_uses {qs t n} (h1 : B.Asks (Sum.elim C.isTree fun _ => false) qs) (h2 : B.Uses t) :
    ∀ B' ∈ prpList hV n B, B'.Uses (t + 2 * qs * C.W) := by
  intro B' hB
  obtain ⟨h, -, hB⟩ := List.mem_flatMap.1 hB
  obtain ⟨J, -, rfl⟩ := List.mem_map.1 hB
  refine AtMost.map (AtMost.mono (uses_pass (hV h J).choose_spec.2 h1 h2 _) ?_) _
  rw [Nat.mul_right_comm, Nat.add_comm]; exact Nat.le_refl _

theorem sum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Rat) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem hybridTree_core (hP : ParamsOK C.P) (D : C.Law X) {qs} {η : Rat} (hη : 0 ≤ η)
    (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) (h1 : B.Asks (Sum.elim C.isTree fun _ => false) qs) :
    D.mean (fun E x => probROM ((B.inWorld E x).lift (C.treeRealE E))) ≤ ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh *
      (D.mean (fun E x => probROM ((B.inWorld E x).lift C.treeIdeal)) + ((prpList hV qs B).map (D.prp η)).sum) := by
  have := chain_tree D hP (fun E x => (B.inWorld E x).lift (treeTo C E)) hη hq fun E x =>
    treeTo_trees E (atMost_inWorld h1 E x)
  simp only [treeTo_real, treeTo_ideal] at this
  simp only [prpList, sum_flatMap, List.map_map, Function.comp_def, Law.prp, Law.prpReal, Law.prpIdeal, inWorld_prpX]
  exact this

theorem prp_sum_nonneg (D : C.Law X) (η) (l : List (C.RAdv X PrpSig Bool)) : 0 ≤ (l.map (D.prp η)).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih => exact Rat.add_nonneg (by unfold Law.prp; grind) ih

theorem hybridTree_of (hV : ∀ s T b, ViaCalls (faest s T b)) : HybridTree := by
  intro s T b qs t η hη hq ρ X D B u c
  have hP : ParamsOK (faest s T b).P := s.paramsOK
  refine ⟨prpList (hV s T b) qs B, Nat.le_of_eq (prpList_length ..), prpList_uses _ B c u, ?_⟩
  have h := hybridTree_core (hV s T b) B hP D hη hq c
  have h0 : 0 ≤ ρ := Rat.pow_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by grind))
    (Rat.le_trans (by decide) (one_le_renyi hq hP)))
  have h1 := Rat.mul_nonneg h0 (prp_sum_nonneg D η (prpList (hV s T b) qs B))
  change _ ≤ ρ * _ at h
  simp only [Law.tree]
  generalize D.mean _ = a at h ⊢
  generalize D.mean _ = a' at h ⊢
  grind

end Faest.Sep.Hybrid
