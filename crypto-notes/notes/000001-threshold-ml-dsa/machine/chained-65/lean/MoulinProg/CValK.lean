import MoulinProg.CValBase
import Moulin.ValLog
/-! The check of a key generation in the terms of rows. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
noncomputable section
/-- The test on the kind keeps the kernel from unfolding the rows. -/
def segK (R : Par) : List (Nat × Nat) := if R.kind = .batch then [] else
  [(28092, 1), (2816, 0), (325, 11), (325, 5), (1472, 1), (64, 2), (1, 127), (1380, 1), (165, 0), (4380, 1), (1, 74), (1, 72)]
def rowK (R : Par) (lg : Log Val FP) (s : Val → FP) : RowD where
  n := nprod R
  nt := 0
  w0 := 0
  m := R.M2
  ι t := (segRows (segK R) 0).getD t 0
  u t := ((prodsOf lg s).getD t (0, 0)).1
  v t := ((prodsOf lg s).getD t (0, 0)).2
  tx _ := 0
  ty _ := 0
end
section
variable {R : Par} (s : Val → FP) (lg : Log Val FP) (t : Nat)
theorem yv_gen (a : (Layout.rows lg).length = nprod R) : R.layout.yv lg s t = (rowK R lg s).y t := by
  have := row_get (Layout.rows lg) (fun _ (x : FP × FP) => XP.emb x.2) (fun p => (p.1.eval s, p.2.eval s)) t 0 (0, 0)
  rw [a] at this
  refine this.trans ?_
  by_cases c : t < nprod R
  · rw [if_pos c, RowD.y, if_pos (show t < (rowK R lg s).n from c)]; rfl
  · rw [if_neg c, RowD.y, if_neg (show ¬ t < (rowK R lg s).n from c),
      if_neg (show ¬ t < (rowK R lg s).n + (rowK R lg s).nt from c)]
theorem xv_gen (γ : EP) (a : (Layout.rows lg).map (·.1) = segRows (segK R) 0 ∧ (Layout.rows lg).length = nprod R) : R.layout.xv lg γ s t = (rowK R lg s).x γ t := by
  have := row_get (Layout.rows lg) (fun i (x : FP × FP) => γ ^ i * XP.emb x.1) (fun p => (p.1.eval s, p.2.eval s)) t 0 (0, 0)
  rw [a.1, a.2] at this
  refine this.trans ?_
  by_cases c : t < nprod R
  · rw [if_pos c, RowD.x, if_pos (show t < (rowK R lg s).n from c), show (rowK R lg s).w0 + _ = (rowK R lg s).ι t from Nat.zero_add _]; rfl
  · rw [if_neg c, RowD.x, if_neg (show ¬ t < (rowK R lg s).n from c),
      if_neg (show ¬ t < (rowK R lg s).n + (rowK R lg s).nt from c)]
theorem range_map_get {α : Type} (L : List α) (g : α → Nat) (f : Nat → Nat) (h : ∀ t (ht : t < L.length), f t = g L[t]) : (List.range L.length).map f = L.map g :=
  List.ext_getElem (by simp) fun t h1 h2 => by simpa using h t (by simpa using h2)
theorem log_counts (cs) (l : (Val.ents R cs).length = nrel R) : (List.range (nrel R)).map (fun t => ((R.log cs).rel t).prods.length) = (Val.ents R cs).map (·.gate.prods.length) := by
  rw [← l]
  refine range_map_get _ _ _ fun t ht => ?_
  rw [Val.rel_eq]
  generalize Val.ents R cs = L at ht ⊢
  simp only [List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some, Pg.mapR, List.length_map, Pg.Ent.rel_prods]
end
section
variable {R : Par} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (ok : R.Ok) (cs : List Common) (s : Val → FP)
include hk hp ok in
theorem kg_of : R.kind = .keygen := by
  cases e : R.kind
  · rfl
  · exact absurd ⟨e, (ok.K_ok e).2⟩ hp
  · exact absurd e hk
theorem rep_add (a b c x : Nat) (h : a = b + c) : List.replicate a x = List.replicate b x ++ List.replicate c x := by
  rw [h, List.replicate_append_replicate]
include hk hp ok
theorem sizesK : True ∧ True ∧ 1 ≤ R.M2 ∧ R.M2 ≤ 2559 ∧ nprod R ≤ 972 * R.M2 ∧ True ∧
    R.k = 15 ∧ R.N = [] ∧ (segRows (segK R) 0).length = nprod R ∧ ((segK R).map (·.1)).sum = nrel R := by
  have e := kg_of hk hp ok
  have l : R.k = 15 := by rw [Par.k, if_neg hp, Par.lens, if_neg (by rw [e]; decide), List.length_map]; rfl
  rw [segRows_length]
  simp only [Par.M2, nprod, nrel, segK, e, reduceCtorEq, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  exact ⟨trivial, trivial, by omega, by omega, by omega, trivial, l, ok.N_nil hk hp, by omega, by omega⟩
/-- The shape of the log. -/
theorem shapeK : (R.log cs).R = nrel R ∧ (List.range (nrel R)).map (fun t => ((R.log cs).rel t).prods.length) =
    (segK R).flatMap fun x => List.replicate x.1 x.2 := by
  have h : Val.KB R := .inl (kg_of hk hp ok)
  have a := (Val.log_R cs (fun _ => 0) h ok).1
  refine ⟨a, ?_⟩
  have c : (Val.ents R cs).map (·.gate.prods.length) = Val.counts R := by
    rw [Val.counts, ← Val.shapes cs h ok, ← List.map_flatten, List.map_map]; rfl
  have d := log_counts cs (show (Val.ents R cs).length = nrel R by rw [Val.ents, nrel]; exact (Val.sh_counts (Val.shapes cs h ok)).1)
  rw [d, c, Val.counts, segK, if_neg (by rw [kg_of hk hp ok]; decide)]
  simp only [Pg.keygenShape, Pg.W1, List.flatten_cons, List.flatten_nil, List.map_append, List.map_replicate, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [rep_add 28092 18728 9364 1 rfl, rep_add 9364 7800 1564 1 rfl, rep_add 1380 736 644 1 rfl, rep_add 644 368 276 1 rfl,
    rep_add 276 184 92 1 rfl, rep_add 165 92 73 0 rfl, rep_add 4380 2336 2044 1 rfl, rep_add 2044 1168 876 1 rfl, rep_add 876 584 292 1 rfl]
  simp only [List.append_assoc]
theorem squaresK (t : Nat) (ht : t < nsq R) : (prodsOf (R.log cs) s).getD t (0, 0) = (s (.inl t), s (.inl t)) := (Val.squares cs s (.inl (kg_of hk hp ok)) ok ht).1
theorem rowsK : (Layout.rows (R.log cs)).map (·.1) = segRows (segK R) 0 ∧ (Layout.rows (R.log cs)).length = nprod R := by
  have a := shapeK hk hp ok cs
  have b : (Layout.rows (R.log cs)).map (·.1) = segRows (segK R) 0 :=
    numbered_fst (fun t => ((R.log cs).rel t).prods) _ _ (by rw [a.1]; exact a.2)
  exact ⟨b, by rw [← (sizesK hk hp ok).2.2.2.2.2.2.2.2.1, ← b, List.length_map]⟩
theorem xv_eq (γ : EP) (t : Nat) : R.layout.xv (R.log cs) γ s t = (rowK R (R.log cs) s).x γ t := xv_gen s _ t γ (rowsK hk hp ok cs)
theorem yv_eq (t : Nat) : R.layout.yv (R.log cs) s t = (rowK R (R.log cs) s).y t := yv_gen s _ t (rowsK hk hp ok cs).2
theorem fold1_eq (v : Nat → EP) (p : Nat) (ε : EP) : R.layout.fold1 v p ε = (trueFold R.M2).f1 v ε p ∧
    R.layout.fold1 v p ε = lsum (List.range 972) fun j =>
      lag (fun j => XP.emb (ptF j)) (List.range 972) j ε * v (R.M2 * j + p) := by
  have e : R.layout.fold1 v p ε = (trueFold R.M2).f1 v ε p :=
    (interp_pts (pt' := (trueFold R.M2).e1) (fun j hj => by
      have : j < 972 := List.mem_range.1 hj
      simp only [trueFold, if_pos this]; rfl) _ _).trans (interp_congr (fun j _ => by rw [Nat.mul_comm]; rfl) _)
  exact ⟨e, e⟩
theorem m1_expo {j : Nat} (h : 1 ≤ j) : R.layout.m1 (expo 972 j) = 2 + j := by
  have : 1 ≤ 972 := by decide
  show (if expo 972 j % 2 = 0 then 3 + (expo 972 j / 2 - 1) else 3 + (972 - 1) + expo 972 j / 2) = _
  unfold expo; split <;> split <;> omega
/-- The entries of steps 2 and 4. -/
theorem terms1_eq (γ c : EP) (lg : Log Val FP) : R.pts1.flatMap (fun e => coords XP (c * R.layout.term1 lg γ e s)) =
    (List.range (1944 - 2)).flatMap fun j => coords XP (c * (ip1 R.M2 (R.layout.xv lg γ s) (R.layout.yv lg s)
      (XP.emb (ptF (1 + j))) - R.layout.elt (3 + j) s)) := by
  have M : 1 ≤ 972 := by decide
  have e : R.pts1 = (List.range (1944 - 2)).map fun j => expo 972 (1 + j) := by
    rw [show 1944 - 2 = 971 + 971 from rfl, List.range_add, List.map_append, List.map_map, Par.pts1, tab, tab]
    refine congr (congrArg HAppend.hAppend (List.map_congr_left fun j hj => ?_)) (List.map_congr_left fun j hj => ?_)
    · have := List.mem_range.1 hj
      unfold expo; rw [if_pos (by omega)]; omega
    · simp only [Function.comp_def]; unfold expo; rw [if_neg (by omega)]; omega
  rw [e, List.flatMap_map]
  refine flatMap_congr' fun j _ => ?_
  rw [Layout.term1, m1_expo hk hp ok (by omega), show 2 + (1 + j) = 3 + j by omega, ip1]
  simp only [(fold1_eq hk hp ok _ _ _).1]; rfl
theorem terms2_eq (γ γ' c : EP) (lg : Log Val FP) : R.pts2.flatMap (fun ε => coords XP (c * R.layout.term2 lg γ γ' ε s)) =
    (List.range (2 * R.M2)).flatMap fun j => coords XP (c * (
      thru R.M2 (ext0 (R.layout.elt R.layout.ex0 s) fun p => R.layout.fold1 (R.layout.xv lg γ s) p γ') (pt2 j) *
      thru R.M2 (ext0 (R.layout.elt R.layout.ey0 s) fun p => R.layout.fold1 (R.layout.yv lg s) p γ') (pt2 j) -
      R.layout.elt (1944 + 3 + j) s)) := by
  have M := (sizesK hk hp ok).2.2.1
  have e : R.pts2 = (List.range (2 * R.M2)).map fun j => if j = 0 then 0 else j + 1 := by
    rw [show 2 * R.M2 = 2 * R.M2 - 1 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map, Par.pts2, tab]; rfl
  rw [e, List.flatMap_map]
  refine flatMap_congr' fun j _ => ?_
  have m : R.layout.m2 (if j = 0 then 0 else j + 1) = 1944 + 3 + j := by
    show 2 * 972 + 3 + (_ - 1) = _
    split <;> omega
  rw [Layout.term2, m]; rfl
theorem z1_eq (γ γ' : EP) (lg : Log Val FP) : R.layout.z1 lg γ (R.s2 cs) γ' s = (trueFold R.M2).z1 (R.layout.z0 lg γ s)
    (fun j => R.layout.elt (2 + j) s + sumE (cs.getD (R.k + 1) .nil) (j - 1)) γ' := by
  have M : 1 ≤ 972 := by decide
  have v : ∀ j, 1 ≤ j → R.layout.elt (R.layout.m1 (expo 972 j)) s + R.s2 cs (expo 972 j) =
      R.layout.elt (2 + j) s + sumE (cs.getD (R.k + 1) .nil) (j - 1) := fun j hj => by
    rw [Par.s2, m1_expo hk hp ok hj, show 2 + j - 3 = j - 1 by omega]; rfl
  refine (interp_perm (expo_perm M) _ _).trans ((interp_map (fun a _ b _ e => by
    unfold expo at e; split at e <;> split at e <;> omega) _ _).trans (interp_congr (fun j _ => ?_) _))
  by_cases c : j = 0
  · subst c
    have z : expo 972 0 = 0 := if_pos M
    rw [z, if_pos rfl, Layout.H1, if_pos rfl]
    refine congrArg (_ - ·) (lsum_congr fun i hi => ?_)
    have : i < 972 - 1 := List.mem_range.1 hi
    have x : expo 972 (i + 1) = 2 * (i + 1) := if_pos (by omega)
    rw [← x]; exact v _ (by omega)
  · rw [if_neg c, Layout.H1, if_neg (by unfold expo; split <;> omega)]
    exact v _ (by omega)
theorem z2_eq (γ γ' γ'' : EP) (lg : Log Val FP) : R.layout.z2 lg γ (R.s2 cs) γ' (R.s4 cs) γ'' s = (trueFold R.M2).z2
    (R.layout.z1 lg γ (R.s2 cs) γ' s) (fun j => R.layout.elt (R.layout.m2 j) s + R.s4 cs j) γ'' := rfl
theorem xy2_eq (γ γ' ε : EP) (lg : Log Val FP) :
    R.layout.X2 lg γ γ' s ε = thru R.M2 (ext0 (R.layout.elt R.layout.ex0 s) fun p => R.layout.fold1 (R.layout.xv lg γ s) p γ') ε ∧
    R.layout.Y2 lg γ' s ε = thru R.M2 (ext0 (R.layout.elt R.layout.ey0 s) fun p => R.layout.fold1 (R.layout.yv lg s) p γ') ε := ⟨rfl, rfl⟩
/-- Element e stands among the working values. -/
theorem elt_eq {e : Nat} (he : e ≤ 1944 + 2 * R.M2 + 3) : R.layout.elt e s = eltAt XP (fun n => s (.inl n)) (R.nsm + 8 * e) := XP.ofCoords_congr fun k hk' => by
  rw [dimP] at hk'
  show s (.inl (R.nsm + 8 * min e _ + k % 8)) = _
  rw [Nat.min_eq_left (by omega), Nat.mod_eq_of_lt hk']
end
end Threshold.JPf
