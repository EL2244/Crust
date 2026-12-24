import Refine.Serac.Proof.Honest.Lies
import Refine.Serac.Proof.Terms.Stages
/-! # The points that signers form from shared values -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Refine.Serac.Proof
open Refine.NunatakCores (block deg)
open Fips204 (Rq)
variable {g : key.Group} {S O : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Common.Bytes} {h : ℕ → Holding} {v : Values}

/-- The product with c, from transforms, modulo q. -/
theorem scale_plainQ {n : ℕ} (w : Rq) (s : List Mldsa.Poly) (i : Fin (n * 256)) :
    Common.scale (chal w) (fun l : Fin (n * 256) => Terms.plain s l.val) i =
      (Fips204.intt (Fips204.multiplyNTT (Fips204.ntt w) (Mldsa.rq s[i.val / 256]!)))[i.val % 256]! := by
  have := SeedEngine.Proof.isField_F.nontrivial
  let _ := Terms.Proof.isField_Fq.toField
  refine (AdjoinRoot.of (Polynomial.X ^ 11 - Polynomial.C 2 : Polynomial Fq)).injective ?_
  rw [Common.map_scale]
  exact Terms.Proof.scale_plain w s i
theorem Lies.scale {R : Type} [CommRing R] {x : ℕ → R} {z d O n} {y : ℕ → Common.Vec n R} {w : Common.Vec n R}
    (h : ∀ i, Lies x z d O (y · i) (w i)) (c : Fin 256 → ℤ) (i) : Lies x z d O (fun j => Common.scale c (y j) i) (Common.scale c w i) := by
  simp only [Common.scale, Common.ringMul]
  exact Lies.sum _ fun _ _ => (h _).smul _
theorem Lies.weighted {R : Type} [CommRing R] [Inhabited R] {x : ℕ → R} {z d O n} (a : Fin n → R) {y : ℕ → List R} {w : List R} (hw : w.length = n)
    (hy : ∀ j ∈ members O, (y j).length = n) (h : ∀ i < n, Lies x z d O (fun j => (y j)[i]!) w[i]!) :
    Lies x z d O (fun j => dot (List.ofFn a) (y j)) (dot (List.ofFn a) w) := by
  have e (l : List R) (hl : l.length = n) : dot (List.ofFn a) l = ∑ i, a i * l[i.val]! := by
    rw [← Terms.Proof.dot_ofFn]
    exact congrArg _ ((Terms.Proof.ofFn_map_get l hl id).trans (List.map_id _)).symm
  exact (Lies.sum Finset.univ fun i _ => (h i.val i.2).smul (a i)).congr (fun j hj => e _ (hy j hj)) (e _ hw)

theorem restOf_get {p} (hp : Row p) (sh : key.Share) (e : sh.group.profile = p) (c : Rq) {y : attempts.Block} (hy : FitBlock p y)
    (i : Fin (6 * 256)) (hi : y.stage.val = i.val / block p.cores) : (restOf sh c y)[i.val % block p.cores]! =
      (resQ y.points.val)[i.val % block p.cores]! - 16 * Common.scale (chal c) (fun l : Fin (6 * 256) => Terms.plain sh.s2.val l.val) i := by
  have z := hp.cores.block_eq
  have lt : i.val % block p.cores < y.points.val.length := by rw [hy.points.1]; exact Nat.mod_lt _ (by omega)
  obtain ⟨t, ht⟩ := z.2.1
  have div := Nat.div_add_mod i.val (block p.cores)
  have e1 : (sh.s2.val.drop (y.stage.val * (block p.cores / 256)))[i.val % block p.cores / 256]! = sh.s2.val[i.val / 256]! := by
    rw [List.getElem!_drop, hi]
    congr 1
    generalize i.val % block p.cores = r at *
    generalize i.val / block p.cores = s at *
    rw [← div, ht, Nat.mul_div_cancel_left _ (by norm_num), mul_assoc, Nat.mul_add_div (by norm_num), mul_comm]
  have e' : i.val % block p.cores % 256 = i.val % 256 := Nat.mod_mod_of_dvd _ z.2.1
  rw [scale_plainQ, restOf, e, NunatakCores.shifted, getElem!_pos (List.mapIdx _ _) _ (by simpa using lt), List.getElem_mapIdx, e1, e', resQ,
    getElem!_pos (List.map res _) _ (by simpa using lt), List.getElem_map]
  ring

theorem Shared.low (hs : Shared g S sh h v O) (t : Team g S sh layer) (c : Rq) (i : Fin (6 * 256)) :
    InQ g.profile S (fun j => (restOf (sh j) c ((h j).x (i.val / block g.profile.cores)))[i.val % block g.profile.cores]!) (v.low c i) := by
  have z := t.row.cores.block_eq
  have lt : i.val / block g.profile.cores < stages g.profile := Nat.div_lt_of_lt_mul (i.2.trans_eq (z.1.symm.trans (mul_comm _ _)))
  refine ((hs.ξ i).sub ((Lies.scale (y := fun j l => Terms.plain (sh j).s2.val l.val) hs.key.2 (chal c) i).smul 16)).congr (fun j hj => ?_) rfl
  have f := (hs.fit j hj).2 _ lt
  exact restOf_get t.row _ (by rw [(t.own j hj).1]) c f.1 i f.2
theorem Shared.masked (hs : Shared g S sh h v O) (fit : ∀ j ∈ members O, FitShare (sh j)) (c : Rq) :
    InP g.profile O (pointOf g sh h c) (v.masked g.profile.scale.val c) :=
  ((Lies.weighted _ hs.sizes.2.1 (fun j hj => by rw [resPs, List.length_map, (hs.kit j hj).1.u.1]) hs.test.1).add
    (Lies.weighted _ hs.sizes.2.2 (fun j hj => by rw [resPs, List.length_map, (fit j hj).gamma.1]) hs.test.2.1)).add hs.test.2.2
theorem Shared.failing (hs : Shared g S sh h v O) (D : ℕ) :
    InK g.profile O v.slot (fun j => failing (deg g.profile.cores) (h j).κ D) (v.failing D) :=
  Lies.sum _ fun a ha => hs.products a (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
theorem Shared.responses (hs : Shared g S sh h v O) (t : Team g S sh layer) (c : Rq) :
    ((List.range 1280).map fun i => ∑ j ∈ members S, (response (sh j) S c (h j).a)[i]!) = responded S h v c := by
  have tab {n : ℕ} (G : ℕ → Fq) : (List.range n).map G = List.ofFn fun i : Fin n => G i := List.ext_getElem (by simp) (by simp)
  have card : f g.profile < (members S).card := by have := t.row.sizes; have := t.signers.1; omega
  rw [show 1280 = 5 * 256 from rfl, tab, responded]
  refine congrArg _ (funext fun ⟨i, hi⟩ => ?_)
  rw [← rebuildQ (Lies.scale (y := fun j l => Terms.plain (sh j).s1.val l.val) hs.key.1 (chal c) ⟨i, hi⟩) card, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have len : i < (h j).a.y.val.length := by rw [(hs.fit j hj).1.y.1]; omega
  rw [scale_plainQ, response, NunatakCores.shifted, getElem!_pos (List.mapIdx _ _) _ (by simpa using len), List.getElem_mapIdx, resQ,
    getElem!_pos (List.map res _) _ (by simpa using len), List.getElem_map, (t.own j hj).2.1, one_mul]

end Refine.Serac
