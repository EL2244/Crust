import Refine.Mqom.Proof.Line
import Refine.Mqom.Proof.Opened
import Refine.Mqom.Proof.AnswersGrid
/-! The lines of one tree at the point of its hidden leaf -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

def xAt (r : L P) (t : Tree Leaf P.ell) (aux : K) : Vector (L P) P.n :=
  .ofFn fun c => r * coord 0 aux c + t.total fun j s => (r + omega j) * coord s.seed s.w c
def uAt (r : L P) (t : Tree Leaf P.ell) : Vector (L P) P.eta :=
  .ofFn fun c => t.total fun j s => (r + omega j) * elem (maskShare P s.w s.v).val c

theorem xAt_eq (r : L P) (t aux) :
    xAt r t aux = x₀ t + scale r (solution #v[(t.map (·.seed)).sum, (t.map (·.w)).sum + aux]) := by
  ext c hc : 1
  have := coord_add (P := P) (t.map (·.seed)).sum (t.map (·.w)).sum 0 aux ⟨c, hc⟩
  rw [GF.add_zero] at this
  simp only [xAt, Vector.getElem_ofFn, L.add_mul, Tree.total_add, Tree.total_mul, Tree.total_coord, x₀, scale, solution,
    Vector.getElem_add, Vector.getElem_map]
  simp [this]
  grind

theorem uAt_eq (r : L P) (t) : uAt r t = u₀ t + scale r (u₁ t) := by
  ext c hc : 1
  simp only [uAt, Vector.getElem_ofFn, L.add_mul, Tree.total_add, Tree.total_mul, u₀, u₁, scale,
    Vector.getElem_add, Vector.getElem_map]
  grind

/-- The leaves of tree `e` that the verifier gets from the blocks `g 0, g 1, …` of the signature. -/
def shown (D : K → K → K) (P : Params) (salt : K) (e i : Nat) (g : Nat → K) : Tree Leaf P.ell :=
  (opened (fns P D) (nodeKey P salt e) i g P.ell).map
    (·.elim ⟨0, (g P.ell, g (P.ell + 1)), 0, 0⟩ fun u => ev (fns P D) (leaf salt e u))

theorem toList_shown {β : Type} (φ : Leaf → β) (salt : K) (e : Nat) {i : Nat} (hi : i < 2 ^ P.ell) (g : Nat → K) :
    (shown D P salt e i g).toList.map φ =
      (((opened (fns P D) (nodeKey P salt e) i g P.ell).map (·.getD 0)).toList.map
        fun u => φ (ev (fns P D) (leaf salt e u))).set i (φ ⟨0, (g P.ell, g (P.ell + 1)), 0, 0⟩) := by
  rw [shown, toList_opened _ _ _ hi, List.map_set, List.map_map]; rfl

theorem setSlice_slice {α : Type} (l : List α) (a b : Nat) : l.setSlice! a (l.slice a b) = l := by
  refine List.ext_getElem? fun j => ?_
  by_cases h : a ≤ j ∧ j - a < (l.slice a b).length
  · have h' := h.2
    simp only [List.slice, List.length_take, List.length_drop] at h'
    rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨h.1, h.2, by omega⟩, List.slice, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, Nat.add_sub_cancel' h.1]
  · exact List.setSlice!_getElem?_same _ _ _ _ (by omega)

theorem evaluate_spec (h : Set P p) (salt : K) {e i : Usize} (he : e.val < P.tau) (hi : i.val < 2 ^ P.ell)
    {chunk : Slice K} {g : Nat → K} (hc : chunk.val = tab (P.ell + 4) g) (leaves : alloc.vec.Vec U8)
    (hl : leaves.val.length + 32 * 2 ^ P.ell ≤ Usize.max) : keys.evaluate p salt e i chunk leaves ⦃ out =>
      let t := shown D P salt e.val i.val g
      Words out.1.1.val 64 ((xAt (omega i.val) t (g (P.ell + 2))).getD · 0) ∧
      out.1.2 = ⟨pack (uAt (omega i.val) t) 128⟩ ∧ out.2.1.val = chunk.val ∧
      bits out.2.2.val = bits leaves.val ++ (t.map (·.com)).toList.flatMap pairBits ∧
      out.2.2.val.length = leaves.val.length + 32 * 2 ^ P.ell ⦄ := by
  have hs := h.sizes
  have hd := h.depth
  have := usize_big
  have hcl : chunk.val.length = P.ell + 4 := by simp [hc]
  unfold keys.evaluate
  step as ⟨s, back, hs1, hs2, hback⟩
  have hs3 : s.val = tab P.ell g := by
    rw [hs1, hc, hd]; simp [List.slice, tab, ← List.map_take, List.take_range]
  step with expand_except_spec (D := D) h as ⟨seeds, s1, hpath, hseeds⟩
  have hg : ∀ j < P.ell, s.val.getD j 0 = g j := fun j hj => by simp [hs3, tab, hj]
  simp only [Bool.false_eq_true, ite_false] at hpath hseeds
  rw [opened_congr _ _ _ hg] at hseeds
  have hb : (back s1).val = chunk.val := by
    have : s1.val = s.val := by rw [hpath, hs3]; exact List.map_congr_left fun j hj => hs3 ▸ hg j (List.mem_range.1 hj)
    rw [hback, this, hs1, setSlice_slice]
  have hsl : seeds.val.length = 2 ^ P.ell := by rw [hseeds, length_toList]
  step with commit_spec (P := P) (D := D) as ⟨v, hv⟩
  step with streams_spec (P := P) (D := D) as ⟨w, hw⟩
  have hvl : v.val.length = 2 ^ P.ell := by simpa [hsl] using congrArg List.length hv
  have hwl : w.val.length = 2 ^ P.ell := by simpa [hsl] using congrArg List.length hw
  generalize back s1 = c at hb
  have at_c (j : Usize) (hj : j.val < P.ell + 4) : c.index_usize j ⦃ x => x = g j.val ⦄ := by
    step as ⟨x, hx⟩
    simp [hx, hb, hc, tab]
  step with at_c as ⟨c0, hc0⟩
  step as ⟨j1, hj1⟩
  step with at_c as ⟨c1, hc1⟩
  step as ⟨_, b1, _, hb1⟩
  step as ⟨_, b2, _, hb2⟩
  step as ⟨z, hz⟩
  step with append_pairs_spec as ⟨lv, hlv, hlv'⟩
  · simp [hb1, hvl, hl]
  step with fold_spec (t := shown D P salt e.val i.val g) h as ⟨f, hf⟩
  · rw [toList_shown _ _ _ hi]
    simp [hb2, List.map_set, hw, hseeds, hz, triple]
  step with line_new_spec (t := shown D P salt e.val i.val g) h as ⟨l, hline⟩
  · rwa [deref_val]
  step with point_spec h as ⟨r, hr⟩
  step as ⟨k0, hk0⟩
  step as ⟨k1, hk1⟩
  step as ⟨j2, hj2⟩
  step with at_c as ⟨c2, hc2⟩
  step as ⟨k2, hk2⟩
  step with embed_key_spec h as ⟨slope, hslope⟩
  step as ⟨x0, bx, hx0, hbx⟩
  step as ⟨rs, hrs⟩
  have h1 : Words x0.val 64 _ := hx0 ▸ hline.x0
  subst hr
  have h2 : Words rs.val 64 fun _ => omega (P := P) i.val := by rw [hrs]; simpa using words_repeat _
  step with add_products_spec h h1 h2 hslope.deref as ⟨x, hx⟩
  step as ⟨u0, hu0⟩
  step as ⟨u1, hu1⟩
  step with scale_spec h as ⟨u2, hu2⟩
  step as ⟨u3, hu3⟩
  have hk := hline.key_sum
  have hu := hline.u
  rw [pair_eq, Prod.mk.injEq] at hk hu
  refine ⟨?_, ?_, hb, ?_, by simp [hlv', hb1, hvl]⟩
  · rw [hbx, Array.from_slice_val _ _ hx.length, xAt_eq]
    refine hx.congr fun c hc => ?_
    have hc : c < P.n := by omega
    simp [getD_lt _ _ hc, scale, hk0, hk2, hk1, hk.1, hk.2, hc2, hj2, hd]
  · rw [hu3, hu2, hu0, hu1, hu.1, hu.2, uAt_eq, pack_add]
    congr 4
    exact Vector.ext fun c hc => (Vector.getElem_ofFn ..).trans (elem_pack _ ⟨c, hc⟩)
  · rw [hlv, toList_map, toList_shown _ _ _ hi]
    simp [hb1, List.map_set, hv, hseeds, pair_make, hc0, hc1, hj1, hd]

end Refine.Mqom
