import Sylvanite.Proof.Impl.NizkDecsBase
import Sylvanite.Proof.Impl.NizkDecsLanes
import Sylvanite.Proof.Impl.Rs
import Sylvanite.Proof.Impl.MerklePart
import Sylvanite.Proof.Impl.Par
/-! `commit` builds the Merkle tree over the packed evaluations of the rows. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Impl.Merkle Lanes
variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

/-- `R` vectors of `n` entries. -/
def Shaped (buf : List (alloc.vec.Vec X4)) (R n : ℕ) : Prop :=
  buf.length = R ∧ ∀ r < R, buf[r]!.val.length = n

theorem clone_arr {n : Usize} (a : Array U64 n) : (core.clone.CloneArray n core.clone.CloneU64).clone a = .ok a := by
  obtain ⟨b, hb, e⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a (fun _ _ => rfl))
  rw [← e] at hb; exact hb

/-- `encode_row` does not depend on what `out` held. -/
theorem encode_row_eq (z : zq.Zq) (tw : Slice (rs.TwW 4#usize)) (row : Slice U64) (nc : Usize) :
    ∃ s : Slice X4, s.val.length = nc.val / 2 * 2 ∧ ∃ back : Slice X4 → alloc.vec.Vec X4, (∀ s', (back s').val = s'.val) ∧
      ∀ out, nizk_decs.encode_row z tw row nc out = (do let s1 ← rs.rs_encode z tw row s; .ok (back s1)) := by
  have c := clone_arr (Array.repeat 4#usize 0#u64)
  obtain ⟨i, e0, h0⟩ := WP.spec_imp_exists (Usize.div_spec nc (y := 2#usize) (by simp))
  obtain ⟨n, e1, h1⟩ := WP.spec_imp_exists (Usize.mul_spec (x := i) (y := 2#usize) (by scalar_tac))
  have hn : n.val = 2 * (nc.val / 2) := by scalar_tac
  have r := fun o => WP.spec_imp_exists
    (alloc.vec.Vec.resize_spec (core.clone.CloneArray 4#usize core.clone.CloneU64) o n _ c)
  obtain ⟨o, -, ho⟩ := r (alloc.vec.Vec.new X4)
  have lo : o.slice.val.length = 2 * (nc.val / 2) := (congrArg List.length ho).trans (by simpa using hn)
  refine ⟨o.slice, by omega, fun s => ⟨s⟩, fun _ => rfl, fun out => ?_⟩
  obtain ⟨o', e2, ho'⟩ := r out
  unfold nizk_decs.encode_row
  simp only [e0, e1, e2, lift, bind_tc_ok, uncurry, alloc.vec.Vec.deref_mut]
  rw [Rs.rs_encode_eq z tw row o'.slice o.slice ((congrArg List.length ho').trans (by simpa using hn)) lo]

theorem resize_rows (buf : alloc.vec.Vec (alloc.vec.Vec X4)) (n : Usize) :
    alloc.vec.Vec.resize (core.clone.CloneallocvecVec (core.clone.CloneArray 4#usize core.clone.CloneU64)) buf n
      (alloc.vec.Vec.new X4) ⦃ b => b.val.length = n.val ⦄ := by
  apply WP.spec_mono (alloc.vec.Vec.resize_spec
    (core.clone.CloneallocvecVec (core.clone.CloneArray 4#usize core.clone.CloneU64)) buf n _ (clone_vec_eq _ clone_arr _))
  intro b hb
  rw [hb]; simp

theorem encode_rows_spec (h : Zq.WF z q) (tw : Slice (rs.TwW 4#usize)) (rows : Slice VecU) (nc : Usize)
    (buf : alloc.vec.Vec (alloc.vec.Vec X4)) {ψ : ZMod q} {logn lc c0 R d : ℕ} {f}
    (hψ : ψ ^ 2 ^ logn = -1) (ht : Rs.CosetTab q tw.val ψ logn lc c0) (h2 : 2 ≤ lc) (h15 : lc ≤ 15)
    (hle : lc ≤ logn) (hc : (c0 + 4) * 2 ^ lc ≤ 2 ^ logn) (hM : IsMat q R d rows.val f) (hd : d ≤ 2 ^ lc)
    (hnc : nc.val = 2 ^ lc) :
    nizk_decs.encode_rows z tw rows nc buf ⦃ o => Shaped o.val R (2 ^ lc) ∧ ∀ r < R, ∀ x < 2 ^ lc, ∀ l < 4,
      ln o.val[r]!.val[x]! l < q ∧ (ln o.val[r]!.val[x]! l : ZMod q) =
        ∑ j ∈ range d, f r j * nttPoint logn ψ ((c0 + l) * 2 ^ lc + x) ^ j ⦄ := by
  unfold nizk_decs.encode_rows
  have l2 : rows.length = R := hM.len
  step with resize_rows as ⟨b0, hb0⟩
  unfold nizk_decs.encode_rows_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (alloc.vec.Vec X4) × Usize) => R - p.2.val)
    (fun p => p.2.val ≤ R ∧ p.1.val.length = R ∧ ∀ r < p.2.val, p.1.val[r]!.val.length = 2 ^ lc ∧
      ∀ x < 2 ^ lc, ∀ l < 4, ln p.1.val[r]!.val[x]! l < q ∧ (ln p.1.val[r]!.val[x]! l : ZMod q) =
        ∑ j ∈ range d, f r j * nttPoint logn ψ ((c0 + l) * 2 ^ lc + x) ^ j)
  · rintro ⟨b, r⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold nizk_decs.encode_rows_loop.body
    dsimp only
    split
    · have hi : r.val < R := by scalar_tac
      have hb' : r.val < b.val.length := a2 ▸ hi
      step with idx_spec as ⟨v, hv⟩
      step with vget_mut_spec as ⟨v1, back, hv1, hback⟩
      obtain ⟨s1, hs1, back1, hback1, e⟩ := encode_row_eq z tw v.deref nc
      rw [e, bind_assoc_eq]
      have row := hM.row _ hi
      rw [← hv] at row
      step with Rs.rs_encode_spec h tw v.deref s1 hψ ht h2 h15 hle hc (by
        obtain ⟨k, rfl⟩ : ∃ k, lc = k + 1 := ⟨lc - 1, by omega⟩
        rw [hs1, hnc, pow_succ]; omega)
        (by rw [deref_val, row.len]; exact hd) (by rw [deref_val]; exact row.bd) as ⟨s2, e1, e2⟩
      step as ⟨r1, hr1⟩
      refine ⟨by omega, by rw [hback, List.length_set]; exact a2, fun k hk => ?_, by omega⟩
      rw [hback, set_get' _ _ _ hb']; split_ifs with e
      · subst e
        rw [hback1]
        refine ⟨e1, fun x hx l hl => ⟨(e2 x hx l hl).1, (e2 x hx l hl).2.trans ?_⟩⟩
        rw [deref_val, eval_poly, row.len]
        exact sum_congr rfl fun j hj => by rw [row.val j (mem_range.1 hj)]
      · exact a3 k (by omega)
    · have hi : r.val = R := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨⟨a2, fun k hk => (a3 k (hi ▸ hk)).1⟩, fun k hk => (a3 k (hi ▸ hk)).2⟩
  · exact ⟨by simp, by simp only [hb0, Slice.len_val, l2], by simp⟩

theorem laneV_eq (a : List X4) (l : ℕ) : laneV a l = words (a.map (ln · l)) := by
  simp [laneV, words, ln]

theorem bits_lt (h : Zq.WF z q) : 1 ≤ z.bits.val ∧ z.bits.val < 64 := by
  have h1 := h.bits_lo
  have h2 := h.bits_hi
  have h3 := h.lt48
  have h4 := h.pos
  constructor
  · by_contra c
    have : z.bits.val = 0 := by omega
    rw [this] at h1 h2; simp at h1 h2; omega
  · have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 (h1.trans_lt h3); omega

set_option maxHeartbeats 400000 in
theorem hash_cosets_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (buf : Slice (alloc.vec.Vec X4)) (first : Usize)
    (tree : Slice Dg) {R : ℕ} (hR : R ≤ 2 ^ 13) (hb : Shaped buf.val R (2 ^ p.lc.val))
    (hv : ∀ r < R, ∀ x < 2 ^ p.lc.val, ∀ l < 4, ln buf.val[r]!.val[x]! l < q)
    (hf : first.val + 4 * 2 ^ p.lc.val ≤ 2 ^ 20) (ht : tree.length = 8 * 2 ^ p.lc.val) :
    nizk_decs.hash_cosets z p buf first tree ⦃ o => o.length = tree.length ∧ ∀ l < 4, ∀ x < 2 ^ p.lc.val,
        treeV o.val (4 * 2 ^ p.lc.val + l * 2 ^ p.lc.val + x) = hLeaf (Decs.dom p) (first.val + l * 2 ^ p.lc.val + x)
          (words (pack z.bits.val ((List.range R).map fun r => ln buf.val[r]!.val[x]! l))) ⦄ := by
  unfold nizk_decs.hash_cosets
  obtain ⟨b1, b2⟩ := bits_lt h
  have hlc : p.lc.val ≤ 14 := by have := hp.lc.2; have := hp.logn; omega
  have lb : buf.length = R := hb.1
  have um := usize_max_ge
  step with one_shl_spec p.lc (by omega) as ⟨nc, hnc⟩
  step with Pack.packed_words_spec z.bits buf.len 
    (by have := Nat.mul_le_mul hR b2.le; simp only [Slice.len_val, lb]; omega) as ⟨i1, hi1⟩
  step with alloc.vec.from_elem_spec _ _ i1 (clone_arr _) as ⟨lw, _, hlw⟩
  rw [Slice.len_val] at hi1
  rw [← hnc] at hb hv hf ht ⊢
  unfold nizk_decs.hash_cosets_loop
  apply loop.spec_decr_nat (fun (s : Slice Dg × alloc.vec.Vec X4 × Usize) => nc.val - s.2.2.val)
    (fun s => s.2.2.val ≤ nc.val ∧ s.2.1.length = i1.val ∧ s.1.length = tree.length ∧ ∀ l < 4, ∀ x < s.2.2.val,
        treeV s.1.val (4 * nc.val + l * nc.val + x) = hLeaf (Decs.dom p) (first.val + l * nc.val + x)
          (words (pack z.bits.val ((List.range R).map fun r => ln buf.val[r]!.val[x]! l))))
  · rintro ⟨t, w, x⟩ ⟨a1, a2, a3, a5⟩
    dsimp only at a1 a2 a3 a5 ⊢
    unfold nizk_decs.hash_cosets_loop.body
    split
    · have hx : x.val < nc.val := by scalar_tac
      have kl : tags.N_LEAF.val = 2 := by unfold tags.N_LEAF; rfl
      step with deref_mut_spec as ⟨s, back, hs, hback⟩
      step with pack_lanes_spec z.bits buf x s b1 b2 (fun r hr => by rw [hb.2 r (lb ▸ hr)]; exact hx)
        (fun r hr l hl => (hv r (lb ▸ hr) _ hx l hl).trans h.bits_hi)
        (by rw [← hi1, ← a2]; exact congrArg List.length hs) as ⟨s1, e1, e2⟩
      step as ⟨i0, h0⟩
      step as ⟨j1, h1⟩
      step as ⟨j2, h2⟩
      step as ⟨j3, h3⟩
      step with dtag_spec hp tags.N_LEAF i0 (by omega) (by omega) as ⟨t0, ht0⟩
      step with dtag_spec hp tags.N_LEAF j1 (by omega) (by omega) as ⟨t1, ht1⟩
      step with dtag_spec hp tags.N_LEAF j2 (by omega) (by omega) as ⟨t2, ht2⟩
      step with dtag_spec hp tags.N_LEAF j3 (by omega) (by omega) as ⟨t3, ht3⟩
      step with Xof.hash4_spec as ⟨d, hd⟩
      have tl : t.val.length = tree.length := a3
      step with aidx_spec as ⟨d0, hd0⟩
      step as ⟨m0, hm0⟩
      step as ⟨k0, hk0⟩
      step with supd t k0 d0 (by omega) as ⟨u1, l1, v1⟩
      step with aidx_spec as ⟨d1, hd1⟩
      step as ⟨m1, hm1⟩
      step as ⟨k1, hk1⟩
      step with supd u1 k1 d1 (by omega) as ⟨u2, l2, v2⟩
      step with aidx_spec as ⟨d2, hd2⟩
      step as ⟨m2, hm2⟩
      step as ⟨k2, hk2⟩
      step with supd u2 k2 d2 (by omega) as ⟨u3, l3, v3⟩
      step with aidx_spec as ⟨d3, hd3⟩
      step as ⟨m3, hm3⟩
      step as ⟨k3, hk3⟩
      step with supd u3 k3 d3 (by omega) as ⟨u4, l4, v4⟩
      step as ⟨x1, hx1⟩
      have hd' : ∀ l < 4, ∀ (tg : U64) i, (Array.make 4#usize [t0, t1, t2, t3]).val[l]! = tg →
          tg.bv = tag (Decs.dom p + tags.N_LEAF.val) i → digestV d.val[l]! = hLeaf (Decs.dom p) i
          (words (pack z.bits.val ((List.range R).map fun r => ln buf.val[r]!.val[x.val]! l))) := by
        intro l hl tg i e e'
        rw [hd l hl, e, e', kl, deref_val, hback, laneV_eq, e2 l hl, lb]; rfl
      have g0 := hd' 0 (by omega) t0 _ rfl ht0
      have g1 := hd' 1 (by omega) t1 _ rfl ht1
      have g2 := hd' 2 (by omega) t2 _ rfl ht2
      have g3 := hd' 3 (by omega) t3 _ rfl ht3
      have hu : ∀ k, treeV u4.val k = if k = k3.val then digestV d3 else if k = k2.val then digestV d2
          else if k = k1.val then digestV d1 else if k = k0.val then digestV d0 else treeV t.val k := by
        intro k; rw [v4, v3, v2, v1]; simp only [Function.update_apply]
      replace hk0 : k0.val = 4 * nc.val + x.val := by omega
      replace hk1 : k1.val = 5 * nc.val + x.val := by omega
      replace hk2 : k2.val = 6 * nc.val + x.val := by omega
      replace hk3 : k3.val = 7 * nc.val + x.val := by omega
      clear hm0 hm1 hm2 hm3 v1 v2 v3 v4 hd' ht0 ht1 ht2 ht3 hf ht um hlc hR hi1 b1 b2 kl lb
      refine ⟨by omega, ?_, l4.trans (l3.trans (l2.trans (l1.trans tl))), fun l hl y hy => ?_, by omega⟩
      · rw [← a2]; simp only [alloc.vec.Vec.length, hback]; exact e1.trans (congrArg List.length hs)
      · rw [hu]
        by_cases e : y = x.val
        · subst e
          interval_cases l
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hd0]
            convert g0 using 2; omega
          · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hd1]
            convert g1 using 2; omega
          · rw [if_neg (by omega), if_pos (by omega), hd2]
            convert g2 using 2; omega
          · rw [if_pos (by omega), hd3]
            convert g3 using 2; omega
        · have := a5 l hl y (by omega)
          interval_cases l <;>
            rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · have hx : x.val = nc.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨a3, hx ▸ a5⟩
  · exact ⟨by simp, hlw, rfl, by simp⟩

/-- The leaves of the tree that `commit` builds. -/
noncomputable def leafOf (z : zq.Zq) (p : nizk_decs.Decs) (R d : ℕ) (f : ℕ → ℕ → ZMod q) (x : ℕ) : Digest :=
  hLeaf (Decs.dom p) (2 ^ p.logn.val + x) (packF z.bits.val ((List.range R).map fun r =>
    ∑ j ∈ range d, f r j * nttPoint p.logn.val (p.psi.val : ZMod q) x ^ j))

theorem node_tag (hp : Decs.WF q p B) :
    nizk_decs.dtag p tags.N_NODE 0#usize ⦃ tg => nodeF tg = hNode (Decs.dom p) ⦄ := by
  have kn : tags.N_NODE.val = 3 := by unfold tags.N_NODE; rfl
  step with dtag_spec hp tags.N_NODE 0#usize (by omega) (by decide) as ⟨tg, htg⟩
  rw [nodeF, htg, kn]; rfl

theorem subtree_spec [NeZero q] (h : Zq.WF z q) (hp : Decs.WF q p B) (roots : Slice U64)
    (hr : IsVec q (2 ^ p.logn.val) roots.val fun k => (p.psi.val : ZMod q) ^ brv p.logn.val k)
    (rows : Slice VecU) {R d f} (hM : IsMat q R d rows.val f) (hR : R ≤ 2 ^ 13) (hd : d ≤ 2 ^ p.lc.val)
    (parts : Usize) (hm : 2 ^ p.logn.val = parts.val * (4 * 2 ^ p.lc.val)) {G : ℕ → Digest}
    (hG : Sylvanite.Merkle.IsTree (hNode (Decs.dom p)) p.logn.val (leafOf z p R d f) G)
    (buf : alloc.vec.Vec (alloc.vec.Vec X4)) (g : Usize) (hg : g.val < parts.val) :
    nizk_decs.subtree ⟨z, p, roots, rows, parts⟩ buf g ⦃ o => o.1.val.length = 2 * 2 ^ (p.lc.val + 2) ∧
      SubOk G (parts.val + g.val) 2 (p.lc.val + 2) o.1.val ⦄ := by
  unfold nizk_decs.subtree
  dsimp only
  obtain ⟨c1, c2⟩ := hp.lc
  have c3 := hp.logn
  have um := usize_max_ge
  have pn : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) c3
  step with one_shl_spec p.lc (by omega) as ⟨nc, hnc⟩
  have e4 : 2 ^ (p.lc.val + 2) = 4 * nc.val := by rw [pow_add, hnc]; omega
  rw [← hnc] at hm
  have ncp : 0 < nc.val := by rw [hnc]; positivity
  have b1 : (g.val + 1) * (4 * nc.val) ≤ 2 ^ p.logn.val := hm ▸ Nat.mul_le_mul_right _ hg
  have b2 : parts.val * 4 ≤ 2 ^ p.logn.val := hm ▸ Nat.mul_le_mul_left _ (by omega)
  have b3 : g.val * (4 * nc.val) + 4 * nc.val ≤ 2 ^ p.logn.val := by rwa [add_mul, one_mul] at b1
  step as ⟨top, htop⟩
  step as ⟨c, hc⟩
  have hc' : (c.val + 4) * 2 ^ p.lc.val ≤ 2 ^ p.logn.val := by rw [← hnc, hc]; convert b1 using 1; ring
  step with Rs.coset_tw_spec (W := 4#usize) h roots p.lc c hr.len hr.bd hr.val (by omega) (by omega) c3
    (by decide) hc' as ⟨tw, htw⟩
  step with encode_rows_spec h tw.deref rows nc buf hp.psi (by rw [deref_val]; exact htw) c1 (by omega)
    (by omega) hc' hM hd hnc as ⟨b1, s1, s2⟩
  step as ⟨i1, hi1⟩
  step with alloc.vec.from_elem_spec _ _ i1 (clone_arr _) as ⟨t, _, ht⟩
  step as ⟨i2, hi2⟩
  have et : top.val * i2.val = 2 ^ p.logn.val + g.val * (4 * nc.val) := by rw [htop, hi2, add_mul, hm]
  step with Usize.mul_spec (x := top) (y := i2) (by omega) as ⟨i3, hi3⟩
  step with deref_mut_spec as ⟨s, back, hs, hback⟩
  have ls : s.length = 8 * nc.val := (congrArg List.length hs).trans (ht.trans hi1)
  step with hash_cosets_spec h hp b1.deref i3 s hR (by rw [deref_val]; exact s1)
    (fun r hr x hx l hl => by rw [deref_val]; exact (s2 r hr x hx l hl).1) (by rw [← hnc]; omega)
    (by rw [← hnc]; exact ls) as ⟨o, o1, o3⟩
  step with node_tag hp as ⟨tg, htg⟩
  step with deref_mut_spec as ⟨s4, back1, hs4, hback1⟩
  have pp : 0 < parts.val := by omega
  have leaves : SubOk G top.val (p.lc.val + 2) (p.lc.val + 2) s4.val := by
    intro j j1 j2 y hy
    obtain rfl : j = p.lc.val + 2 := by omega
    rw [e4] at hy ⊢
    have y1 : y / nc.val < 4 := Nat.div_lt_of_lt_mul (by omega)
    have y2 : y % nc.val < nc.val := Nat.mod_lt _ ncp
    have y3 : y / nc.val * nc.val + y % nc.val = y := Nat.div_add_mod' _ _
    have := o3 _ y1 (y % nc.val) (hnc ▸ y2)
    rw [← hnc, add_assoc, add_assoc, y3, hi3, et] at this
    rw [hs4, hback, this, show top.val * (4 * nc.val) = _ from hi2 ▸ et, add_assoc, hG.leaf _ (by omega), leafOf, packF, List.map_map, deref_val]
    congr 3
    apply List.map_congr_left
    intro r hr
    obtain ⟨u1, u2⟩ := s2 r (List.mem_range.1 hr) _ (hnc ▸ y2) _ y1
    rw [← hnc] at u1
    rw [← hnc, add_mul, add_assoc, y3, hc, show 4 * g.val * nc.val = g.val * (4 * nc.val) by ring] at u2
    simp only [Function.comp]
    rw [← u2, ZMod.val_natCast, Nat.mod_eq_of_lt u1]
  step with build_part_spec tg top s4 (G := G) (L := p.lc.val + 2) (N := 2 ^ p.logn.val) (by omega)
    (htg ▸ hG.inner) (by omega) (by rw [e4, add_mul, ← hi2, et]; omega) pn
    (by rw [hs4, hback, e4]; exact o1.trans (by omega)) leaves as ⟨r, r1, r2⟩
  rw [hback1, ← htop]; exact ⟨r1, r2⟩

theorem commit_spec [NeZero q] (h : Zq.WF z q) (hp : Decs.WF q p B) (roots : Slice U64)
    (hr : IsVec q (2 ^ p.logn.val) roots.val fun k => (p.psi.val : ZMod q) ^ brv p.logn.val k)
    (rows : Slice VecU) {R d f} (hM : IsMat q R d rows.val f) (hR : R ≤ 2 ^ 13) (hd : d ≤ 2 ^ p.lc.val) :
    nizk_decs.commit z p roots rows ⦃ t => t.val.length = 2 * 2 ^ p.logn.val ∧
      Sylvanite.Merkle.IsTree (hNode (Decs.dom p)) p.logn.val
        (fun x => hLeaf (Decs.dom p) (2 ^ p.logn.val + x) (packF z.bits.val ((List.range R).map fun r =>
          ∑ j ∈ range d, f r j * nttPoint p.logn.val (p.psi.val : ZMod q) x ^ j))) (treeV t.val) ⦄ := by
  unfold nizk_decs.commit
  obtain ⟨c1, c2⟩ := hp.lc
  have c3 := hp.logn
  have um := usize_max_ge
  have pn : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) c3
  have pc : 2 ^ p.lc.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  step with Impl.Merkle.shl_spec p.logn (by omega) as ⟨n, hn⟩
  step with one_shl_spec p.lc (by omega) as ⟨nc, hnc⟩
  step as ⟨i1, hi1⟩
  have ncp : 0 < nc.val := by rw [hnc]; positivity
  step as ⟨parts, hparts⟩
  obtain ⟨k, hk⟩ : ∃ k, p.logn.val = k + (p.lc.val + 2) := ⟨p.logn.val - p.lc.val - 2, by omega⟩
  have e4 : 2 ^ (p.lc.val + 2) = 4 * 2 ^ p.lc.val := by rw [pow_add]; omega
  have hm : 2 ^ p.logn.val = 2 ^ k * (4 * 2 ^ p.lc.val) := by rw [hk, pow_add, e4]
  have hq : parts.val = 2 ^ k := by rw [hparts, hn, hi1, hnc, hm, Nat.mul_div_cancel _ (by positivity)]
  rw [← hq] at hm
  have pp : 0 < parts.val := by rw [hq]; positivity
  have b2 : parts.val * 4 ≤ 2 ^ p.logn.val := hm ▸ Nat.mul_le_mul_left _ (by omega)
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec _ _ i (clone_arr _) as ⟨tree, _, htree⟩
  obtain ⟨G, hG⟩ : ∃ G, Sylvanite.Merkle.IsTree (hNode (Decs.dom p)) p.logn.val (leafOf z p R d f) G :=
    ⟨_, Sylvanite.Merkle.build_isTree ..⟩
  have lp := Par.each_spec nizk_decs.Commit.Insts.Sylvanite_coreParJobVecVecArrayU644VecArrayU647VecArrayU647
    ⟨z, p, roots, rows, parts⟩ parts tree
    (fun g t => t.val.length = 2 * 2 ^ (p.lc.val + 2) ∧ SubOk G (parts.val + g) 2 (p.lc.val + 2) t.val)
    (fun m t => t.val.length = 2 * 2 ^ p.logn.val ∧ ∀ g < m, ∀ j, 2 ≤ j → j ≤ p.lc.val + 2 → ∀ x < 2 ^ j,
      treeV t.val ((parts.val + g) * 2 ^ j + x) = G ((parts.val + g) * 2 ^ j + x))
    (by simp [nizk_decs.Commit.Insts.Sylvanite_coreParJobVecVecArrayU644VecArrayU647VecArrayU647.scratch])
    (fun s g hg => subtree_spec h hp roots hr rows hM hR hd parts hm hG s g hg)
    (fun a g x hg ⟨a1, a2⟩ ⟨x1, x2⟩ => by
      dsimp only
      unfold nizk_decs.Commit.Insts.Sylvanite_coreParJobVecVecArrayU644VecArrayU647VecArrayU647.put
      step with deref_mut_spec as ⟨s, back, hs, hback⟩
      step as ⟨top, htop⟩
      have : (top.val + 1) * 2 ^ (p.lc.val + 2) ≤ 2 * 2 ^ p.logn.val := by
        rw [hm, e4, ← mul_assoc 2]; exact Nat.mul_le_mul_right _ (by omega)
      step with put_part_spec s top x.deref (G := G) (L := p.lc.val + 2) (by omega) (by rw [hs, a1]; exact this)
        (by rw [hs, a1]; omega) (by omega) (by rw [deref_val]; exact x1) (by rw [deref_val, htop]; exact x2)
        as ⟨r, r1, r2, r3⟩
      rw [hback]
      refine ⟨by rw [r1, hs, a1], fun g' hg' j j1 j2 y hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hg' with c | rfl
      · exact r2 _ (hs ▸ a2 g' c j j1 j2 y hy)
      · exact htop ▸ r3 j j1 j2 y hy)
    ⟨by rw [← hn, ← hi]; exact htree, by simp⟩
  step with lp as ⟨t1, l1, e1⟩
  -- All nodes from 4 parts on are in place.
  have low : ∀ i, 4 * parts.val ≤ i → i < 2 * 2 ^ p.logn.val → treeV t1.val i = G i := by
    intro i h1 h2
    obtain ⟨j, j1, j2⟩ : ∃ j, parts.val * 2 ^ j ≤ i ∧ i < parts.val * 2 ^ (j + 1) := by
      refine ⟨Nat.log 2 (i / parts.val), ?_, ?_⟩
      · exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.div_pos (by omega) pp).ne')).trans
          (Nat.mul_div_le _ _)
      · exact mul_comm parts.val _ ▸ (Nat.div_lt_iff_lt_mul pp).1 (Nat.lt_pow_succ_log_self (by omega) _)
    have j3 : 2 ≤ j := by
      by_contra c
      have : 2 ^ (j + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_left parts.val this
      omega
    have j4 : j ≤ p.lc.val + 2 := by
      by_contra c
      have : 2 ^ (p.lc.val + 2 + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_left parts.val this
      rw [pow_succ, e4, ← mul_assoc, ← hm] at this
      omega
    have w : 0 < 2 ^ j := by positivity
    have d1 : parts.val ≤ i / 2 ^ j := (Nat.le_div_iff_mul_le w).2 j1
    have d2 : i / 2 ^ j < parts.val * 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at j2; convert j2 using 1; ring)
    have := e1 (i / 2 ^ j - parts.val) (by omega) j j3 j4 (i % 2 ^ j) (Nat.mod_lt _ w)
    rwa [Nat.add_sub_cancel' d1, Nat.div_add_mod'] at this
  step with node_tag hp as ⟨tg, htg⟩
  step as ⟨i4, hi4⟩
  step as ⟨s, back, b3, b4, b5⟩
  have e8 : 2 ^ (k + 2) = 4 * parts.val := by rw [pow_add, hq]; omega
  have ls : s.val.length = 8 * parts.val := b4.trans (by omega)
  step with build_spec tg s (k + 2) (by omega) (by omega) as ⟨s1, l2, e2⟩
  have top : ∀ i, 1 ≤ i → i < 2 * 2 ^ (k + 2) → treeV s1.val i = G i := by
    refine (htg ▸ e2).unique ⟨fun x hx => ?_, fun i h1 h2 => hG.inner i h1 (by omega)⟩
    rw [← low _ (by omega) (by omega), treeV, treeV, b3, List.getElem!_slice _ _ _ _ (by omega), zero_add]
  have b5 : (back s1).val = t1.val.setSlice! 0 s1.val := by
    rw [b5]; simp [alloc.vec.Vec.val, alloc.vec.Vec.setSlice!]
  have all : ∀ i, 1 ≤ i → i < 2 * 2 ^ p.logn.val → treeV (back s1).val i = G i := fun i h1 h2 => by
    rw [b5, treeV]
    by_cases c : i < 8 * parts.val
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]; exact top i h1 (by omega)
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]; exact low i (by omega) h2
  refine ⟨by rw [b5, List.length_setSlice!, l1], fun x hx => ?_, fun i h1 h2 => ?_⟩
  · rw [all _ (by omega) (by omega)]; exact hG.leaf x hx
  · rw [all i h1 (by omega), all _ (by omega) (by omega), all _ (by omega) (by omega)]; exact hG.inner i h1 h2

end Sylvanite.Impl
