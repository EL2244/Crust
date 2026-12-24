import FaestRefine.Proof.SignDefs
import FaestRefine.Proof.Quicksilver
import FaestRefine.Proof.WiresLinear
/-! quicksilver.rs: OWFProve -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits Lift
variable (E : Env)
namespace Prove

def point (i : Nat) : K := ⟨.ofNat 128 i⟩
/-- `a₀ b₀ + … + a₆ b₆` -/
def sum7 (a b : Nat → K) : K := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 + a 5 * b 5 + a 6 * b 6

theorem dot7 (a b : Std.Array K 7#usize) : (List.zipWith (· * ·) a.val b.val).sum = sum7 (a.val[·]!) (b.val[·]!) := by
  rw [← Enc.tab_eq (l := a.val) (n := 7) (f := (a.val[·]!)) default (by simp) (by simp),
    ← Enc.tab_eq (l := b.val) (n := 7) (f := (b.val[·]!)) default (by simp) (by simp), Wires.zipWith_tab]
  simp [tab, List.range_succ, sum7, GF.add_assoc, GF.add_zero]

def table : List (List Nat) := [
  [1, 0, 0, 0, 0, 0, 0],
  [0x9555555555555555555555555555551d, 0x6db6db6db6db6db6db6db6db6db6db5b, 0xedb6db6db6db6db6db6db6db6db6db19, 0x924924924924924924924924924924d8, 0xadb6db6db6db6db6db6db6db6db6db38, 0x38e38e38e38e38e38e38e38e38e38e24, 0x1249249249249249249249249249249b],
  [0xeaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd, 0x1249249249249249249249249249249b, 0xd6db6db6db6db6db6db6db6db6db6ddf, 0xe85e85e85e85e85e85e85e85e85e859e, 0x24924924924924924924924924924936, 0x36db6db6db6db6db6db6db6db6db6dad, 0xd42f42f42f42f42f42f42f42f42f429c],
  [0x7222222222222222222222222222221a, 0x6db6db6db6db6db6db6db6db6db6db5a, 0x8b6db6db6db6db6db6db6db6db6db69d, 0x94f94f94f94f94f94f94f94f94f94fdd, 0xe6db6db6db6db6db6db6db6db6db6dc7, 0xf94f94f94f94f94f94f94f94f94f9487, 0x1f94f94f94f94f94f94f94f94f94f940],
  [0xcbbbbbbbbbbbbbbbbbbbbbbbbbbbbbdc, 0xd42f42f42f42f42f42f42f42f42f429c, 0x371c71c71c71c71c71c71c71c71c71dc, 0x69f29f29f29f29f29f29f29f29f29f1c, 0x2e85e85e85e85e85e85e85e85e85e849, 0xb60d60d60d60d60d60d60d60d60d608e, 0xd9f29f29f29f29f29f29f29f29f29f47],
  [0x988888888888888888888888888888c7, 0x871c71c71c71c71c71c71c71c71c7187, 0xe6db6db6db6db6db6db6db6db6db6dc7, 0xf94f94f94f94f94f94f94f94f94f9487, 0x61c71c71c71c71c71c71c71c71c71c40, 0x7e53e53e53e53e53e53e53e53e53e500, 0x1f94f94f94f94f94f94f94f94f94f940],
  [0x5eeeeeeeeeeeeeeeeeeeeeeeeeeeeec0, 0x417a17a17a17a17a17a17a17a17a1780, 0x61c71c71c71c71c71c71c71c71c71c40, 0x7e53e53e53e53e53e53e53e53e53e500, 0x20bd0bd0bd0bd0bd0bd0bd0bd0bd0bc0, 0x3f29f29f29f29f29f29f29f29f29f280, 0x1f94f94f94f94f94f94f94f94f94f940]]
def entry (j i : Nat) : K := ⟨.ofNat 128 ((table.getD j []).getD i 0)⟩

theorem inverts : ∀ j < 7, ∀ k < 7, sum7 (entry j) (point · ^ k) = if j = k then 1 else 0 := by decide +kernel

theorem interpolation_spec : quicksilver.INTERPOLATION ⦃ r => ∀ j < 7, ∀ i < 7, r.val[j]!.val[i]! = entry j i ⦄ := by
  simp only [quicksilver.INTERPOLATION, gf128.Gf128.new, bind_tc_ok, spec_ok]
  decide +kernel

theorem recover (p : List K) {j : Nat} (hj : j < 7) : sum7 (entry j) (fun i => E.C.low7 p (point i)) = p.getD j 0 := by
  have : sum7 (entry j) (fun i => E.C.low7 p (point i)) = sum7 (p.getD · 0) fun k => sum7 (entry j) (point · ^ k) := by
    simp only [low7_eq, sum7]; grind
  rw [this, sum7]
  simp (disch := omega) only [inverts j hj]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  all_goals simp only [Nat.reduceEqDiff, if_true, if_false]; grind

theorem interpolate_spec (s : Slice (alloc.vec.Vec K)) (c : Usize) (p : List K) (hs : s.val.length = 7)
    (h : ∀ i < 7, c.val < s.val[i]!.val.length ∧ s.val[i]!.val[c.val]! = E.C.low7 p (point i)) :
    quicksilver.interpolate s c ⦃ r => r.val = tab 7 (p.getD · 0) ⦄ := by
  unfold quicksilver.interpolate quicksilver.interpolate_loop0 quicksilver.interpolate_loop1 params.DEGREE
  step
  refine spec_bind (Wires.fill_all _ (fun i y => y = E.C.low7 p (point i)) _ ?_ ?_) fun v hv => ?_
  · intro i it it' y hi e _ _
    have := h i.val hi
    rw [← bang _ _ (by scalar_tac)] at this
    simp only [quicksilver.interpolate_loop0.body, e]; step*
    rw [a_post, ← this.2, g_post, bang]; simp only [v_post]
  · intro it it' a e; simp [quicksilver.interpolate_loop0.body, e]
  refine spec_mono (Wires.fill_all _ (fun j y => y = p.getD j 0) _ ?_ ?_) fun r hr => ?_
  · intro j it it' y hj e _ _
    simp only [quicksilver.interpolate_loop1.body, e, bind_tc_ok]
    step with interpolation_spec as ⟨t, ht⟩
    step*
    have : g = p.getD j.val 0 := by
      rw [g_post, dot7, ← recover E p hj, a1_post, bang]
      simp (disch := decide) only [sum7, ht j.val hj, hv]
    rw [a2_post, this]
  · intro it it' a e; simp [quicksilver.interpolate_loop1.body, e]
  · exact Wires.list_bang_ext (by simp [tab]) fun i hi => by rw [hr i (by simpa using hi), tab_bang _ (by simpa using hi)]

theorem bits_spec (s : Slice K) (d : Nat → Bool) {M : BitMatrix} (hn : s.val.length ≤ 960) (hM : Is M 1 s.val.length fun _ => d)
    (a : alloc.vec.Vec K) (b : alloc.vec.Vec (Std.Array K 7#usize)) (ha : a.val = []) (hb : b.val = []) :
    quicksilver.coefficients_loop0 ⟨0#usize, s.len⟩ M s a b ⦃ bits out =>
      bits.val = tab s.val.length (fun i => .ofBool (d i)) ∧ out.val.map (·.val) = s.val.map fun v => [0, 0, 0, 0, 0, v * v, v] ⦄ := by
  refine index_loop _ (fun k (x : alloc.vec.Vec K × alloc.vec.Vec (Std.Array K 7#usize)) =>
    x.1.val = tab k (fun i => .ofBool (d i)) ∧ x.2.val.map (·.val) = (s.val.take k).map fun v => [0, 0, 0, 0, 0, v * v, v])
    _ _ _ _ (by simp) (by simp [tab, *]) ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨hx, hy⟩
    dsimp only at hx hy
    have hi : i.val < s.val.length := by simpa using hi
    have lx : x.val.length = i.val := by simp [hx, tab]
    have ly : y.val.length = i.val := by simpa [hi.le] using congrArg List.length hy
    simp only [quicksilver.coefficients_loop0.body, e, bind_tc_ok]
    step with get_spec hM as ⟨c, hc⟩
    step*
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [bits1_post, hx, Enc.tab_succ, g1_post, g_post, hc]; cases d i.val <;> rfl
    · rw [List.take_succ_eq_append_getElem hi]
      simp only [out1_post, List.map_append, hy, List.map_singleton, g4_post, g3_post, g2_post, Array.make, Array.from_val]
  · rintro it it' ⟨x, y⟩ e h
    simpa [quicksilver.coefficients_loop0.body, e] using h

theorem evaluations_spec {W₀ W₁ : quicksilver.Wires} (ps : List (List K))
    (h : ∀ x, W₀.plus_multiple W₁ x ⦃ W => W.constraints x ⦃ r => r.val = ps.map (E.C.low7 · x) ⦄ ⦄)
    (v : alloc.vec.Vec (alloc.vec.Vec K)) (hv : v.val = []) :
    quicksilver.coefficients_loop1 ⟨0#usize, params.DEGREE⟩ W₀ W₁ v ⦃ r =>
      r.val.map (·.val) = tab 7 fun i => ps.map (E.C.low7 · (point i)) ⦄ := by
  unfold params.DEGREE
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec K)) => r.val.map (·.val) = tab k fun i => ps.map (E.C.low7 · (point i)))
    _ _ _ _ (by simp) (by simp [tab, hv]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 7 := hi
    have lr : r.val.length = i.val := by simpa [tab] using congrArg List.length hr
    simp only [quicksilver.coefficients_loop1.body, e, bind_tc_ok, gf128.Gf128.new, Std.lift]
    step with h as ⟨W, hW⟩
    step with hW as ⟨c, hc⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, List.map_append, hr, Enc.tab_succ, List.map_singleton, hc, point, ← show U128.bv (UScalar.cast .U128 i) = .ofNat 128 i.val from (BitVec.ofNat_toNat ..).symm]
  · intro it it' r e hr
    simpa [quicksilver.coefficients_loop1.body, e] using hr

theorem append_spec (ev : alloc.vec.Vec (alloc.vec.Vec K)) (ps : List (List K)) (hp : ps.length ≤ 161)
    (h : ev.val.map (·.val) = tab 7 fun i => ps.map (E.C.low7 · (point i))) (n : Usize) (hn : n.val = ps.length)
    (out : alloc.vec.Vec (Std.Array K 7#usize)) (ho : out.val.length ≤ 960) :
    quicksilver.coefficients_loop2 ⟨0#usize, n⟩ out ev ⦃ r =>
      r.val.map (·.val) = out.val.map (·.val) ++ ps.map fun p => tab 7 (p.getD · 0) ⦄ := by
  obtain ⟨h1, h2⟩ := Wires.map_eq_tab h
  refine index_loop _ (fun k (r : alloc.vec.Vec (Std.Array K 7#usize)) =>
    r.val.map (·.val) = out.val.map (·.val) ++ (ps.take k).map fun p => tab 7 (p.getD · 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have : r.val.length ≤ out.val.length + i.val := by have := congrArg List.length hr; simp at this; omega
    simp only [quicksilver.coefficients_loop2.body, e, bind_tc_ok]
    step with interpolate_spec E _ i (ps[i.val]'(by omega)) as ⟨a, ha⟩
    · simpa [deref_val] using h1
    · intro j hj
      rw [deref_val, h2 j hj]
      simp [show i.val < ps.length by omega]
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, List.map_append, hr, List.take_succ_eq_append_getElem (by omega), List.map_append,
      List.append_assoc, List.map_singleton, List.map_singleton, ha]⟩
  · intro it it' r e hr
    simpa [quicksilver.coefficients_loop2.body, e, hn] using hr

theorem proof_masks_spec (c : vole.Correlation) : c.proof_masks ⦃ r => ∀ j < 7,
    r.val[j]! = (if j = 0 then (0 : K) else c.u_bar.val[j - 1]!) + if j = 6 then 0 else c.v_bar.val[j]! ⦄ := by
  unfold vole.Correlation.proof_masks vole.Correlation.proof_masks_loop params.DEGREE
  step; step as ⟨n, hn⟩
  refine index_loop _ (fun k (r : Std.Array K 7#usize) => ∀ j < 7,
    r.val[j]! = (if j = 0 ∨ k < j then (0 : K) else c.u_bar.val[j - 1]!) + if k ≤ j then 0 else c.v_bar.val[j]!) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro j hj
    rw [repeat_bang _ _ hj, g_post, if_pos (by simp; omega), if_pos (by simp), GF.add_zero]
  · intro i it it' r hi e hr
    have h1 := hr i.val (by scalar_tac); have h2 := hr (i.val + 1) (by scalar_tac)
    simp only [vole.Correlation.proof_masks_loop.body, e, bind_tc_ok]
    open Wires in step*
    refine ⟨_, rfl, fun j hj => ?_⟩
    have h3 := hr j hj
    rw [index_mut_back1_post, g5_post, g3_post, index_mut_back_post, g2_post, g_post, g1_post, g4_post]
    simp (disch := scalar_tac) only [Wires.get_set, i_post]
    grind
  · intro it it' r e hr
    simp only [vole.Correlation.proof_masks_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hr j hj]; congr 1 <;> split <;> split <;> first | rfl | scalar_tac

/-- The polynomials of the constraints of AES. -/
def owfPolys (pk : PK E.P) (V w : Vector K E.ell) : List (List K) :=
  let z := mkZK (signerAlg 128)
  z.owfConstraints E.owf (z.groupBytes (Vector.ofFn fun i : Fin E.ell => [V[i], w[i]])) (bytesOf pk.x) (bytesOf pk.y)

theorem polys_eq (pk : PK E.P) (V w : Vector K E.ell) : (E.C.polys pk V w).map (fun p => tab 7 (p.getD · 0)) =
    V.toList.map (fun v => [0, 0, 0, 0, 0, v * v, v]) ++ (owfPolys E pk V w).map fun p => tab 7 (p.getD · 0) := by
  simp only [polys, ZK.allConstraints, List.map_append, List.map_map]
  refine congrArg (· ++ _) (List.ext_getElem (by simp) fun i _ _ => ?_)
  simp [mkZK, signerAlg, ZK.cbit, mulCoeffs, addCoeffs, tab, List.range_succ, GF.ofBool]
  grind

theorem values_eq {top} (hcs : E.C.CSComplete top) (pk : PK E.P) (V w : Vector K E.ell) (hz : ∀ t ∈ top pk V w, t = 0) (x : K) :
    let z := mkZK (verifierAlg x)
    (z.owfConstraints E.owf (z.groupBytes ((Vector.ofFn fun i : Fin E.ell => V[i] + w[i] * x).map (·, 1))) (bytesOf pk.x)
      (bytesOf pk.y)).map (·.1) = (owfPolys E pk V w).map (E.C.low7 · x) := by
  have ev := hcs.eval pk V w x
  have : List.zipWith (fun p t => E.C.low7 p x + t * x ^ 7) (E.C.polys pk V w) (top pk V w) = (E.C.polys pk V w).map (E.C.low7 · x) :=
    List.ext_getElem (by rw [List.length_zipWith, hcs.len, Nat.min_self, List.length_map]) fun i _ _ => by
      rw [List.getElem_zipWith, List.getElem_map, hz _ (List.getElem_mem _), GF.zero_mul, GF.add_zero]
  rw [this] at ev
  simp only [polys, ZK.allConstraints, List.map_append] at ev
  rw [Vector.map_ofFn]
  exact List.append_inj_right ev (by simp only [List.length_map, Vector.length_toList])
end Prove
open Prove

/-- `hcs` holds for the four sets; the coefficients of `X⁷` vanish for a valid key. -/
theorem coefficients_spec {top} (hcs : E.C.CSComplete top) {key : keys.PublicKey} {pk : PK E.P} (h : KeyOf E key pk) {k : E.C.Key}
    (hk : E.C.validKey pk k = true) {M : BitMatrix} (hM : Rows M #v[E.C.ext pk.x k]) (s : Slice K) (V : Vector K E.ell)
    (hs : s.val = V.toList) : quicksilver.coefficients key M s ⦃ r =>
      r.val.map (·.val) = (E.C.polys pk V (E.C.bitsToField (E.C.ext pk.x k))).map fun p => tab 7 (p.getD · 0) ⦄ := by
  have := E.sizes
  have hz := hcs.complete pk V k hk
  generalize E.C.ext pk.x k = b at hM hz ⊢
  have ls : s.val.length = E.ell := by simp [hs]
  obtain ⟨n, he⟩ : ∃ n, E.ell = 8 * (n + 64) := ⟨E.ell / 8 - 64, by omega⟩
  generalize hw : E.C.bitsToField b = w at hz
  have lp : (owfPolys E pk V w).length ≤ 161 := Quicksilver.length_constraints ..
  have hv := values_eq E hcs pk V w hz
  rw [polys_eq]
  generalize owfPolys .. = ps at lp hv ⊢
  unfold quicksilver.coefficients
  rw [h.params]
  step with constraints_spec
  step with bits_spec s b.getLsbD (by omega) (by rw [ls]; exact hM.congr fun r hr l _ => by rw [show r = 0 by omega]; rfl) as ⟨bits, out, h1, h2⟩
  iterate 2 simp [alloc.vec.Vec.with_capacity]
  have hb : bits.deref.val = w.toList := list_ext (by simp [deref_val, h1, tab, ls]) fun j hj => by
    rw [deref_val, h1, tab_bang _ (ls ▸ hj), ← hw, bitsToField_getElem]
  obtain ⟨W₀, e₀, -⟩ := spec_imp_exists (wires_spec E h s V hs 0)
  obtain ⟨W₁, e₁, -⟩ := spec_imp_exists (wires_spec E h _ w hb 1)
  simp only [gf128.Gf128.ZERO, gf128.Gf128.ONE, e₀, e₁, bind_tc_ok]
  have lin (x : K) : W₀.plus_multiple W₁ x ⦃ W => W.constraints x ⦃ r => r.val = ps.map (E.C.low7 · x) ⦄ ⦄ := by
    let u : Vector K E.ell := .ofFn fun i => V[i] + w[i] * x
    obtain ⟨W₂, e₂, h₂⟩ := spec_imp_exists (wires_spec E h (.from u.toList (by simp; scalar_tac)) u (by simp) x)
    refine spec_mono (Wires.new_linear h.x h.y (n := n) (ls.trans he) (by simp [hb, he]) (by simp [he]) (fun i => ?_) e₀ e₁ e₂) ?_
    · rw [hs, hb, Slice.from_val, vec_bang, vec_bang, vec_bang]
      by_cases c : i < E.ell
      · rw [vec_getD_eq _ _ c, vec_getD_eq _ _ c, vec_getD_eq _ _ c, Vector.getElem_ofFn, GF.mul_comm]; rfl
      · simp only [Vector.getD, Array.getD, Vector.size_toArray, c, _root_.dite_false, GF.mul_zero, GF.add_zero]
    rintro _ rfl
    exact spec_mono h₂ fun r hr => hr.trans (hv x)
  step with evaluations_spec E ps lin as ⟨ev, hev⟩
  · simp [alloc.vec.Vec.with_capacity]
  · obtain ⟨l1, l2⟩ := Wires.map_eq_tab hev
    step as ⟨v, hv⟩
    have lo : out.val.length = E.ell := by simpa [ls] using congrArg List.length h2
    refine spec_mono (append_spec E ev ps lp hev _ (by rw [alloc.vec.Vec.len_val, alloc.vec.Vec.length, hv, bang, l2 0 (by omega), List.length_map]) out (by omega)) fun r hr => ?_
    rw [hr, h2, hs]

theorem respond_spec (b : Bytes 56#usize) (ch2 : E.C.Ch2) (hb : Enc b.val ch2) (s : Slice (Std.Array K 7#usize)) (pk : PK E.P) (w)
    {c u V ubar vbar} (hc : CorrelationOf E c u V ubar vbar)
    (hs : s.val.map (·.val) = (E.C.polys pk V (E.C.bitsToField w)).map fun p => tab 7 (p.getD · 0)) :
    quicksilver.respond b s c ⦃ r => r.val = (E.C.owfProve pk w V ubar vbar ch2).toList ⦄ := by
  unfold quicksilver.respond quicksilver.add quicksilver.add_loop
  step with Quicksilver.zk_hash_spec E b ch2 hb as ⟨a, ha⟩
  step with proof_masks_spec as ⟨m, hm⟩
  refine spec_mono (Wires.fill_all _ (fun i y => y = a.val[i]! + m.val[i]!) _ ?_ ?_) fun r hr => list_ext (by simp) fun j hj => ?_
  · intro i it it' y hi e _ h
    simp only [quicksilver.add_loop.body, e]
    open Wires in step*
    simp only [*]
  · intro it it' a e; simp [quicksilver.add_loop.body, e]
  have : s.val.map (·.val[j]!) = (E.C.polys pk V (E.C.bitsToField w)).map (·.getD j 0) := by
    simpa only [List.map_map, Function.comp_def, tab_bang _ hj] using congrArg (List.map (·[j]!)) hs
  rw [hr j hj, ha j hj, hm j hj, owfProve_getElem, this, hc.u_bar, hc.v_bar, vec_bang, vec_bang, coefHash]

end FaestRefine
