import Refine.GraupelKeygen.Proof.Program.GadgetsJoin
/-! # One round of comparisons -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' p'' : program.Program} {ls ms ms' : List Line} {l : Line} {h c d d' n : ℕ}
  {u v r r' : program.Wires} {X Y : ℕ → Val} {a b : ℕ → ℕ}
variable {m : gadgets.Masks} {used : ℕ} {C : gadgets.Comparisons} {xs : List (List (Val × Val))} {rdy : Prop} {t : gadgets.Trits}
open Gad
variable [graupel_keygen.Ext] (s : St R p ls h c)
include s
/-- One round of comparisons of J + 1 segments each. -/
theorem round_spec (hp : ls ++ [l] <+: order) (sq : l.Squares) (a : CmpsAre R p C xs True) {J : ℕ} (hJ : 0 < J ∧ J ≤ 21)
    (lens : ∀ x ∈ xs, x.length = J + 1) (few : xs.length ≤ 6) (hl : l.len = xs.length * J)
    (hX : ∀ i < l.len, value R.vals l i = factors (xs.getD (i / J) []) (i % J)) (hm : MasksAt p m used)
    (hb : l.blind = 163464 + used) (hn : used + l.len ≤ 183945) (hc : c + 2 ^ 12 < 2 ^ 31) :
    C.round p m ⦃ z => Go R p z.2.1 ls [l] h c (2 ^ 12) ∧
      CmpsAre R z.2.1 z.1 (xs.mapIdx fun e x => join R.vals l (J * e) x) False ∧ MasksAt z.2.1 z.2.2 (used + l.len) ⦄ := by
  let L (i : ℕ) : Val := lf (xs.getD (i / J) []) (i % J)
  let Q (i : ℕ) : Val := rt (xs.getD (i / J) []) (i % J)
  have cl := a.len
  have small : l.len ≤ 126 := hl ▸ (Nat.mul_le_mul few hJ.2 : xs.length * J ≤ 6 * 21)
  have nJ : l.len = J * xs.length := hl.trans (Nat.mul_comm _ _)
  have step {i : ℕ} (hi : i < xs.length) : J * i + J ≤ l.len := by rw [nJ]; exact Nat.mul_le_mul_left J (Nat.succ_le_of_lt hi)
  have sides {i t : ℕ} (hi : i < xs.length) (ht : t < J) : L (J * i + t) = lf xs[i] t ∧ Q (J * i + t) = rt xs[i] t := by
    simp only [L, Q, Nat.mul_add_div hJ.1, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht,
      List.getD_eq_getElem _ _ hi, and_self]
  unfold gadgets.Comparisons.round gadgets.Comparisons.round_loop0 gadgets.Comparisons.round_loop1
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
      Denote R p z.1.val (J * k) L True ∧ Denote R p z.2.val (J * k) Q True)
    (fun z => Denote R p z.1.val l.len L True ∧ Denote R p z.2.val l.len Q True) _ _ _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨hx, hy⟩
    have lt : i.val < xs.length := cl ▸ hi
    have := step lt
    simp only [gadgets.Comparisons.round_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_read _ hi) fun g el => ?_
    refine spec_bind (Gad.factors_spec (l := g.deref) (lens _ (List.getElem_mem lt))
      (deref_val g ▸ el ▸ (a.get (List.getElem?_eq_getElem lt)).2) hx hy (fun t ht => sides lt ht) (by omega))
      fun ⟨x', y'⟩ h' => spec.ret ⟨_, rfl, h'⟩
  · rintro it it' ⟨x, y⟩ e h'
    simp only [gadgets.Comparisons.round_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show (alloc.vec.Vec.len C.lists).val = xs.length from cl, ← nJ] at h'
    exact spec.ret ⟨_, rfl, h'⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have xl : (alloc.vec.Vec.len x).val = l.len := hx.1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (take_spec s.good.toFormed hm (xl ▸ hn)) fun ⟨tk, m'⟩ ⟨ht, hm'⟩ => ?_
  rw [xl] at ht hm'
  rw [← hb] at ht
  refine spec_bind (h_list s.good (l := x.deref) (deref_val x ▸ hx) (s.room (by omega))) fun ⟨x1, p1⟩ ⟨q1, m1, r1⟩ => ?_
  have g1 := s.quiet q1
  refine spec_bind (h_list q1.good (l := y.deref) (deref_val y ▸ hy.mono g1.later) (g1.st0.room (by omega)))
    fun ⟨y1, p2⟩ ⟨q2, m2, r2⟩ => ?_
  have g2 := g1.st0.quiet q2
  have l2 := g1.later.trans g2.later
  refine spec_bind (and_line g2.st0 hp sq (m1.mono g2.later) m2 ((r1 trivial).mono m1.valid g2.later) (r2 trivial) hX (ht.mono l2)
    (by omega)) fun ⟨pr, p3⟩ ⟨g3, m3⟩ => ?_
  dsimp only at g1 g2 g3 m3 hm'
  have l3 := l2.trans g3.later
  have room : Room p3 (4 * l.len) := g3.st.room (by omega)
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec gadgets.Segment) × program.Program × Usize) =>
      z.2.2.val = J * k ∧ Quiet R p3 z.2.1 (4 * z.2.2.val) ∧ z.1.val.length = xs.length ∧ ∀ i x, xs[i]? = some x →
        SegsAre R z.2.1 z.1.val[i]!.val (if i < k then join R.vals l (J * i) x else x) False)
    (fun z => Quiet R p3 z.2 (4 * l.len) ∧ CmpsAre R z.2 ⟨z.1⟩ (xs.mapIdx fun e x => join R.vals l (J * e) x) False) _ _ _ (by simp)
    ⟨rfl, Prog.Step.refl g3.st.good, cl, fun i x e => ((a.get e).2.mono l3).weaken⟩ ?_ ?_) ?_
  · rintro i it it' ⟨v, q, nx⟩ hi e ⟨hn', go, lv, hv⟩
    dsimp only at hn' go lv hv
    have lt : i.val < xs.length := cl ▸ hi
    have le := step lt
    have sg := hv i _ (List.getElem?_eq_getElem lt)
    rw [if_neg (lt_irrefl _)] at sg
    have sl := lens _ (List.getElem_mem lt)
    have ll := sg.1.trans sl
    simp only [gadgets.Comparisons.round_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_read _ (lv ▸ lt)) fun g el => ?_
    refine spec_bind (round_products_spec (k := alloc.vec.Vec.len g) (el ▸ (Nat.succ_pos J).trans_eq ll.symm)) fun k hk => ?_
    have hk : k.val = J := by rw [hk, el]; exact congrArg (· - 1) ll
    refine spec_bind (vec_read _ (lv ▸ lt)) fun g' el' => ?_
    have fit : nx.val + k.val ≤ Usize.max := (below_max (by omega)).le
    step as ⟨j, hj⟩
    refine spec_bind (h_slice go.good.toFormed (m3.mono go.toLater) (by omega) (by omega)) fun w ⟨hw, _⟩ => ?_
    rw [show j.val - nx.val = J by omega, hn'] at hw
    refine spec_bind (Gad.joined_spec go.good (l := l) (s := g'.deref) (B := J * i.val) sl hJ.2 (deref_val g' ▸ el' ▸ sg)
      (hw.congr fun t ht => by rw [(sides lt ht).1, (sides lt ht).2]) (quiet_room go room (by omega))) fun ⟨l2, q'⟩ ⟨g', hs'⟩ => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_slice_index v i ▸ vec_cell v (lv ▸ lt)) fun ⟨_, back⟩ ⟨_, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨j', hj'⟩
    refine ⟨_, rfl, ?_, ?_, ?_, fun t x ht => ?_⟩ <;> dsimp only at hb g' hs' ⊢
    · rw [Nat.mul_succ]; omega
    · exact quiet_then go g' (by omega)
    · rw [hb, List.length_set, lv]
    rw [hb, get_set]
    by_cases et : i.val = t
    · subst et
      rw [List.getElem?_eq_getElem lt] at ht; cases ht
      rwa [if_pos ⟨rfl, lv ▸ lt⟩, if_pos (Nat.lt_succ_self _)]
    · rw [if_neg fun h => et h.1, if_congr (show t < i.val + 1 ↔ t < i.val by omega) rfl rfl]
      exact (hv t x ht).mono g'.toLater
  · rintro it it' ⟨v, q, nx⟩ e ⟨hn', go, lv, hv⟩
    simp only [gadgets.Comparisons.round_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show (alloc.vec.Vec.len C.lists).val = xs.length from cl] at hn' hv
    rw [← nJ] at hn'
    refine spec.ret ⟨_, rfl, hn' ▸ go, List.forall₂_of_length_eq_of_get (lv.trans List.length_mapIdx.symm) fun i h1 h2 => ?_⟩
    have h3 : i < xs.length := by simpa using h2
    have := hv i _ (List.getElem?_eq_getElem h3)
    rw [if_pos h3, getElem!_pos v.val i h1] at this
    simpa only [List.get_eq_getElem, List.getElem_mapIdx] using this
  rintro ⟨v, q⟩ ⟨go, hv⟩
  have g4 := g3.st.quiet go
  exact spec.ret ⟨goOf (l3.trans g4.later) g4.st0 (by omega), hv, hm'.mono (l3.trans g4.later)⟩
end Refine.GraupelKeygen.Program
