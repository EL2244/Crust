import Sylvanite.Proof.Impl.NizkKAcc
import Sylvanite.Proof.Impl.NizkWf
import Sylvanite.Proof.Math.Nizk.Cube
import Sylvanite.Proof.Impl.Merkle
import Sylvanite.Gen.NizkA
/-! The table of `eq(r, ·)` and the combination `V`. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

namespace EqAux

/-- A loop that pushes one entry per step. -/
theorem push_loop {α : Type} [Inhabited α] (n : ℕ) (Q : ℕ → α → Prop)
    (body : alloc.vec.Vec α × Usize → Result (ControlFlow (alloc.vec.Vec α × Usize) (alloc.vec.Vec α)))
    (o : alloc.vec.Vec α) (ho : o.val = [])
    (hb : ∀ out (c : Usize), out.val.length = c.val → c.val ≤ n → body (out, c) ⦃ r => match r with
      | .done y => c.val = n ∧ y = out
      | .cont x => c.val < n ∧ x.2.val = c.val + 1 ∧ ∃ a, x.1.val = out.val ++ [a] ∧ Q c.val a ⦄) :
    loop body (o, 0#usize) ⦃ r => r.val.length = n ∧ ∀ i < n, Q i r.val[i]! ⦄ := by
  apply loop.spec_decr_nat (fun p => n - p.2.val)
    (fun p => p.1.val.length = p.2.val ∧ p.2.val ≤ n ∧ ∀ i < p.2.val, Q i p.1.val[i]!)
  · rintro ⟨out, c⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    refine WP.spec_mono (hb out c h1 h2) ?_
    rintro (x | y)
    · rintro ⟨a, b, w, e, hw⟩
      refine ⟨⟨by rw [e, b]; simp [h1], by omega, fun i hi => ?_⟩, by dsimp only; omega⟩
      rw [e]
      by_cases hc : i < c.val
      · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]
        exact h3 i hc
      · obtain rfl : i = c.val := by omega
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
        simpa [h1] using hw
    · rintro ⟨a, rfl⟩
      exact ⟨by omega, fun i hi => h3 i (by omega)⟩
  · simp [ho]

theorem extend (v y : VecU) (h : v.val.length + y.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v y.deref ⦃ r => r.val = v.val ++ y.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := y.deref) (fun _ _ => rfl))
  rw [dif_pos (by simpa [deref_val] using h)]
  split <;> rename_i hm <;> rw [e] at hm <;> simp at hm
  subst hm; simp [deref_val]

theorem append {a b : List U64} {n m f g} (ha : IsVec q n a f) (hb : IsVec q m b g) :
    IsVec q (n + m) (a ++ b) fun i => if i < n then f i else g (i - n) := by
  have key : ∀ i, (a ++ b)[i]! = if i < n then a[i]! else b[i - n]! := fun i => by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, ha.len]; split_ifs <;> rfl
  refine ⟨by simp [ha.len, hb.len], fun i hi => ?_, fun i hi => ?_⟩
  · rw [key]; simp only [List.length_append, ha.len, hb.len] at hi
    split_ifs with h
    exacts [ha.bd i (ha.len ▸ h), hb.bd _ (by rw [hb.len]; omega)]
  · unfold vw; rw [key]
    split_ifs with h
    exacts [ha.val i h, hb.val _ (by omega)]

theorem dv {n f} {v : VecU} (h : IsVec q n v.val f) : IsVec q n v.deref.val f := by rwa [deref_val]
theorem dm {r c f} {v : alloc.vec.Vec VecU} (h : IsMat q r c v.val f) : IsMat q r c v.deref.val f := by
  rwa [deref_val]

end EqAux
open EqAux

@[step] theorem npick_spec (v : Slice U64) (sl : Slice Usize) {n f} (hv : IsVec q n v.val f)
    (hs : ∀ i < sl.val.length, sl.val[i]!.val < n) :
    nizk_a.pick v sl ⦃ o => IsVec q sl.val.length o.val fun i => f sl.val[i]!.val ⦄ := by
  unfold nizk_a.pick nizk_a.pick_loop
  refine WP.spec_mono (push_loop sl.val.length (fun i x => x.val < q ∧ (x.val : ZMod q) = f sl.val[i]!.val)
    _ _ rfl fun out c h1 h2 => ?_) fun r ⟨h1, h2⟩ => ⟨h1, fun i hi => (h2 i (h1 ▸ hi)).1, fun i hi => (h2 i hi).2⟩
  unfold nizk_a.pick_loop.body
  dsimp only
  split
  · have hc : c.val < sl.val.length := by scalar_tac
    have hj := hs _ hc
    step with idx_spec as ⟨j, e_j⟩
    subst e_j
    have := hv.len
    step with idx_spec as ⟨x, e_x⟩
    subst e_x
    have := sl.property
    step as ⟨o, ho⟩
    step as ⟨c1, hc1⟩
    exact ⟨hc, hc1, _, ho, hv.bd _ (by omega), hv.val _ hj⟩
  · simp only [WP.spec_ok]; exact ⟨by scalar_tac, trivial⟩

@[step] theorem picks_spec (v : Slice VecU) (sl : Slice Usize) {r n M} (hv : IsMat q r n v.val M)
    (hs : ∀ i < sl.val.length, sl.val[i]!.val < n) :
    nizk_a.picks v sl ⦃ o => IsMat q r sl.val.length o.val fun c i => M c sl.val[i]!.val ⦄ := by
  unfold nizk_a.picks nizk_a.picks_loop
  refine WP.spec_mono (push_loop r (fun c x => IsVec q sl.val.length x.val fun i => M c sl.val[i]!.val)
    _ _ rfl fun out c h1 h2 => ?_) fun r ⟨h1, h2⟩ => ⟨h1, h2⟩
  unfold nizk_a.picks_loop.body
  have := hv.len
  dsimp only
  split
  · have hc : c.val < r := by scalar_tac
    step with idx_spec as ⟨v1, e_v1⟩
    subst e_v1
    step with npick_spec _ sl (dv (hv.row _ hc)) hs as ⟨x, hx⟩
    have := v.property
    step as ⟨o, ho⟩
    step as ⟨c1, hc1⟩
    exact ⟨hc, hc1, _, ho, hx⟩
  · simp only [WP.spec_ok]; exact ⟨by scalar_tac, trivial⟩

@[step] theorem combine_spec (h : Zq.WF z q) (vm rows : Slice VecU) (d1 : Usize) {a n r c V M}
    (hv : IsMat q a n vm.val V) (hM : IsMat q r c rows.val M) (hn : n ≤ r) (hc : d1.val ≤ c)
    (hb : n ≤ 2 ^ 15) (hl : a * d1.val ≤ Usize.max) :
    nizk_a.combine z vm rows d1 ⦃ o => IsVec q (a * d1.val) o.val
      fun i => ∑ j ∈ range n, V (i / d1.val) j * M j (i % d1.val) ⦄ := by
  unfold nizk_a.combine nizk_a.combine_loop
  have := hv.len
  apply loop.spec_decr_nat (fun p => a - p.2.val) (fun p => p.2.val ≤ a ∧ IsVec q (p.2.val * d1.val) p.1.val
    fun i => ∑ j ∈ range n, V (i / d1.val) j * M j (i % d1.val))
  · rintro ⟨out, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_a.combine_loop.body
    dsimp only
    split
    · have hc' : c.val < a := by scalar_tac
      step with idx_spec as ⟨v1, e_v1⟩
      subst e_v1
      step with lincomb_spec h _ rows d1 (dv (hv.row _ hc')) hM hn hc hb as ⟨x, hx⟩
      have hm : (c.val + 1) * d1.val ≤ a * d1.val := Nat.mul_le_mul_right _ hc'
      step with extend out x (by rw [h2.len, hx.len]; rw [add_mul] at hm; omega) as ⟨o, ho⟩
      have := vm.property
      step as ⟨c1, hc1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, hc1, add_mul, one_mul]
      refine (append h2 hx).congr fun i hi => ?_
      split_ifs with hi'; · rfl
      have hd : 0 < d1.val := by omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi')
      have ht : t < d1.val := by omega
      rw [Nat.add_sub_cancel_left, mul_comm c.val, Nat.mul_add_div hd, Nat.mul_add_mod, Nat.div_eq_of_lt ht,
        Nat.mod_eq_of_lt ht, add_zero]
    · simp only [WP.spec_ok]
      obtain rfl : a = c.val := by scalar_tac
      exact h2
  · exact ⟨by simp, by simp, fun i hi => by simp at hi, fun i hi => by simp at hi⟩

variable [Fact q.Prime]

/-- `rs` holds the elements of `r`. -/
def IsKList {e : ℕ} [NeZero e] {β : ZMod q} (rs : List VecU) (r : List (Kx e β)) : Prop :=
  rs.length = r.length ∧ ∀ i < r.length, IsK rs[i]!.val (r.getD i 0)

variable {p : nizk_a.ParamsA} {B : ℕ} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]

omit [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] [NeZero p.e.val] in
theorem eq_step_spec {e : ℕ} [NeZero e] {β : ZMod q} (h : Zq.WF z q) (he : e ≤ 8) (mr t : Slice VecU) (n : Usize)
    {r : Kx e β} {g : ℕ → Kx e β} (hr : IsKMul mr.val r) (ht : IsMat q e n.val t.val fun c i => kco (g i) c)
    (hn : n.val ≤ 2 ^ 20) :
    nizk_a.eq_step z mr t n ⦃ o => IsMat q e (n.val + n.val) o.val
      fun c i => kco (if i < n.val then (1 - r) * g i else r * g (i - n.val)) c ⦄ := by
  unfold nizk_a.eq_step nizk_a.eq_step_loop
  refine WP.spec_mono (push_loop e (fun c x => IsVec q (n.val + n.val) x.val
      fun i => kco (if i < n.val then (1 - r) * g i else r * g (i - n.val)) c)
    _ _ rfl fun out c h1 h2 => ?_) fun r ⟨h1, h2⟩ => ⟨h1, h2⟩
  unfold nizk_a.eq_step_loop.body
  have := hr.len
  have := ht.len
  have := usize_max_ge
  dsimp only
  split
  · have hc : c.val < e := by scalar_tac
    step with idx_spec as ⟨v, e_v⟩
    subst e_v
    step with lincomb_spec h _ t n (dv (hr.row _ hc)) ht le_rfl le_rfl (by omega) as ⟨hi, hhi⟩
    step with idx_spec as ⟨v1, e_v1⟩
    subst e_v1
    step with nvsub_spec h _ _ (dv (ht.row _ hc)) (dv hhi) as ⟨lo, hlo⟩
    step with extend lo hi (by rw [hlo.len, hhi.len]; omega) as ⟨x, hx⟩
    step as ⟨o, ho⟩
    step as ⟨c1, hc1⟩
    refine ⟨hc, hc1, _, ho, ?_⟩
    rw [hx]
    refine (append hlo hhi).congr fun i _ => ?_
    split_ifs
    · rw [sub_mul, one_mul, kco_sub, kco_mul r]
    · rw [kco_mul r]
  · simp only [WP.spec_ok]; exact ⟨by scalar_tac, trivial⟩

@[step] theorem eq_table_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (rs : Slice VecU)
    {r : List (Kx p.e.val (p.beta.val : ZMod q))} (hr : IsKList rs.val r) (hl : r.length = p.mu.val) :
    nizk_a.eq_table z p rs ⦃ o => IsMat q p.e.val (2 ^ p.mu.val) o.val
      fun c i => kco (eqv p.mu.val r i) c ⦄ := by
  have he := hp.ext.pos
  have hmu := hp.mu
  have hq := h.gt
  have hrl := hr.1
  unfold nizk_a.eq_table
  step as ⟨v, hv, _⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU64) v p.e (by
    obtain ⟨s', e, e'⟩ := WP.spec_imp_exists
      (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) (fun _ _ => rfl))
    show alloc.vec.CloneVec.clone core.clone.CloneU64 v = _
    unfold alloc.vec.CloneVec.clone; rw [e, ← e']; simp) as ⟨t, ht, hl'⟩
  step as ⟨v1, back, hv1, hback⟩
  have e1 : v1 = v := by rw [hv1]; simp [ht]
  have lv : v.val.length = 1 := by simp [hv]
  step as ⟨_, back1, _, hback1⟩
  unfold nizk_a.eq_table_loop
  apply loop.spec_decr_nat (fun x => x.2.2.val) (fun x => x.2.2.val ≤ p.mu.val ∧
    x.2.1.val = 2 ^ (p.mu.val - x.2.2.val) ∧ IsMat q p.e.val x.2.1.val x.1.val
      fun c i => kco (eqv (p.mu.val - x.2.2.val) (r.drop x.2.2.val) i) c)
  · rintro ⟨t, n, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_a.eq_table_loop.body
    split
    · have hj : 0 < j.val := by rename_i a; exact a
      step as ⟨j1, hj1⟩
      have hlt : j1.val < rs.length := by show _ < rs.val.length; omega
      step with idx_spec _ _ hlt as ⟨w, e_w⟩
      subst e_w
      have hk : IsK rs.val[j1.val]!.deref.val (r.getD j1.val 0) := by
        rw [deref_val]; exact hr.2 _ (by omega)
      step with kmat_spec h hp.ext _ hk as ⟨mr, hmr⟩
      have hn : n.val ≤ 2 ^ 11 := h2 ▸ Nat.pow_le_pow_right (by omega) (by omega)
      step with eq_step_spec h hp.ext.le mr.deref t.deref n (by rw [deref_val]; exact hmr) (dm h3) (by omega)
        as ⟨t1, ht1⟩
      have := usize_max_ge
      step as ⟨n1, hn1⟩
      have e2 : p.mu.val - j1.val = (p.mu.val - j.val) + 1 := by omega
      refine ⟨by omega, by rw [e2, pow_succ, hn1, h2], ?_, by omega⟩
      rw [hn1, mul_two, e2, List.drop_eq_getElem_cons (by omega : j1.val < r.length),
        show j1.val + 1 = j.val by omega, ← List.getD_eq_getElem _ 0]
      refine ht1.congr fun c _ i hi => ?_
      split_ifs with hi'
      · rw [eqv_cons_low (h2 ▸ hi')]
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi')
        rw [Nat.add_sub_cancel_left, h2, eqv_cons_high (by omega)]
    · simp only [WP.spec_ok]
      have : j.val = 0 := by rename_i a; exact Nat.eq_zero_of_not_pos a
      simp only [this, Nat.sub_zero, List.drop_zero] at h2 h3
      exact h2 ▸ h3
  · have ej : (Slice.len rs).val = p.mu.val := by simp [hrl, hl]
    refine ⟨ej.le, by simp only [ej, Nat.sub_self]; rfl, ?_⟩
    simp only [ej, Nat.sub_self, hback, hback1, e1]
    have h1 : ∀ c, kco (eqv 0 (r.drop p.mu.val) 0) c = if c = 0 then 1 else 0 := fun c => by
      rw [← kco_algebraMap (e := p.e.val) (β := (p.beta.val : ZMod q))]; simp [eqv]
    refine ⟨by simp [ht], fun c hc => ?_⟩
    have e3 : ((t.set 0#usize (v.set 0#usize 1#u64)).val[c]!).val = [if c = 0 then 1#u64 else 0#u64] := by
      rcases c with _ | c
      · rw [getElem!_pos _ _ (by simpa [ht] using hc)]; simp [hv]
      · rw [getElem!_pos _ _ (by simpa [ht] using hc)]; simp [hv, ht]
    rw [e3]
    refine ⟨rfl, fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by simpa using hi
      split_ifs <;> simp <;> omega
    · obtain rfl : i = 0 := by simpa using hi
      rw [h1]; unfold vw; split_ifs <;> simp

/-- Row `c` takes a column `W | U₁ | U₀` to plane `c` of `∑ g(slot i) W_i + g(top) U₁ + g(0) U₀`. -/
noncomputable def vMat (m μ : ℕ) {e : ℕ} [NeZero e] {β : ZMod q} (g : ℕ → Kx e β) (c i : ℕ) : ZMod q :=
  if i < m then kco (g (slot μ i)) c
  else if i < m + e then kco (g (2 ^ μ - 1) * Kx.y e β ^ (i - m)) c
  else kco (g 0 * Kx.y e β ^ (i - (m + e))) c

omit [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] in
@[step] theorem v_matrix_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (eq : Slice VecU) (sl : Slice Usize)
    {g : ℕ → Kx p.e.val (p.beta.val : ZMod q)}
    (hg : IsMat q p.e.val (2 ^ p.mu.val) eq.val fun c i => kco (g i) c)
    (hl : sl.val.length = p.m.val) (hs : ∀ i < p.m.val, sl.val[i]!.val = slot p.mu.val i) :
    nizk_a.v_matrix z p eq sl ⦃ o => IsMat q p.e.val (p.m.val + p.e.val + p.e.val) o.val
      (vMat p.m.val p.mu.val g) ⦄ := by
  have hmu := hp.mu
  have he := hp.ext.le
  have hm : p.m.val ≤ 2 ^ 12 := by have := hp.nr; have := hp.decs.rows; omega
  have hpow : 0 < 2 ^ p.mu.val := by positivity
  have := usize_max_ge
  unfold nizk_a.v_matrix
  step with Merkle.shl_spec p.mu (by omega) as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with column_spec' eq i1 hg (by omega) as ⟨v, hv⟩
  step with kmat_spec h hp.ext _ (a := g i1.val) (dv hv) as ⟨m1, hm1⟩
  step with column_spec' eq 0#usize hg hpow as ⟨v0, hv0⟩
  step with kmat_spec h hp.ext _ (a := g 0) (dv hv0) as ⟨m0, hm0⟩
  unfold nizk_a.v_matrix_loop
  refine WP.spec_mono (push_loop p.e.val (fun c x => IsVec q _ x.val (vMat p.m.val p.mu.val g c))
    _ _ rfl fun out c h1 h2 => ?_) fun r ⟨h1, h2⟩ => ⟨h1, h2⟩
  unfold nizk_a.v_matrix_loop.body
  have := hg.len
  have := hm1.len
  have := hm0.len
  dsimp only
  split
  · have hc : c.val < p.e.val := by scalar_tac
    step with idx_spec as ⟨w, e_w⟩
    subst e_w
    step with npick_spec _ sl (dv (hg.row _ hc)) (fun i hi => by
      rw [hs i (hl ▸ hi)]; exact slot_lt hmu.1 hp.cube.1 ⟨i, hl ▸ hi⟩) as ⟨x, hx⟩
    rw [hl] at hx
    have r1 := hm1.row _ hc
    have r0 := hm0.row _ hc
    step with vidx_spec as ⟨u1, e_u1⟩
    subst e_u1
    step with extend x m1.val[c.val]! (by rw [hx.len, r1.len]; omega) as ⟨x1, hx1⟩
    have a1 := hx1 ▸ append hx r1
    step with vidx_spec as ⟨u0, e_u0⟩
    subst e_u0
    step with extend x1 m0.val[c.val]! (by rw [a1.len, r0.len]; omega) as ⟨x2, hx2⟩
    step as ⟨o, ho⟩
    step as ⟨c1, hc1⟩
    refine ⟨hc, hc1, _, ho, ?_⟩
    rw [hx2]
    refine (append a1 r0).congr fun j _ => ?_
    unfold vMat
    split_ifs with a b <;> first | omega | rfl | skip
    · rw [hs j b]
    · rw [hi1, hi]
  · simp only [WP.spec_ok]; exact ⟨by scalar_tac, trivial⟩

end Sylvanite.Impl
