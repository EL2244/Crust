import Refine.MoulinMajorityFull.Proof.CircuitJoin
import Refine.MoulinMajorityFull.Proof.CircuitPureSegs
open MoulinMajority
open _root_.Rust
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Classical

theorem big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
def subs (a : ℕ) : List ℕ := (List.range (a + 1)).filter fun x => 0 < x ∧ x &&& a = x
theorem subsets_spec (a : Usize) (h : a.val < 128) : circuit.subsets a ⦃ r => nats r.val = subs a.val ⦄ := by
  unfold circuit.subsets circuit.subsets_loop
  have := big
  step as ⟨n, hn⟩
  refine span_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val = (List.range k).filter fun x => 0 < x ∧ x &&& a.val = x) _ _ _ _
    (by simp [hn]) (by simp [nats]) ?_ ?_
  · intro i it it' s h1 hi e hs
    have h1 : 0 < i.val := h1
    have ls : s.val.length ≤ i.val := by
      simpa using (congrArg List.length hs).le.trans (List.length_filter_le ..)
    unfold circuit.subsets_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj, _⟩
    split
    · next c =>
      have c : i.val &&& a.val = i.val := by rw [← UScalar.val_and, ← hj, c]
      step as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [hs', nats_append, hs, List.range_succ, List.filter_append]; simp [nats, h1, c]⟩
    · next c =>
      have c : i.val &&& a.val ≠ i.val := fun q => c (UScalar.eq_of_val_eq (by rw [hj, UScalar.val_and, q]))
      exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.range_succ, List.filter_append]; simp [c]⟩
  · intro it it' s e hs
    unfold circuit.subsets_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, hn, subs]⟩
theorem beside_spec (x : Usize) (ys : Slice Usize) (out : alloc.vec.Vec (Usize × Usize)) (h : out.val.length + ys.val.length < 2 ^ 32) :
    circuit.beside x ys out ⦃ r => twos r.val = twos out.val ++ (nats ys.val).map (x.val, ·) ⦄ := by
  unfold circuit.beside circuit.beside_loop
  have := big
  refine span_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize)) => twos s.val = twos out.val ++ ((nats ys.val).take k).map (x.val, ·))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s _ hi e hs
    have hl : i.val < ys.val.length := by simpa using hi
    have ls := congrArg List.length hs
    simp only [twos, List.length_append, List.length_map, List.length_take, nats_length] at ls
    unfold circuit.beside_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy⟩
    have : s.val.length < Usize.max := by omega
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', List.take_add_one, List.map_append, ← List.append_assoc, ← hs]
    simp [twos, nats, hl, hy]
  · intro it it' s e hs
    unfold circuit.beside_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by simp)]⟩
theorem join_spec (a b : Usize) (out : alloc.vec.Vec (Usize × Usize)) (ha : a.val < 128) (hb : b.val < 128) (h : out.val.length < 2 ^ 20) :
    circuit.join a b out ⦃ r => twos r.val = twos out.val ++ (subs a.val).product (subs b.val) ⦄ := by
  unfold circuit.join circuit.join_loop
  step with subsets_spec a ha as ⟨xs, hx⟩
  step with subsets_spec b hb as ⟨ys, hy⟩
  have small (c : ℕ) (hc : c < 128) : (subs c).length ≤ 128 := (List.length_filter_le ..).trans (by simp; omega)
  have lx : xs.val.length ≤ 128 := by simpa [← hx] using small _ ha
  have ly : ys.val.length ≤ 128 := by simpa [← hy] using small _ hb
  refine span_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize)) => s.val.length ≤ out.val.length + 128 * k ∧
    twos s.val = twos out.val ++ ((nats xs.val).take k).product (nats ys.val)) _ _ _ _ (by simp) (by simp [List.product]) ?_ ?_
  · intro i it it' s _ hi e ⟨ls, hs⟩
    have hl : i.val < xs.val.length := by simpa using hi
    unfold circuit.join_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx'⟩
    step with beside_spec x ys.deref s (by rw [deref_val]; omega) as ⟨s', hs'⟩
    rw [deref_val] at hs'
    have := congrArg List.length hs'
    simp only [twos, List.length_append, List.length_map, nats_length] at this
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hs', hs, List.take_add_one]
    simp [List.product, nats, hl, hx']
  · intro it it' s e ⟨_, hs⟩
    unfold circuit.join_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by simp), hx, hy]⟩
theorem sets_one : setsOf stage1 = (subs 96).product (subs 24) ++ (subs 6).product (subs 1) := by decide +kernel
theorem sets_two : setsOf stage2 = (subs 120).product (subs 7) := by decide +kernel
theorem stage1_spec : circuit.stage 1#usize ⦃ r => twos r.val = setsOf stage1 ⦄ := by
  unfold circuit.stage
  simp only [massert, decide_true, Bool.true_or, if_true, bind_tc_ok]
  step with join_spec 96#usize 24#usize (alloc.vec.Vec.new _) (by simp) (by simp) (by simp) as ⟨v, hv⟩
  have hv : twos v.val = (subs 96).product (subs 24) := by simpa [twos] using hv
  have : v.val.length = 9 := by simpa [twos] using (congrArg List.length hv).trans (by decide +kernel : _ = 9)
  refine spec_mono (join_spec _ _ v (by simp) (by simp) (by omega)) fun r hr => ?_
  rw [hr, hv, sets_one]; rfl
theorem stage2_spec : circuit.stage 2#usize ⦃ r => twos r.val = setsOf stage2 ⦄ := by
  unfold circuit.stage
  have : (2#usize : Usize) ≠ 1#usize := by simp
  simp only [massert, decide_true, Bool.or_true, if_true, bind_tc_ok, if_neg this]
  refine spec_mono (join_spec _ _ _ (by simp) (by simp) (by simp)) fun r hr => ?_
  rw [hr, sets_two]; simp [twos]
theorem setWire_get (a : Array U32 128#usize) {x : ℕ} (h : x < a.val.length) : setWire a x = (a.val[x]).val := by rw [setWire, getElem!_pos a.val x h]
@[step] theorem join_factors_spec (a : Array U32 128#usize) (st : Slice (Usize × Usize)) (xs ys : alloc.vec.Vec U32)
    (h : ∀ z ∈ twos st.val, z.1 < 128 ∧ z.2 < 128 ∧ setWire a z.1 < 2 ^ 32 - 1 ∧ setWire a z.2 < 2 ^ 32 - 1)
    (n : xs.length + st.length < 2 ^ 32 ∧ ys.length + st.length < 2 ^ 32) :
    circuit.join_factors a st xs ys ⦃ xs' ys' => nats xs'.val = nats xs.val ++ (Prog.joinFacs (twos st.val) (setWire a)).map (·.1) ∧
      nats ys'.val = nats ys.val ++ (Prog.joinFacs (twos st.val) (setWire a)).map (·.2) ⦄ := by
  unfold circuit.join_factors circuit.join_factors_loop
  have := big
  have la : a.val.length = 128 := by simp
  refine span_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    nats s.1.val = nats xs.val ++ (Prog.joinFacs ((twos st.val).take k) (setWire a)).map (·.1) ∧
    nats s.2.val = nats ys.val ++ (Prog.joinFacs ((twos st.val).take k) (setWire a)).map (·.2)) _ _ _ _ (by simp) (by simp [Prog.joinFacs]) ?_ ?_
  · rintro i it it' ⟨p, q⟩ _ hi e ⟨h1, h2⟩
    have hl : i.val < st.val.length := by simpa using hi
    have l1 := congrArg List.length h1
    have l2 := congrArg List.length h2
    simp only [Prog.joinFacs, twos, List.length_append, List.length_map, List.length_take, nats_length] at l1 l2
    simp only [alloc.vec.Vec.length, Slice.length] at n
    unfold circuit.join_factors_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, y, hxy⟩
    step as ⟨again0, again1, eagain⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hxy.trans eagain.symm)
    obtain ⟨b1, b2, b3, b4⟩ := h (x.val, y.val) (List.mem_map.2 ⟨_, List.getElem_mem hl, by rw [← hxy]⟩)
    dsimp only at b1 b2 b3 b4
    rw [setWire_get a (by omega)] at b3 b4
    step as ⟨w, hw⟩
    step with made_spec w (hw ▸ b3) as ⟨w1, hw1⟩
    have : p.val.length < Usize.max := by omega
    step as ⟨p', hp⟩
    step as ⟨u, hu⟩
    step with made_spec u (hu ▸ b4) as ⟨u1, hu1⟩
    have : q.val.length < Usize.max := by omega
    step as ⟨q', hq⟩
    have t : Prog.joinFacs ((twos st.val).take (i.val + 1)) (setWire a) =
        Prog.joinFacs ((twos st.val).take i.val) (setWire a) ++ [(w.val, u.val)] := by
      rw [List.take_add_one, hw, hu, ← setWire_get a, ← setWire_get a]; simp [Prog.joinFacs, twos, hl, ← hxy]
    exact ⟨_, rfl, by rw [hp, t, nats_append, h1, hw1]; simp [nats], by rw [hq, t, nats_append, h2, hu1]; simp [nats]⟩
  · rintro it it' ⟨p, q⟩ e ⟨h1, h2⟩
    unfold circuit.join_factors_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [twos])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
@[step] theorem hot_loop_spec (c : circuit.Coin) (k e : Usize) (v : alloc.vec.Vec U32) (hk : k.val < 2) (he : e.val = 128)
    (hv : v.length = 1) (h : ∀ x < 128, 0 < x → setWire c.sets.val[k.val]! x < 2 ^ 32 - 1) :
    circuit.Coin.hot_loop ⟨1#usize, e⟩ c k v ⦃ r => (nats r.val).length = 128 ∧ (nats r.val).getD 0 0 = (nats v.val).getD 0 0 ∧
      ∀ x < 128, 0 < x → (nats r.val).getD x 0 = setWire c.sets.val[k.val]! x ⦄ := by
  unfold circuit.Coin.hot_loop
  have := big
  have lk : k.val < c.sets.val.length := by simpa using hk
  rw [getElem!_pos c.sets.val k.val lk] at h ⊢
  refine span_loop _ (fun j (s : alloc.vec.Vec U32) => (nats s.val).length = j ∧ (nats s.val).getD 0 0 = (nats v.val).getD 0 0 ∧
      ∀ x < j, 0 < x → (nats s.val).getD x 0 = setWire c.sets.val[k.val] x) _ _ _ _ (by simp [he]) ⟨by simpa using hv, rfl, by simp⟩ ?_ ?_
  · rintro i it it' s h0 hi e' ⟨h1, h2, h3⟩
    have h0 : 0 < i.val := h0
    have hi : i.val < 128 := he ▸ hi
    unfold circuit.Coin.hot_loop.body
    simp only [e', bind_tc_ok]
    step as ⟨a, ha⟩
    subst ha
    step as ⟨w, hw⟩
    have hw : w.val = setWire c.sets.val[k.val] i.val := by rw [hw, setWire_get]
    step with made_spec w (hw ▸ h _ hi h0) as ⟨w1, hw1⟩
    have : s.val.length < Usize.max := by simp at h1; omega
    step as ⟨s', hs'⟩
    rw [hw1] at hs'
    have ns : nats s'.val = nats s.val ++ [w.val] := by rw [hs', nats_append]; rfl
    refine ⟨_, rfl, by simp [ns, ← h1], by rw [ns, List.getD_append _ _ _ _ (by omega), h2], fun x hx p => ?_⟩
    rw [ns]
    by_cases q : x = i.val
    · rw [List.getD_append_right _ _ _ _ (by omega), h1, q, ← hw]; simp
    · rw [List.getD_append _ _ _ _ (by omega), h3 x (by omega) p]
  · rintro it it' s e' hs
    unfold circuit.Coin.hot_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [he] at hs⟩
end Refine.MoulinMajorityFull.Circ
