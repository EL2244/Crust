import Refine.SeedEngine.Proof.Link.WeighRead
/-! # The weights of the ties -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Refine.Mldsa (Gives read)
variable {P : Plan}

theorem allTied_succ (m i : ℕ) : allTied P m (i + 1) = allTied P m i + if modOf P i = m then tied P i else 0 := by
  by_cases c : modOf P i = m <;> simp [allTied, List.range_succ, List.filter_append, c]
theorem allTied_mono (m : ℕ) {i j : ℕ} (h : i ≤ j) : allTied P m i ≤ allTied P m j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [allTied_succ]; omega

/-- The sums of one vector of ties. -/
theorem nine_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (h : TiesOk P) (i m n : Usize) (hi : i.val < P.ties.val.length)
    (hm : m.val ≤ 1) (hn : n.val ≤ 20) (r : Array link.Weights 2#usize) (sums : alloc.vec.Vec (alloc.vec.Vec U32)) (hs : sums.val = [])
    {t k l j c w} (hw : r.val[m.val]? = some w) (hr : Serves (widthIn m.val) w t k)
    (e : manyIn m.val t (n.val * tied P i.val + c) k = some (l, j)) (hj : j < 2 ^ 56) :
    link.State.weigh_loop0_loop0 ⟨0#usize, n⟩ P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors
      P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals r i m sums ⦃ r' v =>
      v.val.map (nats ·.val) = (List.range n.val).map (fun u => (l.drop (u * tied P i.val)).take (tied P i.val)) ∧
      (∀ a ≠ m.val, r'.val[a]? = r.val[a]?) ∧ ∃ k' w', r'.val[m.val]? = some w' ∧ Serves (widthIn m.val) w' t k' ∧
        manyIn m.val t c k' = some (l.drop (n.val * tied P i.val), j) ⦄ := by
  unfold link.State.weigh_loop0_loop0
  refine index_loop _ (fun u (x : Array link.Weights 2#usize × alloc.vec.Vec (alloc.vec.Vec U32)) =>
    x.2.val.map (nats ·.val) = (List.range u).map (fun u => (l.drop (u * tied P i.val)).take (tied P i.val)) ∧
      (∀ a ≠ m.val, x.1.val[a]? = r.val[a]?) ∧ ∃ k' w', x.1.val[m.val]? = some w' ∧ Serves (widthIn m.val) w' t k' ∧
        manyIn m.val t ((n.val - u) * tied P i.val + c) k' = some (l.drop (u * tied P i.val), j))
    _ _ _ _ (by simp) ⟨by simp [hs], fun _ _ => rfl, k, w, hw, hr, by simpa using e⟩ ?_ ?_
  · rintro u it it' ⟨a, v⟩ hu e ⟨h1, h0, k', w', ew, h2, h3⟩
    dsimp only at h1 h0 ew h2 h3
    simp only [link.State.weigh_loop0_loop0.body, e, bind_tc_ok]
    have la : m.val < a.val.length := by have : a.val.length = 2 := a.property; omega
    step as ⟨w, back, hw, hb⟩
    obtain rfl : w = w' := by rw [List.getElem?_eq_getElem la] at ew; rw [hw]; exact Option.some.inj ew
    step with tied_spec (P := P) W i h hi as ⟨c1, hc1⟩
    rw [show (n.val - u.val) * tied P i.val + c = tied P i.val + ((n.val - (u.val + 1)) * tied P i.val + c) by
      rw [show n.val - u.val = n.val - (u.val + 1) + 1 by omega]; ring] at h3
    obtain ⟨k2, e1, e2⟩ := manyIn_split h3
    have far : k2 ≤ j := (manyIn_facts e2).2.2
    step with valuesIn_spec W A (w := w) m c1 hm h2 (hc1 ▸ e1) (by omega) as ⟨y, w', g1, g2⟩
    have lv : v.val.length = u.val := by simpa using congrArg List.length h1
    have := @usize_big
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, fun b c => ?_, k2, w', ?_, g2, ?_⟩
    · dsimp only
      rw [hv', List.map_append, h1, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, g1, hc1]
    · dsimp only
      rw [hb, Array.set_val_eq, List.getElem?_set_ne (Ne.symm c), h0 b c]
    · dsimp only
      rw [hb, Array.set_val_eq, List.getElem?_set_self la]
    · rw [e2, List.drop_drop, Nat.add_mul, Nat.one_mul]
  · rintro it it' ⟨a, v⟩ e ⟨h1, h0, k', w', ew, h2, h3⟩
    simp only [link.State.weigh_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h0, k', w', ew, h2, by simpa using h3⟩

theorem weights_shaped {t : ℕ → Tape} {l : ℕ → List ℕ} {j : ℕ → ℕ} {f : List (List (List ℕ))} {c}
    (e : ∀ m ≤ 1, manyIn m (t m) (sumCount m * allTied P m P.ties.val.length) 0 = some (l m, j m))
    (hf : ∀ a ∈ f, ∀ b ∈ a, ∀ c ∈ b, c < q) : Shaped P ⟨weightsIn P l, f, c⟩ := by
  refine ⟨hf, fun i hi => ?_⟩
  have hi : i < P.ties.val.length := by simpa [weightsIn] using hi
  obtain ⟨h1, h2, -⟩ := manyIn_facts (e _ (modOf_le P i))
  have : (weightsIn P l)[i]! = (List.range (sumCount (modOf P i))).map fun t =>
      ((l (modOf P i)).drop (sumCount (modOf P i) * allTied P (modOf P i) i + t * tied P i)).take (tied P i) := by
    simp [weightsIn, hi]
  dsimp only
  rw [this]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
  refine ⟨?_, fun c hc => h2 c (List.mem_of_mem_drop (List.mem_of_mem_take hc))⟩
  have hu : u + 1 ≤ _ := List.mem_range.1 hu
  have a := allTied_mono (P := P) (modOf P i) (show i + 1 ≤ _ from hi)
  rw [allTied_succ, if_pos rfl] at a
  have a := Nat.mul_le_mul_left (sumCount (modOf P i)) a
  have b := Nat.mul_le_mul_right (tied P i) hu
  rw [List.length_take, List.length_drop, h1, min_eq_left]
  rw [Nat.add_mul] at b
  rw [Nat.mul_add] at a
  omega

/-- weigh reads public values alone. -/
theorem weigh_spec [X : Ext] {aes} (A : Aes X aes) {s x st y y'} (rid : Array U8 64#usize) (h : Showing P s x) (hy : IsLinked P st y)
    (n : WeighNeeds P y x) (e : linkWeigh P (bytes rid.val) y x = some y') : link.State.weigh st P rid s ⦃ r => IsLinked P r y' ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  obtain ⟨n1, n2, n3⟩ := n
  have W := h.words
  obtain ⟨⟨l0, j0⟩, e0, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨l1, j1⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e0, hj0⟩ := Option.filter_eq_some_iff.1 e0
  obtain ⟨e1, hj1⟩ := Option.filter_eq_some_iff.1 e1
  obtain ⟨l, el⟩ : ∃ l : ℕ → List ℕ, l = fun m => if m = 0 then l0 else l1 := ⟨_, rfl⟩
  obtain ⟨j, ej⟩ : ∃ j : ℕ → ℕ, j = fun m => if m = 0 then j0 else j1 := ⟨_, rfl⟩
  have all : ∀ m ≤ 1, manyIn m (weightTape P (bytes rid.val) x m) (sumCount m * allTied P m P.ties.val.length) 0 = some (l m, j m) :=
    fun m hm => by
      subst el ej
      rcases two_cases hm with rfl | rfl
      · exact e0
      · exact e1
  have hj : ∀ m, j m < 2 ^ 56 := fun m => by
    subst ej
    dsimp only
    split
    · exact of_decide_eq_true hj0
    · exact of_decide_eq_true hj1
  dsimp only
  rw [← el]
  unfold link.State.weigh
  step with coin_spec h rid 1#u8 (j := 0) (by omega) rfl n3 as ⟨k1, g1⟩
  step with new_spec 3 rfl g1 as ⟨w, k2, g2, g3⟩
  step with new_spec 2 rfl g3 as ⟨w1, k3, g4, _⟩
  unfold link.State.weigh_loop0
  have tl : P.ties.val.length < 2 ^ 32 := h.link.lengths.2.2.1
  refine index_loop _ (fun i (z : link.State × mldsa.keccak.Stream × Array link.Weights 2#usize) =>
    nats3 z.1.weights = (weightsIn P l).take i ∧ z.1.factors = st.factors ∧ z.1.powers = st.powers ∧
      ∀ m ≤ 1, ∃ k' w', z.2.2.val[m]? = some w' ∧ Serves (widthIn m) w' (weightTape P (bytes rid.val) x m) k' ∧
        manyIn m (weightTape P (bytes rid.val) x m) (sumCount m * (allTied P m P.ties.val.length - allTied P m i)) k' =
          some ((l m).drop (sumCount m * allTied P m i), j m))
    _ _ _ _ (by simp) ⟨by simp [h1, n1], rfl, rfl, fun m hm => ?start⟩ ?_ ?_
  case start =>
    have := all m hm
    rcases two_cases hm with rfl | rfl
    · exact ⟨0, w, rfl, g2, by simpa [allTied] using this⟩
    · exact ⟨0, w1, rfl, g4, by simpa [allTied] using this⟩
  · rintro i it it' ⟨a, ks, r⟩ hi e ⟨u1, u2, u3, u4⟩
    have hi : i.val < P.ties.val.length := by simpa using hi
    dsimp only at u1 u2 u3 u4
    simp only [link.State.weigh_loop0.body, e, bind_tc_ok]
    apply spec_bind (Pₘ := fun _ : U64 => True)
    · unfold rule.TIE_WEIGHTS; step
    intro i4 _
    step as ⟨b, hb⟩
    subst hb
    simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    step with modulus_spec (P := P) i h.link.ties hi as ⟨m, hm⟩
    have m1 : m.val ≤ 1 := hm ▸ modOf_le P i.val
    step with moduli_spec m m1 as ⟨md, _, _, hm1, _⟩
    obtain ⟨k', w', v1, v2, v3⟩ := u4 _ m1
    have mono := allTied_mono (P := P) m.val (show i.val + 1 ≤ _ from hi)
    have sc := allTied_succ (P := P) m.val i.val
    rw [if_pos hm.symm] at sc
    rw [show allTied P m.val P.ties.val.length - allTied P m.val i.val =
      tied P i.val + (allTied P m.val P.ties.val.length - allTied P m.val (i.val + 1)) by omega, Nat.mul_add] at v3
    step with nine_spec W A h.link.ties i m md.sums hi m1 (hm1 ▸ (sizes m1).2.1) r (.with_capacity _ link.MOST) rfl v1 v2 (hm1 ▸ v3) (hj _)
      as ⟨r2, v, f1, f0, k2, w2, f4, f2, f3⟩
    rw [hm1] at f1 f3
    have wl : (weightsIn P l).length = P.ties.val.length := by simp [weightsIn]
    have la : a.weights.val.length = i.val := by
      have := congrArg List.length u1
      rw [List.length_take, wl, min_eq_left hi.le] at this
      simpa [nats3] using this
    have := @usize_big
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, u2, u3, fun n hn => ?_⟩
    · dsimp only
      rw [nats3, hv', List.map_append, List.take_add_one, ← u1, List.map_singleton, f1]
      simp [nats3, weightsIn, hi, List.drop_drop, hm]
    · dsimp only
      by_cases c : n = m.val
      · subst c
        exact ⟨k2, w2, f4, f2, by rw [f3, List.drop_drop, sc, Nat.mul_add]⟩
      · rw [f0 n c, allTied_succ, if_neg (by omega), Nat.add_zero]
        exact u4 n hn
  · rintro it it' ⟨a, ks, r⟩ e ⟨u1, u2, u3, -⟩
    simp only [link.State.weigh_loop0.body, e, bind_tc_ok]
    dsimp only at u1 u2 u3
    refine (spec_ok _).2 ⟨_, rfl, ?_, u2 ▸ h2, weights_shaped all h3.1, ?_⟩
    · rw [u1, List.take_of_length_le (by simp [weightsIn])]
    · rw [u3]
      dsimp only
      rw [n2] at h4 ⊢
      revert h4
      cases st.powers <;> simp
theorem weigh_length {rid y y' x} (e : linkWeigh P rid y x = some y') :
    y'.weights.length = P.ties.val.length ∧ y'.factors = y.factors ∧ y'.coin = y.coin := by
  obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 e
  simp [weightsIn]

theorem weighs : LinkWeighs := fun _ _ A _ _ _ _ _ _ rid h hy n e => weigh_spec A rid h.showing hy n e

end Refine.SeedEngine.Batch.Proof.Link
