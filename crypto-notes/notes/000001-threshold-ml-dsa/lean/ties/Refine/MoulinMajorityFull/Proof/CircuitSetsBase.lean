import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
open Moulin MoulinMajority
open _root_.Rust moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

variable {x : circuit.Coin} {s : ℕ → Ys → ℕ → Fp}
theorem setWire_set (a : Array U32 128#usize) (i : Usize) (w : U32) (y : ℕ) (hi : i.val < 128) :
    setWire (a.set i w) y = if y = i.val then w.val else setWire a y := by
  unfold setWire
  split
  · next e => subst e; simp_lists
  · next e => simp_lists
theorem at_run (h : Is c m) {w : program.Wires} {a n : ℕ} (hw : wv w = Wv.run a n) (hm : m.Made (Wv.run a n)) (i : Usize) (hi : i.val < n) :
    c.at w i ⦃ r => r.val = a + i.val ⦄ := spec_mono (at_spec h (isW_run c hw) hm i hi) fun _ e => e.trans (get_run ..)
theorem single_top : ∀ i < 7, 2 ^ i < 128 ∧ (2 ^ i).log2 = i := by decide
theorem single_made : ∀ y ∈ made0, y = 6 ∨ y = 24 ∨ y = 96 ∨ ∃ i < 7, y = 2 ^ i := by decide
theorem first_sets_spec (h : Is c m) {bits pairs : program.Wires} {a q : ℕ} (hb : wv bits = Wv.run a 44) (hp : wv pairs = Wv.run q 22)
    (mb : m.Made (Wv.run a 44)) (mp : m.Made (Wv.run q 22)) (sets : Array U32 128#usize) :
    circuit.first_sets c bits pairs sets ⦃ r => ∀ y ∈ made0, setWire r y = singleWire a q y ⦄ := by
  unfold circuit.first_sets circuit.first_sets_loop
  step as ⟨n, hn⟩
  apply spec_bind (Pₘ := fun (r : Array U32 128#usize) => ∀ i < 7, setWire r (2 ^ i) = a + (37 + i))
  · refine span_loop _ (fun k (r : Array U32 128#usize) => ∀ i < k, setWire r (2 ^ i) = a + (37 + i)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' r _ hi e hr
      have hi : i.val < 7 := hn ▸ hi
      unfold circuit.first_sets_loop.body CELL_LOG
      simp only [e, bind_tc_ok]
      step as ⟨u, hu⟩
      have hu : u.val = 37 := by rw [hu]; simp
      step as ⟨v, hv⟩
      step with at_run h hb mb v (by omega) as ⟨w, hw⟩
      have : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
      step as ⟨j, hj, _⟩
      have lt := (single_top _ hi).1
      have hj : j.val = 2 ^ i.val := by
        rw [hj, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e] <;> omega
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, fun t ht => ?_⟩
      rw [hr', setWire_set _ _ _ _ (by omega), hj]
      split
      · next e => rw [Nat.pow_right_injective le_rfl e, hw, hv, hu]
      · next e => exact hr t (by by_contra c; exact e (by rw [show t = i.val by omega]))
    · intro it it' r e hr
      unfold circuit.first_sets_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at hr⟩
  · intro r hr
    step with at_run h hp mp 19#usize (by simp) as ⟨w1, h1⟩
    step as ⟨r1, e1⟩
    step with at_run h hp mp 20#usize (by simp) as ⟨w2, h2⟩
    step as ⟨r2, e2⟩
    step with at_run h hp mp 21#usize (by simp) as ⟨w3, h3⟩
    step as ⟨r3, e3⟩
    rename_i y hy
    rw [e3, setWire_set _ _ _ _ (by simp), e2, setWire_set _ _ _ _ (by simp), e1, setWire_set _ _ _ _ (by simp), h1, h2, h3, singleWire]
    rcases single_made y hy with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · simp
    · simp
    · simp
    · have : 2 ^ i ≠ 6 ∧ 2 ^ i ≠ 24 ∧ 2 ^ i ≠ 96 := (by decide : ∀ i < 7, 2 ^ i ≠ 6 ∧ 2 ^ i ≠ 24 ∧ 2 ^ i ≠ 96) i hi
      simp [this, hr i hi, (single_top i hi).2]
theorem join_products_spec (h : Is c m) {w : program.Wires} {b n : ℕ} {D : List ℕ} (hw : wv w = Wv.run b n) (mw : m.Made (Wv.run b n))
    (first : Usize) (st : Slice (Usize × Usize)) (r : Reads D (twos st.val)) (fit : first.val + st.val.length ≤ n) (hn : n < 2 ^ 32)
    (sets : Array U32 128#usize) : circuit.join_products c w first st sets ⦃ a =>
      ∀ y, setWire a y = joinEnd (twos st.val) (setWire sets) (b + first.val + ·) y ⦄ := by
  unfold circuit.join_products circuit.join_products_loop
  have := big
  have len : (twos st.val).length = st.val.length := by simp [twos]
  refine span_loop _ (fun k (a : Array U32 128#usize) => ∀ y, (∀ j (hj : j < (twos st.val).length), j < k → union (twos st.val)[j] = y →
    setWire a y = b + first.val + j) ∧ ((∀ j (hj : j < (twos st.val).length), j < k → union (twos st.val)[j] ≠ y) → setWire a y = setWire sets y))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' a _ hi e ha
    have hl : i.val < st.val.length := by simpa using hi
    unfold circuit.join_products_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, q, hpq⟩
    step as ⟨again0, again1, eagain⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpq.trans eagain.symm)
    step as ⟨j, hj⟩
    step with at_run h hw mw j (by omega) as ⟨u, hu⟩
    step as ⟨k, hk, _⟩
    have hk : k.val = union (twos st.val)[i.val] := by simp [hk, union, twos, ← hpq]
    have lt : k.val < 128 := hk ▸ (r.1 _ (List.getElem_mem _)).2.2.2.2.1
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, fun y => ⟨fun t ht t1 e => ?_, fun e => ?_⟩⟩ <;> rw [ha', setWire_set _ _ _ _ lt]
    · by_cases z : t = i.val
      · subst z; rw [if_pos (by rw [hk, e]), hu, hj, add_assoc]
      · rw [if_neg, (ha y).1 t ht (by omega) e]
        intro q
        have := (List.Nodup.getElem_inj_iff r.2 (i := t) (j := i.val) (hi := by simpa using ht) (hj := by simpa [len] using hl)).1
          (by simpa [e, ← hk] using q)
        exact z this
    · rw [if_neg (fun q => e i.val (len ▸ hl) (by omega) (by rw [q, hk])), (ha y).2 fun t ht t1 => e t ht (by omega)]
  · intro it it' a e ha
    unfold circuit.join_products_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun y => ?_⟩
    rcases joinEnd_cases (S := twos st.val) y with ⟨i, hi, e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2]
    · exact (ha y).1 i hi (by simpa [len] using hi) e1
    · exact (ha y).2 fun j hj _ q => e1 (List.mem_map.2 ⟨_, List.getElem_mem hj, q⟩)
theorem hot_spec' (h : Is c m) (f : m.Fine pts) (hs : CoinSets m x made2 s) (w : CoinSetsFree m x made2) (k : Usize) (hk : k.val < 2)
    (fit : m.Fits 256) :
    circuit.Coin.hot x c k ⦃ r c' => ∃ m', Added pts c m c' m' 256 ∧ Holds m' r 120 fun ys => hotEnd (s k.val ys) ⦄ := by
  unfold circuit.Coin.hot alloc.vec.Vec.with_capacity
  have := big
  step as ⟨n, hn⟩
  step with one_spec h as ⟨o, ho⟩
  step as ⟨v, hv⟩
  step as ⟨n', hn'⟩
  step with hot_loop_spec x k n' v hk hn' (by simp [hv]) (fun y hy p => lt_missing h ((hs _ hk).2 y (made_all y hy p)).1) as ⟨l, l1, l2, l3⟩
  obtain ⟨made, a, has, ready⟩ := hot_calls f (hs _ hk) (w _ hk) l1 (l2.trans (by simp [hv, nats, ho])) l3
  have e : l.deref.val.map (·.val) = nats l.val := by rw [deref_val]; rfl
  step with list_spec h l.deref (by rw [e, PreList, l1]; have := fit.2; omega) as ⟨u, c1, i1, w1, x1⟩
  rw [e] at i1 w1
  step with map_spec i1 w1 .OneHot ⟨by have := fit.1; simp only [PreNode, list, l1]; omega, made⟩ as ⟨u2, c2, i2, w2, x2⟩
  step with Wires.slice_spec w2 ⟨0#usize, CELLS⟩ (by simp) (by simp [CELLS, Prog.map, node, Wv.run, list, l1])
    (by have := fit.1; simp [Prog.map, node, Wv.run, list]; omega) as ⟨u3, w3⟩
  have e3 := w3.1
  simp only [CELLS] at e3
  exact ⟨_, ⟨i2, x1.trans x2, a⟩, by rw [← e3]; rfl, e3 ▸ has, e3 ▸ ready⟩
end Refine.MoulinMajorityFull.Circ
