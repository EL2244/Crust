import Refine.GyreHelpedBatch.Proof.Rounds
import Refine.GyreHelped.Proof.Key
import Refine.GyreHelpedBatch.Proof.Roots
import Refine.GyreHelpedBatch.Statement.KeyCircuit
/-! # Batch 1 of key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open keycircuit

theorem c_rho : RHO_DRAWS.val = 264 := by simp [RHO_DRAWS]
theorem c_coins : COINS.val = 16 := by simp [COINS]
variable [Wide]
theorem c_coef : COEFFICIENTS ⦃ r => r.val = 2816 ⦄ := by
  have := Wide.max
  have a : key.N1.val = 1280 := by simp [key.N1]
  have b : key.N2.val = 1536 := by simp [key.N2]
  unfold COEFFICIENTS
  step as ⟨r, h⟩
  omega
theorem c_trit : TRIT_DRAWS ⦃ r => r.val = 5640 ⦄ := by
  have := Wide.max
  unfold TRIT_DRAWS
  step with c_coef as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  omega
theorem c_fresh : FRESH ⦃ r => r.val = 5920 ⦄ := by
  have := Wide.max
  have := c_rho
  have := c_coins
  unfold FRESH
  step with c_trit as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  omega
theorem range_get {l : List U32} {τ : ℕ → Fq} {n i : ℕ} (h : Holds l ((List.range n).map τ)) (hi : i < n) : Is l[i]! (τ i) := by
  have := h.get (i := i) (by simpa using hi)
  simpa using this
theorem holds_range {l : List U32} {τ : ℕ → Fq} {n : ℕ} (hl : l.length = n) (h : ∀ i < n, Is l[i]! (τ i)) :
    Holds l ((List.range n).map τ) := holds_iff.2 ⟨by simpa using hl, fun i hi => by simpa using h i (by simpa using hi)⟩

theorem key_first_spec {τ : ℕ → Fq} (p : KeyCircuit) (f : shows.Fresh) (hf : Holds f.values.val ((List.range 5920).map τ)) (h0 : f.next.val = 0) :
    p.first f ⦃ v p' f' => (∃ t, p' = { p with tape := t } ∧ Holds t.val ((List.range 5920).map τ)) ∧ f'.next.val = 5920 ∧
      Round v.val 264 5904 fun i => ⟨[(τ i, τ i)], 0⟩ ⦄ := by
  have := Wide.max
  have := c_rho
  unfold KeyCircuit.first
  step with c_fresh as ⟨a, ha⟩
  step with c_fresh as ⟨b, hb⟩
  have l0 (v : alloc.vec.Vec U32) (hv : v.val = []) : KeyCircuit.first_loop0 ⟨0#usize, b⟩ v f ⦃ t f' =>
      Holds t.val ((List.range 5920).map τ) ∧ f'.next.val = 5920 ⦄ := by
    unfold KeyCircuit.first_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec U32 × shows.Fresh) => Holds s.1.val ((List.range k).map τ) ∧ s.2.values = f.values ∧
      s.2.next.val = k) _ _ _ _ (by simp) ⟨by rw [hv]; rfl, rfl, h0⟩ ?_ ?_
    · rintro i it it' ⟨x, g⟩ hi e ⟨h1, h2, h3⟩
      have hl := h1.length
      simp only [List.length_map, List.length_range] at hl h1 h2 h3
      simp only [KeyCircuit.first_loop0.body, e, bind_tc_ok]
      step with fresh_take g (h2 ▸ hf) (by omega) as ⟨y, g', y1, y2, y3⟩
      step as ⟨x', hx⟩
      refine ⟨_, rfl, ?_, y2.trans h2, show g'.next.val = _ by omega⟩
      rw [hx, List.range_succ, List.map_append]
      refine h1.push ?_
      rwa [h3, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range] at y1
    · rintro it it' ⟨x, g⟩ e ⟨h1, _, h3⟩
      simp only [KeyCircuit.first_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hb ▸ h1, hb ▸ h3⟩
  step with l0 _ (with_capacity_val _) as ⟨t, f', ht, hn⟩
  have tl : t.val.length = 5920 := by simpa using ht.length
  step with c_trit as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have l1 (v : alloc.vec.Vec shows.Show) (hv : v.val = []) : KeyCircuit.first_loop1 ⟨0#usize, RHO_DRAWS⟩ t v ⦃ r =>
      r.val.length = 264 ∧ ∀ j < 264, IsShow r.val[j]! ⟨[(τ j, τ j)], 0⟩ ∧ r.val[j]!.kind = .Open ⦄ := by
    unfold KeyCircuit.first_loop1
    refine spec_mono (push_loop _ (fun j s => IsShow s ⟨[(τ j, τ j)], 0⟩ ∧ s.kind = .Open) _ v hv ?_ ?_) fun r h => c_rho ▸ h
    · intro i it it' x hi e hx
      simp only [KeyCircuit.first_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_get t i (by omega) as ⟨y, hy⟩
      subst hy
      step with vec_get t i (by omega) as ⟨z, hz⟩
      subst hz
      step with show_product .Open (range_get ht (i := i.val) (by omega)) (range_get ht (i := i.val) (by omega)) as ⟨s, s1, s2⟩
      step as ⟨x', hx'⟩
      exact ⟨s, x', s1, s2, hx', rfl⟩
    · intro it it' x e
      simp [KeyCircuit.first_loop1.body, e]
  step with l1 _ (with_capacity_val _) as ⟨o1, g1, g2⟩
  step with c_trit as ⟨c', hc'⟩
  have l2 : KeyCircuit.first_loop2 ⟨0#usize, c'⟩ t o1 ⦃ r => ∃ l, r.val = o1.val ++ l ∧ l.length = c'.val ∧ ∀ j < c'.val,
      IsShow l[j]! ⟨[(τ (264 + j), τ (264 + j))], 0⟩ ∧ l[j]!.kind = .Keep ⦄ := by
    unfold KeyCircuit.first_loop2
    refine append_loop _ (fun j s => IsShow s ⟨[(τ (264 + j), τ (264 + j))], 0⟩ ∧ s.kind = .Keep) _ o1 ?_ ?_
    · intro i it it' x hi e hx
      simp only [KeyCircuit.first_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step as ⟨k, hk⟩
      step with vec_get t k (by omega) as ⟨y, hy⟩
      subst hy
      have := range_get ht (i := k.val) (by omega)
      step with show_product .Keep this this as ⟨s, s1, s2⟩
      step as ⟨x', hx'⟩
      exact ⟨s, x', by rwa [show k.val = 264 + i.val by omega] at s1, s2, hx', rfl⟩
    · intro it it' x e
      simp [KeyCircuit.first_loop2.body, e]
  step with l2 as ⟨o2, l, e1, e2, e3⟩
  refine ⟨⟨t, rfl, ht⟩, hn, by rw [e1, List.length_append]; omega, fun j hj => ?_⟩
  rw [e1]
  split_ifs with h
  · rw [get_left _ _ (by omega)]; exact g2 j h
  · rw [get_right _ _ (by omega), g1]
    have := e3 (j - 264) (by omega)
    rwa [show 264 + (j - 264) = j by omega] at this

theorem key_second_spec {τ sq : ℕ → Fq} (p : KeyCircuit) (ht : Holds p.tape.val ((List.range 5920).map τ))
    (hs : Holds p.squares.val ((List.range 5640).map sq)) :
    p.second ⦃ v => Round v.val 5640 5640 fun i => ⟨[(τ (264 + i), sq i)], 0⟩ ⦄ := by
  have := Wide.max
  have := c_rho
  have tl : p.tape.val.length = 5920 := by simpa using ht.length
  have sl : p.squares.val.length = 5640 := by simpa using hs.length
  unfold KeyCircuit.second KeyCircuit.second_loop
  step with c_trit as ⟨a, ha⟩
  step with c_trit as ⟨b, hb⟩
  refine spec_mono (push_loop _ (fun j s => IsShow s ⟨[(τ (264 + j), sq j)], 0⟩ ∧ s.kind = .Open) _ _ (by simp) ?_ ?_) fun r h =>
    ⟨h.1.trans hb, fun j hj => by rw [if_pos hj]; exact h.2 j (by omega)⟩
  · intro i it it' x hi e hx
    simp only [KeyCircuit.second_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨k, hk⟩
    step with vec_get p.tape k (by omega) as ⟨y, hy⟩
    subst hy
    step with vec_get p.squares i (by omega) as ⟨z, hz⟩
    subst hz
    step with show_product .Open (range_get ht (i := k.val) (by omega)) (range_get hs (i := i.val) (by omega)) as ⟨s, s1, s2⟩
    step as ⟨x', hx'⟩
    exact ⟨s, x', by rwa [show k.val = 264 + i.val by omega] at s1, s2, hx', rfl⟩
  · intro it it' x e
    simp [KeyCircuit.second_loop.body, e]

theorem lane_spec' {w p} {o : Fin 1 → Fq} (h : Holds w.val (ofFn o)) (b : Bool) :
    lane_of (.Opened w p) b ⦃ r b' => Is r (Key.lane o) ∧ b' = b ⦄ := by
  have hl : w.val.length = 1 := h.len
  unfold lane_of shows.Out.lanes
  simp only [clone_vec core.clone.CloneU32 (fun _ => rfl), bind_tc_ok]
  rw [if_pos (by scalar_tac), alloc.vec.Vec.index_slice_index]
  step with vec_get w 0#usize (by simp [hl]) as ⟨y, hy⟩
  subst hy
  exact h.ofFn_get 0

/-- The first m places below k that pass, with their roots, and the flag. -/
def Picked (good bad : ℕ → Prop) (root : ℕ → Fq) (m k : ℕ) (p : KeyCircuit)
    (s : KeyCircuit × alloc.vec.Vec U32 × alloc.vec.Vec Usize) : Prop :=
  (∃ b, s.1 = { p with void := b } ∧ (b = true ↔ p.void = true ∨ ∃ j < k, bad j)) ∧
    nats s.2.2.val = ((List.range k).filter fun j => good j).take m ∧
    Holds s.2.1.val ((((List.range k).filter fun j => good j).take m).map root)
theorem Picked.skip {good bad root m k p s} (h : Picked good bad root m k p s) (b) (hb : b = true ↔ s.1.void = true ∨ bad k)
    (hg : ¬ good k ∨ m ≤ s.2.1.val.length) : Picked good bad root m (k + 1) p ({ s.1 with void := b }, s.2) := by
  obtain ⟨⟨b', e, h1⟩, h2, h3⟩ := h
  have l := h3.length
  have : ((List.range (k + 1)).filter fun j => good j).take m = ((List.range k).filter fun j => good j).take m := by
    rw [List.range_succ, List.filter_append]
    by_cases c : good k
    · rw [List.filter_cons_of_pos (by simpa), List.filter_nil, take_push, if_neg]
      rw [List.length_map] at l
      have := hg.resolve_left (not_not.2 c)
      omega
    · rw [List.filter_cons_of_neg (by simpa), List.filter_nil, List.append_nil]
  refine ⟨⟨b, by rw [e], ?_⟩, this ▸ h2, this ▸ h3⟩
  rw [hb, e, h1, or_assoc, Nat.exists_lt_succ_right]
theorem Picked.push {good bad root m k p s} (h : Picked good bad root m k p s) (hb : ¬ bad k) (hg : good k)
    (hm : s.2.1.val.length < m) {r i} {x : alloc.vec.Vec U32} {y : alloc.vec.Vec Usize} (hr : Is r (root k)) (hi : i.val = k)
    (hx : x.val = s.2.1.val ++ [r]) (hy : y.val = s.2.2.val ++ [i]) : Picked good bad root m (k + 1) p (s.1, x, y) := by
  obtain ⟨⟨b', e, h1⟩, h2, h3⟩ := h
  have l := h3.length
  have : ((List.range (k + 1)).filter fun j => good j).take m = ((List.range k).filter fun j => good j).take m ++ [k] := by
    rw [List.range_succ, List.filter_append, List.filter_cons_of_pos (by simpa), List.filter_nil, take_push, if_pos]
    rw [List.length_map] at l
    omega
  refine ⟨⟨b', e, ?_⟩, ?_, ?_⟩
  · rw [h1, Nat.exists_lt_succ_right]; simp [hb]
  · rw [this, hy, nats_append, h2]; simp [nats, hi]
  · rw [this, hx, List.map_append]; exact h3.push hr
theorem root_sq {x : Fq} (h : IsSquare x) : Gyre.Circuit.root x * Gyre.Circuit.root x = x := by
  obtain ⟨y, rfl⟩ := h
  have ex : ∃ s : Fq, s.val ≤ q / 2 ∧ s * s = y * y := by
    by_cases c : y.val ≤ q / 2
    · exact ⟨y, c, rfl⟩
    · refine ⟨-y, ?_, neg_mul_neg _ _⟩
      rw [ZMod.neg_val]
      split_ifs
      · omega
      · unfold q at *; omega
  exact (epsilon_spec ex).2

theorem pick_bits {o : ℕ → Fin 1 → Fq} (p : KeyCircuit) (outs : Slice shows.Out) (hl : 264 ≤ outs.val.length)
    (ho : ∀ t < 264, ∃ w q, outs.val[t]! = .Opened w q ∧ Holds w.val (ofFn (o t))) (a b) (ha : a.val = []) (hb : b.val = []) :
    KeyCircuit.take_first_loop0 ⟨0#usize, RHO_DRAWS⟩ p outs a b ⦃ s => Picked (fun j => IsSquare (Key.lane (o j)) ∧ Key.lane (o j) ≠ 0)
      (fun j => ¬ IsSquare (Key.lane (o j))) (fun j => Gyre.Circuit.root (Key.lane (o j))) 256 264 p s ⦄ := by
  have := Wide.max
  have := c_rho
  unfold KeyCircuit.take_first_loop0
  refine index_loop _ (fun k s => Picked (fun j => IsSquare (Key.lane (o j)) ∧ Key.lane (o j) ≠ 0)
      (fun j => ¬ IsSquare (Key.lane (o j))) (fun j => Gyre.Circuit.root (Key.lane (o j))) 256 k p s) _ _ _ _ (by simp) ⟨⟨p.void, rfl, by simp⟩, by simp [hb, nats], by rw [ha]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, r, l⟩ hi e h
    have l1 : r.val.length ≤ 256 := by rw [h.2.2.length, List.length_map, List.length_take]; omega
    have l2 : l.val.length ≤ 256 := by rw [← nats_length, h.2.1, List.length_take]; omega
    obtain ⟨w, q, e1, e2⟩ := ho i.val (by omega)
    simp only [KeyCircuit.take_first_loop0.body, e, bind_tc_ok]
    step with slice_get outs i (by omega) as ⟨y, hy⟩
    subst hy
    rw [e1]
    step with lane_spec' e2 x.void as ⟨v, b, hv, hb'⟩
    subst hb'
    step with low_root_spec hv as ⟨z, hz⟩
    by_cases c : IsSquare (Key.lane (o i.val))
    · rw [if_pos c] at hz
      obtain ⟨z, rfl, hz'⟩ := Option.map_eq_some_iff.1 hz
      have zr : z.val = 0 ↔ Key.lane (o i.val) = 0 := by
        rw [hz', ZMod.val_eq_zero]
        exact ⟨fun h => by rw [← root_sq c, h, mul_zero], fun h => mul_self_eq_zero.1 ((root_sq c).trans h)⟩
      dsimp only
      split
      · exact (spec_ok _).2 ⟨_, rfl, h.skip x.void (by simp [c]) (.inl fun g => g.2 (zr.1 rfl))⟩
      · rename_i n0
        have n1 : Key.lane (o i.val) ≠ 0 := fun g => n0 (UScalar.eq_of_val_eq (zr.2 g))
        split
        · step as ⟨r', hr⟩
          step as ⟨l', hl'⟩
          exact ⟨_, rfl, h.push (not_not.2 c) ⟨c, n1⟩ (by scalar_tac) hz' rfl hr hl'⟩
        · exact (spec_ok _).2 ⟨_, rfl, h.skip x.void (by simp [c]) (.inr (by scalar_tac))⟩
    · rw [if_neg c, Option.map_eq_none_iff] at hz
      subst hz
      exact (spec_ok _).2 ⟨_, rfl, h.skip true (by simp [c]) (.inl fun g => c g.1)⟩
  · rintro it it' ⟨x, r, l⟩ e h
    simp only [KeyCircuit.take_first_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, c_rho ▸ h⟩

theorem pick_trits {o : ℕ → Fin 1 → Fq} (p : KeyCircuit) (outs : Slice shows.Out) (n : Usize) (hn : n.val = 5640) (hl : 5640 ≤ outs.val.length)
    (ho : ∀ t < 5640, ∃ w q, outs.val[t]! = .Opened w q ∧ Holds w.val (ofFn (o t))) (a b) (ha : a.val = []) (hb : b.val = []) :
    KeyCircuit.take_second_loop0 ⟨0#usize, n⟩ p outs a b ⦃ s => Picked (fun j => (∃ y, y ^ 3 = Key.lane (o j)) ∧ Key.lane (o j) ≠ 0)
      (fun j => ¬ ∃ y, y ^ 3 = Key.lane (o j)) (fun j => Key.lane (o j) ^ 1862315) 5632 5640 p s ⦄ := by
  have := Wide.max
  unfold KeyCircuit.take_second_loop0
  refine index_loop _ (fun k s => Picked (fun j => (∃ y, y ^ 3 = Key.lane (o j)) ∧ Key.lane (o j) ≠ 0)
      (fun j => ¬ ∃ y, y ^ 3 = Key.lane (o j)) (fun j => Key.lane (o j) ^ 1862315) 5632 k p s) _ _ _ _ (by simp) ⟨⟨p.void, rfl, by simp⟩, by simp [hb, nats], by rw [ha]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, r, l⟩ hi e h
    have l1 : r.val.length ≤ 5632 := by rw [h.2.2.length, List.length_map, List.length_take]; omega
    have l2 : l.val.length ≤ 5632 := by rw [← nats_length, h.2.1, List.length_take]; omega
    obtain ⟨w, q, e1, e2⟩ := ho i.val (by omega)
    simp only [KeyCircuit.take_second_loop0.body, e, bind_tc_ok]
    step with slice_get outs i (by omega) as ⟨y, hy⟩
    subst hy
    rw [e1]
    step with lane_spec' e2 x.void as ⟨v, b, hv, hb'⟩
    subst hb'
    have zr : v = 0#u32 ↔ Key.lane (o i.val) = 0 := Is.eq_iff' hv (show Is 0#u32 0 from rfl)
    split
    · rename_i n0
      have n1 : Key.lane (o i.val) ≠ 0 := fun g => by simp [zr.2 g] at n0
      step with cube_root_spec hv as ⟨z, hz⟩
      by_cases c : ∃ y, y ^ 3 = Key.lane (o i.val)
      · rw [if_pos ⟨n1, c⟩] at hz
        obtain ⟨z, rfl, hz'⟩ := Option.map_eq_some_iff.1 hz
        dsimp only
        step with c_coef as ⟨k, hk⟩
        step as ⟨k', hk'⟩
        split
        · step as ⟨r', hr⟩
          step as ⟨l', hl'⟩
          exact ⟨_, rfl, h.push (not_not.2 c) ⟨c, n1⟩ (by scalar_tac) hz' rfl hr hl'⟩
        · exact (spec_ok _).2 ⟨_, rfl, h.skip x.void (by simp only [c, not_true, or_false]) (.inr (by scalar_tac))⟩
      · rw [if_neg (fun g => c g.2), Option.map_eq_none_iff] at hz
        subst hz
        exact (spec_ok _).2 ⟨_, rfl, h.skip true (by simp only [c, not_false_iff, or_true]) (.inl fun g => c g.1)⟩
    · rename_i n0
      have n1 : Key.lane (o i.val) = 0 := zr.1 (UScalar.eq_of_val_eq (by simpa using n0))
      exact (spec_ok _).2 ⟨_, rfl, h.skip x.void (by simp only [show ∃ y, y ^ 3 = Key.lane (o i.val) from ⟨0, by simp [n1]⟩, not_true, or_false])
        (.inl fun g => g.2 n1)⟩
  · rintro it it' ⟨x, r, l⟩ e h
    simp only [KeyCircuit.take_second_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hn ▸ h⟩

end Refine.GyreHelpedBatch
