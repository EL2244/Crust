import FaestRefine.Proof.Wires
import FaestRefine.Proof.WiresOps
import FaestRefine.Proof.LiftGates
import Faest.Proof.QS
/-! quicksilver.rs: OWFVerify -/
namespace FaestRefine.Quicksilver
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits Lift
variable (E : Env) {N : Usize}

theorem zk_row_spec (rows : Slice (Std.Array K N)) (key : Std.Array K 4#usize) (sums : Std.Array (Std.Array K 2#usize) N) (row : Usize)
    (h : row.val < rows.length) :
    quicksilver.zk_hash_loop0_loop0 ⟨0#usize, N⟩ rows key sums row ⦃ r => ∀ j < N.val, r.val[j]!.val =
      [sums.val[j]!.val[0]! * key.val[2]! + rows.val[row.val]!.val[j]!, sums.val[j]!.val[1]! * key.val[3]! + rows.val[row.val]!.val[j]!] ⦄ := by
  refine spec_mono (fill_loop _ (fun j (v : Std.Array K 2#usize) => v.val =
      [sums.val[j]!.val[0]! * key.val[2]! + rows.val[row.val]!.val[j]!, sums.val[j]!.val[1]! * key.val[3]! + rows.val[row.val]!.val[j]!])
    _ _ _ (by simp) le_rfl ?_ ?_) fun r hr j hj => hr.1 j (by simp) hj
  · intro i it it' x _ hi e _ hx
    simp only [quicksilver.zk_hash_loop0_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨_, ?_, by rw [a2_post]⟩
    simp only [Array.make, Array.from_val, bang, ← hx i.val (.inr le_rfl), *]
  · intro it it' x e
    simp [quicksilver.zk_hash_loop0_loop0.body, e]

theorem zk_hash_spec (b : Bytes 56#usize) (ch : E.C.Ch2) (h : Enc b.val ch) (rows : Slice (Std.Array K N)) :
    quicksilver.zk_hash b rows ⦃ r => ∀ j < N.val, r.val[j]! = E.C.zkHash ch (rows.val.map (·.val[j]!)) 0 ⦄ := by
  unfold quicksilver.zk_hash
  step*
  have hk : ∀ i < 4, key.val[i]! = E.C.chF ch i := fun i hi => by
    rw [key_post, tab_bang _ hi, s_post]
    exact congrArg GF.mk (by rw [Array.val_to_slice, h, ofBits_drop, Nat.mul_comm 128])
  have : quicksilver.zk_hash_loop0 ⟨0#usize, rows.len⟩ rows key (Array.repeat N (Array.repeat 2#usize g)) ⦃ r => ∀ j < N.val,
      r.val[j]!.val = [horner key.val[2]! (rows.val.map (·.val[j]!)), horner key.val[3]! (rows.val.map (·.val[j]!))] ⦄ := by
    refine index_loop _ (fun k (r : Std.Array (Std.Array K 2#usize) N) => ∀ j < N.val, r.val[j]!.val =
      [horner key.val[2]! ((rows.val.take k).map (·.val[j]!)), horner key.val[3]! ((rows.val.take k).map (·.val[j]!))]) _ _ _ _ (by simp)
      (fun j hj => by rw [repeat_bang _ _ hj, g_post]; rfl) ?_ ?_
    · intro i it it' x hi e hx
      simp only [quicksilver.zk_hash_loop0.body, e, bind_tc_ok]
      step with zk_row_spec as ⟨y, hy⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      rw [hy j hj, hx j hj, List.take_succ_eq_append_getElem (by scalar_tac), bang]
      simp only [horner, List.map_append, List.foldl_append]
      rfl
    · intro it it' x e hx
      simpa [quicksilver.zk_hash_loop0.body, e] using hx
  step with this as ⟨sums, hs⟩
  refine spec_mono (fill_loop _ (fun j v => v = E.C.zkHash ch (rows.val.map (·.val[j]!)) 0) _ _ _ (by simp) le_rfl ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) hj
  · intro j it it' x _ hj e _ _
    simp only [quicksilver.zk_hash_loop1.body, e, bind_tc_ok]
    step*
    have : g2 = E.C.zkHash ch (rows.val.map (·.val[j.val]!)) 0 := by
      rw [zkHash_eq, chT_eq, ← hk 0 (by omega), ← hk 1 (by omega), ← hk 2 (by omega), ← hk 3 (by omega), g2_post, a_post, bang, hs _ hj]
      simp only [Array.make, Array.from_val, bang, *, List.zipWith, List.sum_cons, List.sum_nil]
      grind
    rw [a1_post, this]
  · intro it it' x e
    simp [quicksilver.zk_hash_loop1.body, e]

theorem length_flatten_le {α : Type} (n c : Nat) {f : Nat → List α} (h : ∀ i, (f i).length ≤ c) : (tab n f).flatten.length ≤ n * c := by
  induction n with
  | zero => simp [tab]
  | succ n ih => have := h n; simp [tab, List.range_succ, Nat.succ_mul, -List.length_flatten] at ih ⊢; omega

theorem length_constraints {Z : Type} (z : ZK 128 Z) (em : Bool) (w x y) : (z.owfConstraints ⟨128, em⟩ w x y).length ≤ 161 := by
  have enc : ∀ a b c d, (z.encCstrnts ⟨128, em⟩ a b c d).length ≤ 80 := fun a b c d =>
    (length_flatten_le _ 16 fun _ => by cases em <;> simp [ZK.inverseShiftRows, tab, OWF.Nst]).trans (by cases em <;> decide)
  unfold ZK.owfConstraints
  cases em
  · have key : ∀ w, (z.keyExpCstrnts ⟨128, false⟩ w).1.length ≤ 10 * 8 := fun w =>
      length_flatten_le _ _ fun _ => length_flatten_le 4 2 fun _ => le_rfl
    simp only [Bool.false_eq_true, if_false, List.length_cons, List.length_append, List.length_map]
    exact (Nat.add_le_add (Nat.succ_le_succ (key _)) (length_flatten_le _ 80 fun _ => enc ..)).trans (by decide)
  · simp only [if_true, List.length_cons]
    exact Nat.succ_le_succ ((enc ..).trans (by omega))

theorem bits_spec {v : vole.Keys} (d : Nat → Bool) {M : BitMatrix} {n : Nat} (hn : v.q.val.length = n) (hn' : n ≤ 960)
    (hM : Is M 1 n fun _ => d) (power : Std.Array K 8#usize) (a : alloc.vec.Vec K) (b : alloc.vec.Vec (Std.Array K 1#usize))
    (ha : a.val = []) (hb : b.val = []) :
    quicksilver.expected_a0_loop0 v ⟨0#usize, v.q.len⟩ v.q M power a b ⦃ bits rows =>
      bits.val = tab n (fun i => v.q.val[i]! + .ofBool (d i) * v.delta) ∧
      rows.val.map (·.val[0]!) = bits.val.map fun bit => bit * (bit + v.delta) * power.val[5]! ⦄ := by
  refine index_loop _ (fun k (s : alloc.vec.Vec K × alloc.vec.Vec (Std.Array K 1#usize)) =>
    s.1.val = tab k (fun i => v.q.val[i]! + .ofBool (d i) * v.delta) ∧
    s.2.val.map (·.val[0]!) = s.1.val.map fun bit => bit * (bit + v.delta) * power.val[5]!) _ _ _ _ (by simp) (by simp [tab, *]) ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨hx, hy⟩
    dsimp only at hx hy
    have lx : x.val.length = i.val := by simp [hx, tab]
    have ly : y.val.length = i.val := by simpa [lx] using congrArg List.length hy
    simp only [quicksilver.expected_a0_loop0.body, e, bind_tc_ok]
    step as ⟨g, hg⟩
    step with get_spec hM as ⟨c, hc⟩
    step*
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [bits1_post, hx, tab, List.range_succ, List.map_append, List.map_singleton, GF.ofBool_mul, bang, *]
    · simp only [bits1_post, rows1_post, List.map_append, hy, List.map_singleton, g5_post, g4_post, g3_post, g2_post, bang]
      simp
  · rintro it it' ⟨x, y⟩ e h
    simpa [quicksilver.expected_a0_loop0.body, e, hn] using h

theorem append_spec (rows : alloc.vec.Vec (Std.Array K 1#usize)) (c : alloc.vec.Vec K) (h : rows.val.length + c.val.length ≤ 2000) :
    quicksilver.expected_a0_loop1 ⟨0#usize, c.len⟩ rows c ⦃ r => r.val.map (·.val[0]!) = rows.val.map (·.val[0]!) ++ c.val ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec (Std.Array K 1#usize)) =>
    r.val.map (·.val[0]!) = rows.val.map (·.val[0]!) ++ c.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have : x.val.length ≤ rows.val.length + i.val := by have := congrArg List.length hx; simp at this; omega
    simp only [quicksilver.expected_a0_loop1.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [rows1_post, List.map_append, hx, List.take_succ_eq_append_getElem (by scalar_tac), List.append_assoc, g_post]
    simp
  · intro it it' x e hx
    simpa [quicksilver.expected_a0_loop1.body, e] using hx

theorem masks_spec (q : Std.Array K 10#usize) (a : Std.Array K 6#usize) (power : Std.Array K 8#usize) (sum : K) (n : Usize) (hn : n.val = 6) :
    quicksilver.expected_a0_loop2 ⟨0#usize, n⟩ q a power sum ⦃ r =>
      r = (List.range 6).foldl (fun acc j => acc + (q.val[j]! * power.val[j]! + a.val[j]! * power.val[j + 1]!)) sum ⦄ := by
  refine spec_mono (fold_loop _ id (fun acc j => acc + (q.val[j]! * power.val[j]! + a.val[j]! * power.val[j + 1]!)) (fun _ _ => True)
    _ _ _ (by simp) trivial ?_ ?_) fun r hr => by rw [hn] at hr; exact hr.1
  · intro j it it' x _ hj e _
    simp only [quicksilver.expected_a0_loop2.body, e, bind_tc_ok]
    step*
    exact ⟨_, rfl, by simp only [id_eq, bang, *]⟩
  · intro it it' x e
    simp [quicksilver.expected_a0_loop2.body, e]


theorem _root_.FaestRefine.expected_a0_spec {k : keys.PublicKey} {pk : PK E.P} (h : KeyOf E k pk) (b : Bytes 56#usize) (ch2 : E.C.Ch2) (hb : Enc b.val ch2)
    {v : vole.Keys} {Δ Q qbar} (hv : KeysOf E v Δ Q qbar) {M : BitMatrix} {d} (hM : Rows M #v[d])
    (s : Std.Array K 6#usize) (a : Vector K 6) (hs : s.val = a.toList) :
    quicksilver.expected_a0 k b v M s ⦃ r => r = E.C.owfVerify pk d Q qbar ch2 Δ a ⦄ := by
  have := E.sizes
  obtain ⟨rfl, hq, hqbar⟩ := hv
  let w : Vector K E.ell := .ofFn fun i => Q[i] + .ofBool (d.getLsbD i) * v.delta
  unfold quicksilver.expected_a0
  step with Wires.powers_spec as ⟨power, hp⟩
  rw [h.params]
  step with constraints_spec as ⟨n⟩
  step with bits_spec (v := v) (n := E.ell) d.getLsbD (by simp [hq]) (by omega) (hM.congr fun r hr l _ => by rw [show r = 0 by omega]; rfl)
    as ⟨bits, rows, hbits, hrows⟩
  iterate 2 simp [alloc.vec.Vec.with_capacity]
  have hw : bits.val = w.toList := list_ext (by simp [hbits, tab]) fun j hj => by
    rw [hbits, tab_bang _ hj, hq, vec_bang, vec_getD_eq _ _ hj, Vector.getElem_ofFn]; rfl
  step with wires_spec E h _ w ((deref_val _).trans hw) as ⟨W, hW⟩
  step with hW as ⟨c, hc⟩
  step with append_spec as ⟨rows', hrows'⟩
  · have := congrArg List.length hrows
    have := length_constraints (mkZK (verifierAlg v.delta)) E.em
    grind
  step with zk_hash_spec E b ch2 hb as ⟨z, hz⟩
  step as ⟨sum, hsum⟩
  simp only [params.DEGREE]
  step as ⟨m, hm⟩
  refine spec_mono (masks_spec _ _ _ _ _ (by scalar_tac)) fun r hr => ?_
  have : rows'.val.map (·.val[0]!) = (E.C.cons (verifierAlg v.delta) pk (w.map (·, 1))).map (·.1) := by
    rw [hrows', hrows, hc, hw, hp 5 (by omega)]
    simp only [ZK.allConstraints, List.map_append, Vector.toList_map, List.map_map]
    refine congrArg (· ++ _) (List.map_congr_left fun x _ => ?_)
    show _ = x * (v.delta ^ 0 * (1 * v.delta) + v.delta ^ 0 * x) * v.delta ^ 5
    grind
  rw [hr, hsum, bang, hz 0 (by simp), deref_val, this, owfVerify_unfold, Vector.map_ofFn, hqbar, hs]
  simp (disch := omega) only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil, hp, vec_bang,
    vec_getD_eq, Function.comp_def]
  grind

end FaestRefine.Quicksilver
