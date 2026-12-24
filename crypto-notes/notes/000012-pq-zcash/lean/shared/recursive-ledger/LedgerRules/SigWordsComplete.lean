import LedgerRules.SigWordsLayerComplete
import LedgerRules.GroundSigSound
import LedgerRules.SigBytesComplete
/-! The circuit of SC is complete: a valid, windowed signature fills the row. -/
set_option linter.unusedSimpArgs false
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
open ChainSigSet (Van VB kL kh bitsTm v_key v_kh v_band van_root At at_app at_self uni bits16)
variable {ρ : Env}
attribute [local irreducible] sumOk
def VY (ρ : Env) (y : Lay Tm) : Lay K := ⟨y.ctr.v ρ, y.vs.map (VL ρ), y.path.map (VL ρ)⟩
def VR (ρ : Env) (u : Nat × List Rw) : (Bool × Bool) × List RV := ((ρ.v u.1 = 1, ρ.v (u.1 + 1) = 1), u.2.map (Rw.val ρ))
theorem put_bits {v d} (h : v ≤ 80) {y} (l : Low (v - 65) y) : put v ((slack v d y).c.getLsbD (v - 65)) ((slack v d y).d.getLsbD (v - 65)) y = slack v d y := by
  have : ∀ (x : K) (s : Bool), x.toNat < 2 ^ (v - 65) → (x ^^^ if s then BitVec.twoPow 64 (v - 65) else 0).getLsbD (v - 65) = s := fun x s a => by
    rw [BitVec.getLsbD_xor, show x.getLsbD _ = false from Nat.testBit_lt_two_pow a]; cases s <;> simp; omega
  simp only [slack, put, this _ _ l.1, this _ _ l.2]
theorem fwd_shape {v d c k} (hv : v ≤ 80) : ∀ zs bs x, zs.all (·.vs.length == v) → (fwd v d c k zs bs x).map (·.1.path.length) = zs.map (·.path.length) ∧ (fwd v d c k zs bs x).map (·.1.ctr) = zs.map (·.ctr) ∧
    ∀ u ∈ fwd v d c k zs bs x, u.1.vs.length = v ∧ (∀ r ∈ u.2.1.2, r.2.2 < 16) ∧ (u.2.2 → u.2.1.2.length = d)
  | [], _, _, _ => ⟨rfl, rfl, nofun⟩
  | z :: r, bs, x, a => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at a
    simp only [fwd, List.map_cons, List.forall_mem_cons, (fwd_shape hv r _ _ a.2).1, (fwd_shape hv r _ _ a.2).2.1, true_and]
    refine ⟨⟨by simp [ends, a.1], plan_lt _ _ _, fun w => ?_⟩, (fwd_shape hv r _ _ a.2).2.2⟩
    exact (Nat.zero_add _).symm.trans (plan_ok (e := ends _ _ z.vs) z.vs 0 0 (by omega) (by rw [a.1]; exact w) fun t v q => by simp [ends, List.getD_eq_getElem?_getD, q]; rfl).2.1
theorem walk_full {k v d rt} (hv : 65 ≤ v ∧ v ≤ 80) : ∀ (zs : List (Lay K)) ys w bs x, zs.all (·.vs.length == v) → ∀ t, t = fwd v d ρ.c (V4 ρ k) zs (bs.map (VB ρ)) (VW ρ x) →
    t.all (·.2.2) → ys.map (VY ρ) = t.map (·.1) → w.map (VR ρ) = t.map (·.2.1) →
    walk ρ.c (V4 ρ k) v d zs (bs.map (VB ρ)) (VW ρ x) = some (V4 ρ rt) → Van ρ (walkT k v d rt ys w bs x)
  | [], [], _, _, x, _, _, _, _, _, _, h => van_root.2 ((v_kh ..).trans (Option.some.inj h))
  | [], _ :: _, _, _, _, _, _, rfl, _, h, _, _ | _ :: _, [], _, _, _, _, _, rfl, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, _, rfl, _, _, h, _ => nomatch h
  | z :: zs, y :: ys, l :: w, bs, x, a, _, rfl, b, e, f, h => by
    simp only [fwd, walk, List.all_cons, Bool.and_eq_true, beq_iff_eq, List.map_cons, List.cons.injEq, VY, VR, Lay.mk.injEq, Prod.mk.injEq, Option.ite_none_right_eq_some] at a b e f h
    have n : ys.length = zs.length := by simpa using (congrArg List.length e.2).trans (by simpa using congrArg List.length (fwd_shape hv.2 zs _ _ a.2).1)
    have p : y.path.length = z.path.length := by rw [← e.1.2.2, List.length_map]
    have q := v_y (ρ := ρ) (o := some y.ctr) hv.2 k l.1 zs.length bs x y.ctr
    rw [f.1.1.1, f.1.1.2, e.1.1, msg, put_bits hv.2 (cut_low ..), ← msg] at q
    simp only [walkT, Van, List.forall_mem_append, n, List.headD_cons, List.tail_cons]
    refine ⟨layer_full (v_step _ _ _) hv a.1 (q ▸ (put_ok hv.2 (cut_low ..) _ _).1) ?_ ?_ ?_ ?_, walk_full hv zs ys w _ _ a.2 _ ?_ b.2 e.2 f.2 ?_⟩ <;>
      simp only [q, v_up, v_key, List.map_drop, e.1.1, e.1.2.1, e.1.2.2, p, h.1, h.2, b.1, f.1.2]
theorem bits_zero (x) : ∀ t ∈ bitsTm x, VB ρ t = false → t.v ρ = 0 := List.forall_mem_map.2 fun j h => by
  simp only [VB, v_out, sem, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.1 h), Option.map_some, Option.getD_some]
  cases BitVec.getLsbD _ j <;> decide
theorem full (S : Set) (hv : 65 ≤ S.v ∧ S.v ≤ 80) (ak m : D Tm) (w : Wit) (zs) (g) (hg : g = (⟨V4 ρ w.p, V4 ρ w.r, w.fors.map (VT ρ), zs⟩ : Sig K))
    (h : verify ρ.c S (V4 ρ ak) (V4 ρ m) g) (n : windowed S ρ.c (V4 ρ m) g) (e : w.lays.map (VY ρ) = (trace S ρ.c (V4 ρ m) g).map (·.1))
    (f : w.rw.map (VR ρ) = (trace S ρ.c (V4 ρ m) g).map (·.2.1)) : Van ρ (zeros S ak m w) := by
  subst hg
  simp only [verify, windowed, trace, v_mid, v_draw, Sig.shape, Sig.ctrs, Bool.and_eq_true, beq_iff_eq, v_zb] at h n e f
  have c := congrArg (List.map (·.ctr)) e; rw [List.map_map, List.map_map] at c
  have c : (w.lays.map (·.ctr)).map (·.v ρ) = zs.map (·.ctr) := List.map_map.trans (c.trans (fwd_shape hv.2 _ _ _ h.1.1.1.2).2.1)
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x a => ?_, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x a => ?_, walk_full hv zs _ _ _ _ h.1.1.1.2 _ (by rw [v_fors]) n e f (by rw [v_fors]; exact h.2)⟩⟩
  · exact (v_band ..).trans (beq_iff_eq.1 (List.all_eq_true.1 h.1.1.2 _ (c ▸ List.mem_map_of_mem (f := (·.v ρ)) a)))
  · obtain ⟨_, -, b⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop (List.mem_of_mem_take a))
    exact bits_zero _ _ b (by simpa using List.all_eq_true.1 h.1.2 _ (List.mem_map_of_mem a))
/-! Numbering. -/
theorem at_vs {l o} (h : At ρ.v o (flat l)) : (vs o l.length).map (VL ρ) = l ∧ (flat l).length = l.length * 3 := by
  have := uni (f := fun x : L K => [x.1, x.2.1, x.2.2]) (n := 3) (val := fun o => (ρ.v o, ρ.v (o + 1), ρ.v (o + 2))) (r := id) l o (fun x _ => ⟨rfl, fun _ k => Prod.ext k.1 (Prod.ext k.2.1 k.2.2.1)⟩) h
  refine ⟨?_, this.2⟩
  rw [vs, List.map_map, ← List.map_id l, ← this.1, List.length_map, List.length_range]; congr 1; funext i; rw [Nat.mul_comm i]; rfl
theorem at_lays {β v} : ∀ (t : List (Lay K × β)) o, (∀ u ∈ t, u.1.vs.length = v) → At ρ.v o (t.flatMap fun u => u.1.ctr :: (flat u.1.vs ++ flat u.1.path)) →
    (lays v o (t.map (·.1.path.length))).map (VY ρ) = t.map (·.1) ∧ (t.flatMap fun u => u.1.ctr :: (flat u.1.vs ++ flat u.1.path)).length = (1 + 3 * v) * t.length + 3 * (t.map (·.1.path.length)).sum
  | [], _, _, _ => ⟨rfl, rfl⟩
  | u :: t, o, a, h => by
    have a := List.forall_mem_cons.1 a; have k := at_app _ _ _ h; have q := at_app _ _ _ k.1.2; have x := at_vs q.1; have y := at_vs q.2
    simp only [List.length_cons, List.length_append, x.2, y.2, a.1] at k x y
    have z := at_lays t (o + 1 + 3 * v + 3 * u.1.path.length) a.2 (by rw [show o + 1 + 3 * v + 3 * u.1.path.length = o + (v * 3 + u.1.path.length * 3 + 1) by omega]; exact k.2)
    simp only [List.map_cons, lays, z, VY, x, List.flatMap_cons, List.length_append, List.length_cons, List.sum_cons, (at_vs q.1).2, (at_vs q.2).2, a.1]
    exact ⟨by rw [Nat.mul_comm 3 v, y.1]; exact congrArg (Lay.mk · _ _ :: _) k.1.1, by rw [Nat.mul_succ (1 + 3 * v)]; omega⟩
/-- a valid signature whose digests are windowed gives variables that meet the row -/
theorem verify_met (S : Set) (hv : 65 ≤ S.v ∧ S.v ≤ 80) {c : Cf} {k m : Dg} {g} (h : verify c S k m g) (n : windowed S c m g) : (stm S).Met c (k.l ++ m.l) ((varsOf S c k m g).getD · 0) := by
  have A : At ((varsOf S c k m g).getD · 0) 0 (varsOf S c k m g) := at_self _ []
  generalize ((varsOf S c k m g).getD · 0) = σ at A
  let ρ : Env := ⟨σ, c, fun _ _ => []⟩
  have sh : g.shape S := by simp only [verify, Bool.and_eq_true] at h; exact h.1.1.1
  simp only [Sig.shape, Bool.and_eq_true, beq_iff_eq] at sh
  obtain ⟨⟨s2, s3⟩, s4⟩ := sh
  obtain ⟨t1, -, t2⟩ : (trace S c m g).map (·.1.path.length) = _ ∧ _ ∧ ∀ u ∈ trace S c m g, _ := fwd_shape hv.2 _ _ _ s4
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, p0, p1, p2, p3, r0, r1, r2, r3, -⟩, A⟩ := at_app _ _ _ A
  obtain ⟨C, A⟩ := at_app _ _ _ A
  obtain ⟨E, A⟩ := at_app _ _ _ A
  have ek : V4 ρ ⟨vr 0, vr 1, vr 2, vr 3⟩ = k := D.ext a0 a1 a2 a3
  have em : V4 ρ ⟨vr 4, vr 5, vr 6, vr 7⟩ = m := D.ext a4 a5 a6 a7
  have f := uni (n := 3 * S.a + 3) (val := fun u => VT ρ (v3 u, vs (u + 3) S.a)) (r := id) g.fors _ (fun x a => by
    have l : x.2.length = S.a := List.eq_of_mem_replicate (s2 ▸ List.mem_map_of_mem a)
    exact ⟨by simp [flat, l]; omega, fun o q => Prod.ext (Prod.ext q.1 (Prod.ext q.2.1 q.2.2.1)) (l ▸ (at_vs (ρ := ρ) q.2.2.2).1)⟩) C
  have y := at_lays (ρ := ρ) _ _ (fun u a => (t2 u a).1) E
  have z := (uni (n := S.d * 9 + 2) (val := fun o => VR ρ (o, (List.range S.d).map fun j => rwAt (o + 2 + j * 9))) (r := (·.2.1)) _ _ (fun u a => by
    have l := (t2 u a).2.2 (List.all_eq_true.1 n u a)
    refine ⟨by simp [rowW, l], fun o q => ?_⟩
    have := (uni (f := rowW) (n := 9) (val := fun o => Rw.val ρ (rwAt o)) (r := id) u.2.1.2 (o + 2) (fun r v => ⟨rfl, fun o ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, _⟩ =>
      Prod.ext (Prod.ext q0 (Prod.ext q1 q2)) (Prod.ext (Prod.ext q3 q4) (.trans (by rw [id, ← q5, ← q6, ← q7, ← q8]; rfl) (bits16 _ ((t2 u a).2.1 r v))))⟩) q.2.2).1
    rw [l, List.map_id] at this
    exact Prod.ext (Prod.ext (by simp [VR, ρ, q.1]) (by simp [VR, ρ, q.2.1])) (List.map_map.trans this)) A).1
  have lk : g.fors.length = S.k := by simpa using congrArg List.length s2
  have lt : (trace S c m g).length = S.hs.length := by simpa using congrArg List.length (t1.trans s3)
  simp only [D.l, List.length_append, List.length_cons, List.length_nil, List.length_map, f.2, y.2, lk, lt, t1, s3, List.sum_reverse, Nat.mul_one, List.map_id, Nat.reduceAdd] at f y z
  have v : Van ρ (named S) := full S hv _ _ (vars S) g.lays g ?_ (by rwa [ek, em]) (by rwa [em]) (by rw [em]; exact y.1) ?_
  · exact ⟨fun _ a => have ⟨x, p, q⟩ := List.mem_map.1 a; q ▸ v x p, by rw [← ek, ← em]; rfl⟩
  · cases g; simp only [vars, List.map_map, Sig.mk.injEq, and_true]
    exact ⟨(D.ext p0 p1 p2 p3).symm, (D.ext r0 r1 r2 r3).symm, f.1.symm⟩
  · rw [em]; refine .trans ?_ z
    simp only [vars, List.map_map, Nat.add_assoc]; rfl
end WordSigSet
#print axioms WordSigSet.verify_met
