import LedgerRules.SigBytesLayerComplete
import LedgerRules.SigBytesSound
/-! The circuit of SC is complete: a valid, windowed signature fills the row. -/
set_option linter.unusedSimpArgs false
namespace ChainSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
variable {ρ : Env}
attribute [local irreducible] sumOk
def VY (ρ : Env) (y : Lay Tm) : Lay K := ⟨y.ctr.v ρ, y.vs.map (VL ρ), y.path.map (VL ρ)⟩
theorem fwd_shape {d c k} : ∀ zs bs x, zs.all (·.vs.length == 64) → (fwd d c k zs bs x).map (·.1.path.length) = zs.map (·.path.length) ∧
    ∀ u ∈ fwd d c k zs bs x, u.1.vs.length = 64 ∧ (∀ r ∈ u.2.1, r.2.2 < 16) ∧ (u.2.2 → u.2.1.length = d)
  | [], _, _, _ => ⟨rfl, nofun⟩
  | z :: r, bs, x, a => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at a
    simp only [fwd, List.map_cons, List.forall_mem_cons, (fwd_shape r _ _ a.2).1, true_and]
    refine ⟨⟨by simp [ends, a.1], plan_lt _ _ _, fun w => ?_⟩, (fwd_shape r _ _ a.2).2⟩
    exact (Nat.zero_add _).symm.trans (plan_ok (e := ends _ _ z.vs) z.vs 0 0 (by omega) (a.1 ▸ w) fun t v q => by simp [ends, List.getD_eq_getElem?_getD, q]; rfl).2.1
theorem walk_full {k d rt} : ∀ (zs : List (Lay K)) ys w bs x, zs.all (·.vs.length == 64) → ∀ t, t = fwd d ρ.c (V4 ρ k) zs (bs.map (VB ρ)) (V4 ρ x) →
    t.all (·.2.2) → ys.map (VY ρ) = t.map (·.1) → w.map (·.map (Rw.val ρ)) = t.map (·.2.1) →
    walk ρ.c (V4 ρ k) d zs (bs.map (VB ρ)) (V4 ρ x) = some (V4 ρ rt) → Van ρ (walkT k d rt ys w bs x)
  | [], [], _, _, x, _, _, _, _, _, _, h => van_root.2 (Option.some.inj h)
  | [], _ :: _, _, _, _, _, _, rfl, _, h, _, _ | _ :: _, [], _, _, _, _, _, rfl, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, _, rfl, _, _, h, _ => nomatch h
  | z :: zs, y :: ys, l :: w, bs, x, a, _, rfl, b, e, f, h => by
    simp only [fwd, walk, List.all_cons, Bool.and_eq_true, beq_iff_eq, List.map_cons, List.cons.injEq, VY, Lay.mk.injEq, Option.ite_none_right_eq_some] at a b e f h
    have n : ys.length = zs.length := by simpa using (congrArg List.length e.2).trans (by simpa using congrArg List.length (fwd_shape zs _ _ a.2).1)
    have p : y.path.length = z.path.length := by rw [← e.1.2.2, List.length_map]
    simp only [walkT, Van, List.forall_mem_append, n, List.headD_cons, List.tail_cons]
    refine ⟨layer_full (v_step _ _ _) a.1 ?_ ?_ ?_ ?_, walk_full zs ys w _ _ a.2 _ ?_ b.2 e.2 f.2 ?_⟩ <;> simp only [v_msg, v_up, v_key, List.map_drop, e.1.1, e.1.2.1, e.1.2.2, p, h.1, h.2, b.1, f.1]
theorem full (S : Set) (ak m : D Tm) (w : Wit) (zs) (g) (hg : g = (⟨V4 ρ w.p, V4 ρ w.r, w.fors.map (VT ρ), zs⟩ : Sig K))
    (h : verify ρ.c S (V4 ρ ak) (V4 ρ m) g) (n : windowed S ρ.c (V4 ρ ak) (V4 ρ m) g) (e : w.lays.map (VY ρ) = (trace S ρ.c (V4 ρ ak) (V4 ρ m) g).map (·.1))
    (f : w.rw.map (·.map (Rw.val ρ)) = (trace S ρ.c (V4 ρ ak) (V4 ρ m) g).map (·.2.1)) : Van ρ (zeros S ak m w) := by
  subst hg
  simp only [verify, windowed, trace, v_mid, v_draw, Sig.shape, Bool.and_eq_true, beq_iff_eq] at h n e f
  exact walk_full zs _ _ _ _ h.1.2 _ (by rw [v_fors]) n e f (by rw [v_fors]; exact h.2)
/-! Numbering. -/
def At (σ : Nat → K) : Nat → List K → Prop
  | _, [] => True
  | o, a :: l => σ o = a ∧ At σ (o + 1) l
theorem at_app {σ} : ∀ a b o, At σ o (a ++ b) → At σ o a ∧ At σ (o + a.length) b
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: a, b, o, h => have k := at_app a b _ h.2; ⟨⟨h.1, k.1⟩, by simpa [Nat.add_assoc, Nat.add_comm 1] using k.2⟩
theorem at_self : ∀ l p : List K, At ((p ++ l).getD · 0) p.length l
  | [], _ => trivial
  | a :: l, p => ⟨by simp, by simpa using at_self l (p ++ [a])⟩
theorem uni {σ α β} {f : α → List K} {n} {val : Nat → β} {r : α → β} : ∀ (l : List α) o, (∀ x ∈ l, (f x).length = n ∧ ∀ o, At σ o (f x) → val o = r x) → At σ o (l.flatMap f) →
    (List.range l.length).map (fun i => val (o + i * n)) = l.map r ∧ (l.flatMap f).length = l.length * n
  | [], _, _, _ => by simp
  | x :: l, o, a, h => by
    have k := at_app _ _ _ h; have a := List.forall_mem_cons.1 a; have u := uni l _ a.2 k.2
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, ← u.1, List.flatMap_cons, List.length_append, u.2, a.1.1, Nat.succ_mul]
    exact ⟨by rw [Nat.zero_mul, Nat.add_zero, a.1.2 _ k.1]; congr 2; funext i; simp only [Function.comp, Nat.succ_mul]; congr 1; omega, by omega⟩
theorem at_vs {l o} (h : At ρ.v o (flat l)) : (vs o l.length).map (VL ρ) = l ∧ (flat l).length = l.length * 2 := by
  have := uni (f := fun x : L K => [x.1, x.2]) (n := 2) (val := fun o => (ρ.v o, ρ.v (o + 1))) (r := id) l o (fun x _ => ⟨rfl, fun _ k => Prod.ext k.1 k.2.1⟩) h
  refine ⟨?_, this.2⟩
  rw [vs, List.map_map, ← List.map_id l, ← this.1, List.length_map, List.length_range]; congr 1; funext i; rw [Nat.mul_comm i]; rfl
theorem at_lays {β} : ∀ (t : List (Lay K × β)) o, (∀ u ∈ t, u.1.vs.length = 64) → At ρ.v o (t.flatMap fun u => u.1.ctr :: (flat u.1.vs ++ flat u.1.path)) →
    (lays o (t.map (·.1.path.length))).map (VY ρ) = t.map (·.1) ∧ (t.flatMap fun u => u.1.ctr :: (flat u.1.vs ++ flat u.1.path)).length = 129 * t.length + 2 * (t.map (·.1.path.length)).sum
  | [], _, _, _ => ⟨rfl, rfl⟩
  | u :: t, o, a, h => by
    have a := List.forall_mem_cons.1 a; have k := at_app _ _ _ h; have q := at_app _ _ _ k.1.2; have x := at_vs q.1; have y := at_vs q.2
    simp only [List.length_cons, List.length_append, x.2, y.2, a.1] at k x y
    have z := at_lays t (o + 129 + 2 * u.1.path.length) a.2 (by rw [show o + 129 + 2 * u.1.path.length = o + (64 * 2 + u.1.path.length * 2 + 1) by omega]; exact k.2)
    simp only [List.map_cons, lays, z, VY, x, List.flatMap_cons, List.length_append, List.length_cons, List.sum_cons, (at_vs q.1).2, (at_vs q.2).2, a.1]
    exact ⟨by rw [show o + 129 = o + 1 + 64 * 2 by omega, y.1]; exact congrArg (Lay.mk · _ _ :: _) k.1.1, by omega⟩
theorem bits16 : ∀ n < 16, ofBits [bitK (n.testBit 0) = 1, bitK (n.testBit 1) = 1, bitK (n.testBit 2) = 1, bitK (n.testBit 3) = 1] = n := by decide
/-- a valid signature whose digests are windowed gives variables that meet the row -/
theorem verify_met (S : Set) {c : Cf} {k m : Dg} {g} (h : verify c S k m g) (n : windowed S c k m g) : (stm S).Met c (k.l ++ m.l) ((varsOf S c k m g).getD · 0) := by
  have A : At ((varsOf S c k m g).getD · 0) 0 (varsOf S c k m g) := at_self _ []
  generalize ((varsOf S c k m g).getD · 0) = σ at A
  let ρ : Env := ⟨σ, c, fun _ _ => []⟩
  have sh : g.shape S := by simp only [verify, Bool.and_eq_true] at h; exact h.1
  simp only [Sig.shape, Bool.and_eq_true, beq_iff_eq] at sh
  obtain ⟨⟨s2, s3⟩, s4⟩ := sh
  obtain ⟨t1, t2⟩ : (trace S c k m g).map (·.1.path.length) = _ ∧ ∀ u ∈ trace S c k m g, _ := fwd_shape _ _ _ s4
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, p0, p1, p2, p3, r0, r1, r2, r3, -⟩, A⟩ := at_app _ _ _ A
  obtain ⟨C, A⟩ := at_app _ _ _ A
  obtain ⟨E, A⟩ := at_app _ _ _ A
  have ek : V4 ρ ⟨vr 0, vr 1, vr 2, vr 3⟩ = k := D.ext a0 a1 a2 a3
  have em : V4 ρ ⟨vr 4, vr 5, vr 6, vr 7⟩ = m := D.ext a4 a5 a6 a7
  have f := uni (n := 2 * S.a + 2) (val := fun u => VT ρ ((vr u, vr (u + 1)), vs (u + 2) S.a)) (r := id) g.fors _ (fun x a => by
    have l : x.2.length = S.a := List.eq_of_mem_replicate (s2 ▸ List.mem_map_of_mem a)
    exact ⟨by simp [flat, l]; omega, fun o q => Prod.ext (Prod.ext q.1 q.2.1) (l ▸ (at_vs (ρ := ρ) q.2.2).1)⟩) C
  have y := at_lays (ρ := ρ) _ _ (fun u a => (t2 u a).1) E
  have z := (uni (n := S.d * 7) (val := fun o => (List.range S.d).map fun j => Rw.val ρ ⟨(vr (o + j * 7), vr (o + j * 7 + 1)), vr (o + j * 7 + 2), o + j * 7 + 3⟩) (r := (·.2.1)) _ _ (fun u a => by
    have l := (t2 u a).2.2 (List.all_eq_true.1 n u a)
    refine ⟨by simp [rowW, l], fun o q => ?_⟩
    have := (uni (f := rowW) (n := 7) (val := fun o => Rw.val ρ ⟨(vr o, vr (o + 1)), vr (o + 2), o + 3⟩) (r := id) u.2.1 o (fun r v => ⟨rfl, fun o ⟨q0, q1, q2, q3, q4, q5, q6, _⟩ =>
      Prod.ext (Prod.ext q0 q1) (Prod.ext q2 (.trans (by rw [id, ← q3, ← q4, ← q5, ← q6]; rfl) (bits16 _ ((t2 u a).2.1 r v))))⟩) q).1
    rwa [l, List.map_id] at this) A).1
  have lk : g.fors.length = S.k := by simpa using congrArg List.length s2
  have lt : (trace S c k m g).length = S.hs.length := by simpa using congrArg List.length (t1.trans s3)
  simp only [D.l, List.length_append, List.length_cons, List.length_nil, List.length_map, f.2, y.2, lk, lt, t1, s3, List.sum_reverse, Nat.mul_one, List.map_id, Nat.reduceAdd] at f y z
  have v : Van ρ (named S) := full S _ _ (vars S) g.lays g ?_ (by rwa [ek, em]) (by rwa [ek, em]) (by rw [ek, em]; exact y.1) ?_
  · exact ⟨fun _ a => have ⟨x, p, q⟩ := List.mem_map.1 a; q ▸ v x p, by rw [← ek, ← em]; rfl⟩
  · cases g; simp only [vars, List.map_map, Sig.mk.injEq, and_true]
    exact ⟨(D.ext p0 p1 p2 p3).symm, (D.ext r0 r1 r2 r3).symm, f.1.symm⟩
  · rw [ek, em]; refine .trans ?_ z
    simp only [vars, List.map_map]; congr 1; funext l; simp only [Function.comp, List.map_map]; congr 1; funext j
    simp only [Function.comp, Nat.mul_add 7, Nat.mul_comm 7, Nat.mul_comm S.d l, Nat.mul_assoc, Nat.add_assoc]
end ChainSigSet
#print axioms ChainSigSet.verify_met
