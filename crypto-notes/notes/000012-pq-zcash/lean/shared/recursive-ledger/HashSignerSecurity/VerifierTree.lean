import HashSignerSecurity.QuantumForgeryBound
import HashSignerSecurity.Descent
/-! The verifier is a decision tree over its calls; they are few and each fits one chunk. -/
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs
open ChainSigSet (kL ad)
open WordSigSet (L Lay Sig lo flat pair keyI msgI one tg digit sumOk ends run draw adW adF stepI secI digit3)
variable {c : Cf} {S : WordSigSet.Set}
local notation "κ" h:max => fun l => Prod.fst (h l : Out)
theorem cmp_climb {adr} : ∀ ss bs j w, Cmp (fun h => climbC c (κ h) adr j w bs ss) fun h => climb c (κ h) adr j w bs ss
  | [], [], _, w | [], _ :: _, _, w | _ :: _, [], _, w => .pure w
  | s :: ss, b :: bs, j, w => (Cmp.one w).bind fun y : Out => cmp_climb (adr := adr) ss bs (j + 1) (pair (kL c) (adr (j + 1) bs) b (lo y.1) s)
theorem cmp_run {l b t} : ∀ p u, Cmp (fun h => runC c (κ h) l b t p u) fun h => run (step c (κ h) l b · · t) p u
  | 0, u => .pure u
  | p + 1, u => (Cmp.one (stepI c l b p t u)).bind fun y : Out => cmp_run (l := l) (b := b) (t := t) p (lo y.1)
theorem cmp_trees {a ib} : ∀ l i fb, Cmp (fun h => treesC c (κ h) a ib i fb l) fun h => trees c (κ h) a ib i fb l
  | [], _, _ => .pure []
  | t :: l, i, fb => ((cmp_climb ..).bind fun x => (cmp_trees l ..).bind fun y => .pure (x.drop 2 :: y)).of fun _ => ⟨by rw [List.append_nil]; rfl, rfl⟩
attribute [local irreducible] sumOk in
theorem cmp_walk {v d} : ∀ ys bs x, Cmp (fun h => walkC c (κ h) v d ys bs x) fun h => walk c (κ h) v d ys bs x
  | [], _, x => (Cmp.one x).bind fun y : Out => .pure (some y.1)
  | y :: r, bs, x => ((Cmp.one (msgI (kL c) r.length bs x y.ctr)).bind fun m : Out => let m := WordSigSet.slack v d (WordSigSet.cut v m.1)
      (Cmp.list (fun u : L K × ℕ => cmp_run (c := c) (l := r.length) (b := bs) (t := tg u.2) (digit m u.2) u.1) y.vs.zipIdx).bind fun e => (Cmp.one (one (kL c) r.length bs e)).bind fun o : Out =>
      (cmp_climb (c := c) (adr := adW c r.length) y.path bs 0 ((kL c).n 0 bs :: ad (kL c) 2 r.length 1 :: (flat [lo o.1] ++ (flat e).drop 117))).bind fun w =>
      (cmp_walk (v := v) (d := d) r (bs.drop y.path.length) w).bind fun z => .pure (if sumOk d m then z else none)).of fun _ => ⟨by rw [List.append_nil]; rfl, rfl⟩
/-- one tree asks the calls and gives the verdict for every key -/
theorem cmp_verify (m g) : Cmp (fun h => calls c S (fun _ => h) m g) fun h => (verify c S (fun _ => h) · m g) :=
  ((Cmp.one (digI m g.r)).bind fun y : Out => let u := draw S y; (cmp_trees (c := c) (a := S.a) (ib := u.1) g.fors 0 u.2).bind fun t => (Cmp.one (keyI (kL c) u.1 0 (t.take 13))).bind fun a : Out =>
    (Cmp.one (keyI (kL c) u.1 1 (t.drop 13))).bind fun b : Out => (cmp_walk (c := c) (v := S.v) (d := S.d) g.lays u.1 (0 :: 0 :: flat [lo a.1, lo b.1])).bind fun z =>
    .pure fun ak => g.shape S && g.ctrs.all (· &&& 0xffffffff == 0) && zero S y && z == some ak).of fun _ => ⟨by rw [List.append_nil]; rfl, rfl⟩
/-- the verdict reads O at the calls only -/
theorem verify_local {O O' ak m g} (h : ∀ l ∈ calls c S O m g, O' g.p l = O g.p l) : verify c S O' ak m g = verify c S O ak m g := by
  obtain ⟨t, a⟩ := cmp_verify (c := c) (S := S) m g
  have : ∀ t : Tree (List K) Out (Dg → Bool), (∀ l ∈ t.tr (O g.p), O' g.p l = O g.p l) → t.val (O' g.p) = t.val (O g.p) := fun t => by
    induction t with
    | ret => exact fun _ => rfl
    | ask x k ih => intro h; rw [Tree.val, h x (.head _)]; exact ih _ fun l m => h l (.tail _ m)
  exact congrFun ((a _).2.symm.trans ((this t ((a _).1 ▸ h)).trans (a _).2)) ak
variable {k : List K → Dg}
theorem climb_sz {adr n} (h : 8 ≤ n) : ∀ ss bs j w, List.length w ≤ n → (∀ l ∈ climbC c k adr j w bs ss, l.length ≤ n) ∧ (climbC c k adr j w bs ss).length ≤ ss.length ∧ (climb c k adr j w bs ss).length ≤ n
  | [], [], _, _, a | [], _ :: _, _, _, a | _ :: _, [], _, _, a => ⟨nofun, Nat.zero_le _, a⟩
  | _ :: ss, _ :: bs, _, _, a => have t := climb_sz h ss bs _ (pair ..) h; ⟨List.forall_mem_cons.2 ⟨a, t.1⟩, Nat.succ_le_succ t.2.1, t.2.2⟩
theorem run_sz {l b t} : ∀ p u, (∀ w ∈ runC c k l b t p u, w.length ≤ 120) ∧ (runC c k l b t p u).length = p
  | 0, _ => ⟨nofun, rfl⟩
  | p + 1, _ => ⟨List.forall_mem_cons.2 ⟨(by decide : 7 ≤ 120), (run_sz p _).1⟩, congrArg (· + 1) (run_sz p _).2⟩
theorem trees_sz {a ib} : ∀ l i fb, (∀ w ∈ treesC c k a ib i fb l, w.length ≤ 8) ∧ (treesC c k a ib i fb l).length ≤ (l.map (·.2.length)).sum ∧ (∀ w ∈ trees c k a ib i fb l, w.length ≤ 6) ∧ (trees c k a ib i fb l).length = l.length
  | [], _, _ => ⟨nofun, Nat.le_refl _, nofun, rfl⟩
  | t :: l, i, fb => by
    have x := climb_sz (c := c) (k := k) (adr := adF c ib i) (Nat.le_refl 8) t.2 (fb.take a) 0 (secI c ib i (fb.take a) t.1) (by decide : 5 ≤ 8); have y := trees_sz (a := a) (ib := ib) l (i + 1) (fb.drop a)
    exact ⟨List.forall_mem_append.2 ⟨x.1, y.1⟩, by simp only [treesC, List.length_append, List.map_cons, List.sum_cons]; omega, List.forall_mem_cons.2 ⟨by simp; omega, y.2.2.1⟩, congrArg (· + 1) y.2.2.2⟩
theorem walk_sz {v d} (h : v ≤ 77) : ∀ ys bs x, ys.all (·.vs.length == v) → List.length x ≤ 120 → (∀ w ∈ walkC c k v d ys bs x, w.length ≤ 120) ∧ (walkC c k v d ys bs x).length ≤ 1 + ys.length * (2 + v * 3) + (ys.map (·.path.length)).sum
  | [], _, _, _, a => ⟨List.forall_mem_cons.2 ⟨a, nofun⟩, by simp [walkC]⟩
  | y :: r, bs, x, s, a => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at s
    simp only [walkC, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, List.length_cons, List.length_append, List.map_cons, List.sum_cons, List.length_flatMap, fun t => (run_sz (c := c) (k := k) (l := r.length) (b := bs) (t := t) · · |>.2)]
    generalize msg c k v d r.length bs x y.ctr = m
    have p := climb_sz (c := c) (k := k) (adr := adW c r.length) (by decide : 8 ≤ 120) y.path bs 0 (two c k r.length bs (ends (step c k r.length bs) m y.vs)) (by simp [two, flat_len, ends]; omega)
    have q := walk_sz (d := d) h r (bs.drop y.path.length) _ s.2 p.2.2
    have := List.sum_le_card_nsmul (y.vs.zipIdx.map fun u => digit m u.2) 3 (List.forall_mem_map.2 fun _ _ => digit3 ..)
    simp only [List.length_map, List.length_zipIdx, s.1, smul_eq_mul] at this
    exact ⟨⟨by simp [msgI]; omega, fun _ _ => (run_sz _ _).1, by simp [one]; omega, p.1, q.1⟩, by rw [Nat.succ_mul]; omega⟩
variable (S) in
def nVf : ℕ := 4 + S.k * S.a + S.hs.length * (2 + S.v * 3) + S.hs.sum
theorem calls_sz (F : Fit S) {O m} {g : Sig K} (s : g.shape S) : (∀ w ∈ calls c S O m g, w.length ≤ 120) ∧ (calls c S O m g).length ≤ nVf S := by
  simp only [Sig.shape, Bool.and_eq_true, beq_iff_eq] at s
  simp only [calls, verC, List.forall_mem_cons, List.forall_mem_append, List.length_cons, List.length_append]
  generalize draw S _ = u; have := F.k
  have t := trees_sz (c := c) (k := (O g.p · |>.1)) (a := S.a) (ib := u.1) g.fors 0 u.2
  have w := walk_sz (c := c) (k := (O g.p · |>.1)) (d := S.d) F.v.2 g.lays u.1 (halves c (O g.p · |>.1) u.1 (trees c (O g.p · |>.1) S.a u.1 0 u.2 g.fors)) s.2 (by decide : 8 ≤ 120)
  have n : g.fors.length = S.k := by simpa using congrArg List.length s.1.1
  have l : g.lays.length = S.hs.length := by simpa using congrArg List.length s.1.2
  have f : ∀ r x, x ⊆ trees c (O g.p · |>.1) S.a u.1 0 u.2 g.fors → x.length ≤ 19 → (keyI (kL c) u.1 r x).length ≤ 120 := fun r x a b => by
    have := List.sum_le_card_nsmul (x.map List.length) 6 (List.forall_mem_map.2 fun _ m => t.2.2.1 _ (a m))
    simp [keyI] at this ⊢; omega
  rw [s.1.1, List.sum_replicate_nat] at t; rw [s.1.2, List.sum_reverse, l] at w
  exact ⟨⟨(by decide : 8 ≤ 120), fun x m => (t.1 x m).trans (by decide), f _ _ (List.take_subset ..) (by simp), f _ _ (List.drop_subset ..) (by simp; omega), w.1⟩, by unfold nVf; omega⟩
end QuantumVerifier
#print axioms QuantumVerifier.verify_local
#print axioms QuantumVerifier.calls_sz
