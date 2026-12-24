import HashSignerSecurity.Blake3Game
/-! The game's signer is correct at every point (B, H): correctness of the concrete signer with the hash abstracted. -/
set_option linter.unusedSimpArgs false
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs
open ChainSigSet (kL ad bitsOf)
open WordSigSet (L Lay Sig Sec sumOk digit ends draw adW adF leafF digit3 run_cval grind_ok shl_low thr_len)
variable {c : Cf} {k : List K → Dg} {z : Sec}
attribute [local irreducible] sumOk
theorem climb_auth' {adr leaf} : ∀ n j bs, n ≤ bs.length → climb c k adr j (node k adr leaf j bs) bs (auth k adr leaf n j bs) = node k adr leaf (j + n) (bs.drop n) ∧ (auth k adr leaf n j bs).length = n
  | 0, _, bs, _ => by cases bs <;> exact ⟨rfl, rfl⟩
  | n + 1, j, b :: bs, h => by
    have := climb_auth' (adr := adr) (leaf := leaf) n (j + 1) bs (by simpa using h)
    rw [auth, climb, List.length_cons, this.2, List.drop_succ_cons, Nat.add_comm n, ← Nat.add_assoc, ← this.1]
    exact ⟨by cases b <;> rfl, rfl⟩
theorem ends_vals' (l bs y) : ends (step c k l bs) y (vals c k z l bs (digit y)) = vals c k z l bs fun _ => 0 :=
  List.ext_getElem (by simp [ends, vals]) fun i _ _ => by simp only [ends, vals, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, run_cval _ _ _ (digit3 ..)]
attribute [local irreducible] WordSigSet.grind ChainSigSet.grind
def topI (c : Cf) (k : List K → Dg) (z : Sec) (hs : List Nat) (x : List K) : List K := (hs.getLast?.map (node k (adW c 0) (leafW c k z 0) · [])).getD x
theorem top_cons' {h r x} {bs : List Bool} (e : (h :: r).sum = bs.length) : topI c k z r (node k (adW c r.length) (leafW c k z r.length) h (bs.drop h)) = topI c k z (h :: r) x := by
  cases r with
  | nil => obtain rfl : h = bs.length := by simpa using e
           simp [topI]
  | cons => simp [topI, List.getLast?_cons]
theorem signL_ok' {v d} (w : ∀ l b, (z.w l b).length = v) : ∀ hs bs x ls, hs.sum = bs.length → signL c k z v d hs bs x = some ls →
    ls.map (·.path.length) = hs ∧ ls.all (·.vs.length == v) ∧ (ls.map (·.ctr)).all (· &&& 0xffffffff == 0) ∧ walk c k v d ls bs x = some (k (topI c k z hs x))
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | h :: r, bs, x, _, f, e => by
    simp only [signL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨t, g, ls, e, rfl⟩ := e
    have g0 := (grind_ok g).2; have g := Bool.and_eq_true_iff.1 (grind_ok g).1; have f1 := f; rw [List.sum_cons] at f1
    obtain ⟨p, q, s, y⟩ := signL_ok' w r _ _ _ (by simp; omega) e
    have n : ls.length = r.length := by rw [← p, List.length_map]
    have a := climb_auth' (c := c) (k := k) (adr := adW c r.length) (leaf := leafW c k z r.length) h 0 bs (by omega)
    have a1 : climb c k (adW c r.length) 0 (two c k r.length bs (vals c k z _ _ fun _ => 0)) bs _ = _ := a.1
    simp only [List.map_cons, List.all_cons, walk, n, a.2, p, q, s, g0, ends_vals', a1, Nat.zero_add, g, y, ite_true, Bool.and_true, true_and, top_cons' (x := x) f]
    simp [vals, w]
theorem signF_ok' {a ib} : ∀ n i fb, n * a ≤ fb.length → trees c k a ib i fb (signF c k z a ib n i fb) = roots c k z a ib n i ∧ (signF c k z a ib n i fb).map (·.2.length) = .replicate n a
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, i, fb, h => by
    rw [Nat.succ_mul] at h
    have t := signF_ok' (a := a) (ib := ib) n (i + 1) (fb.drop a) (by simp; omega)
    have u := climb_auth' (c := c) (k := k) (adr := adF c ib i) (leaf := leafF c z ib i) a 0 (fb.take a) (by simp; omega)
    rw [signF, trees, t.1, List.map_cons, t.2, u.2]
    exact ⟨congrArg (List.drop 2 · :: _) (u.1.trans (by simp)), rfl⟩
theorem sgn_ok {S : WordSigSet.Set} (o : S.Ok) (w : ∀ l b, (z.w l b).length = S.v) {p r y g} (r0 : r.d &&& 0xffffffff == 0) (r1 : zero S y) (h : sgn c k z S p (r, y) = some g) :
    g.p = p ∧ g.r = r ∧ ver c k S (root c k z S) y g := by
  simp only [sgn, Option.map_eq_some_iff] at h
  obtain ⟨ls, e, rfl⟩ := h
  have a := o.ix; have b := o.fb
  have f : ∀ x, k (topI c k z S.hs.reverse x) = root c k z S := fun x => by
    cases e : S.hs with
    | nil => exact (o.ne e).elim
    | cons => simp [topI, root, e]
  obtain ⟨p1, p2, p0, p4⟩ := signL_ok' w _ _ _ _ (by simp [draw, bitsOf]; omega) e
  have u := signF_ok' (c := c) (k := k) (z := z) (a := S.a) (ib := (draw S y).1) S.k 0 (draw S y).2 (by simp [draw, bitsOf]; omega)
  rw [f, ← u.1] at p4
  refine ⟨rfl, rfl, ?_⟩
  simp only [ver, Sig.shape, Sig.ctrs, List.all_cons, Bool.and_eq_true, r0, p0, r1, p2, and_true, beq_iff_eq]
  exact ⟨⟨u.2, p1⟩, p4⟩
theorem sign_ok' {S : WordSigSet.Set} (o : S.Ok) (w : ∀ l b, (z.w l b).length = S.v) {O p R m g} (h : sign c z S O p R m = some g) : verify c S O (key c z S O p) m g := by
  simp only [sign, first, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨t, b, rfl⟩, h⟩ := h
  have b := ChainSigSet.grind_ok (p := fun t => zero S (O p (digI m (tr R t)))) _ _ b
  obtain ⟨e1, e2, e3⟩ := sgn_ok (r := tr R t) (y := O p (digI m (tr R t))) o w (shl_low (t &&& 255)) b h
  rw [verify, e1, e2]; exact e3
/-- in every world a signature that the device returns passes under its key -/
theorem sg_ok {S : WordSigSet.Set} (o : S.Ok) {U} (w : W1 U) {u m g} (h : w.sg c S u m = some g) : verify c S w.H (w.ak c S u) m g :=
  sign_ok' o (fun _ _ => thr_len ..) h
end QuantumVerifier
#print axioms QuantumVerifier.sg_ok
