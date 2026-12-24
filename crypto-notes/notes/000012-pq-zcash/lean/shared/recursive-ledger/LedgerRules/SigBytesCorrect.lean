import LedgerRules.SigBytesPairs
/-! The signer is correct: its signatures verify and are windowed. -/
set_option linter.unusedSimpArgs false
namespace ChainSigSet
open TowerField RowChecker Leaf CompiledCircuits
variable {c : Cf} {k : Dg} {z : Sec}
attribute [local irreducible] sumOk
theorem climb_step (adr j x b bs s ss) : climb (kL c) k adr j x (b :: bs) (s :: ss) = climb (kL c) k adr (j + 1) (kh (kL c) k (nodeI adr j x b bs s)) bs ss := by
  cases b <;> rfl
theorem climb_auth {adr leaf} : ∀ n j bs, n ≤ bs.length → climb (kL c) k adr j (node c k adr leaf j bs) bs (auth c k adr leaf n j bs) = node c k adr leaf (j + n) (bs.drop n) ∧ (auth c k adr leaf n j bs).length = n
  | 0, _, bs, _ => by cases bs <;> exact ⟨rfl, rfl⟩
  | n + 1, j, b :: bs, h => by
    have := climb_auth (adr := adr) (leaf := leaf) n (j + 1) bs (by simpa using h)
    rw [auth, climb_step, List.length_cons, this.2, List.drop_succ_cons, Nat.add_comm n, ← Nat.add_assoc, ← this.1]
    exact ⟨by cases b <;> rfl, rfl⟩
theorem digit3 (y i) : digit y i ≤ 3 := by unfold digit; cases y.1.getLsbD i <;> cases y.2.getLsbD i <;> decide
theorem run_cval (g x) : ∀ a ≤ 3, run g a (cval g x a) = cval g x 0
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
theorem ends_vals (l bs y) : ends (step (kL c) k l bs) y (vals c k z l bs (digit y)) = vals c k z l bs fun _ => 0 :=
  List.ext_getElem (by simp [ends, vals]) fun i _ _ => by simp only [ends, vals, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, run_cval _ _ _ (digit3 ..)]
theorem grind_ok {p t} : ∀ n i, grind p n i = some t → p t
  | n + 1, i, h => by rw [grind] at h; split at h; cases h; assumption; exact grind_ok n _ h
/-- the top node for heights hs (bottom first); x if there is no layer -/
def top (c : Cf) (k : Dg) (z : Sec) (hs : List Nat) (x : Dg) : Dg := (hs.getLast?.map (node c k (adW c 0) (leafW c k z 0) · [])).getD x
theorem top_cons {h r x} {bs : List Bool} (e : (h :: r).sum = bs.length) : top c k z r (node c k (adW c r.length) (leafW c k z r.length) h (bs.drop h)) = top c k z (h :: r) x := by
  cases r with
  | nil => obtain rfl : h = bs.length := by simpa using e
           simp [top]
  | cons => simp [top, List.getLast?_cons]
theorem signL_ok {d} (w : ∀ l b, (z.w l b).length = 64) : ∀ hs bs x ls, hs.sum = bs.length → signL c k z d hs bs x = some ls →
    ls.map (·.path.length) = hs ∧ ls.all (·.vs.length == 64) ∧ (fwd d c k ls bs x).all (·.2.2) ∧ walk c k d ls bs x = some (top c k z hs x)
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | h :: r, bs, x, _, f, e => by
    simp only [signL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨t, g, ls, e, rfl⟩ := e
    have g := Bool.and_eq_true_iff.1 (grind_ok _ _ g); have f1 := f; rw [List.sum_cons] at f1
    obtain ⟨p, q, u, v⟩ := signL_ok w r _ _ _ (by simp; omega) e
    have n : ls.length = r.length := by rw [← p, List.length_map]
    have a := climb_auth (c := c) (k := k) (adr := adW c r.length) (leaf := leafW c k z r.length) h 0 bs (by omega)
    have a1 : up (kL c) k r.length _ (vals c k z _ _ fun _ => 0) _ = _ := a.1
    simp only [List.map_cons, List.all_cons, fwd, walk, n, a.2, p, q, ends_vals, a1, Nat.zero_add, g, u, v, ite_true, Bool.and_true, true_and, top_cons (x := x) f]
    simp [vals, w]
theorem signF_ok {a ib} : ∀ n i fb, n * a ≤ fb.length → trees (kL c) k a ((kL c).n 0 ib) i fb (signF c k z a ib n i fb) = roots c k z a ib n i ∧ (signF c k z a ib n i fb).map (·.2.length) = .replicate n a
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, i, fb, h => by
    rw [Nat.succ_mul] at h
    have t := signF_ok (a := a) (ib := ib) n (i + 1) (fb.drop a) (by simp; omega)
    have u := climb_auth (c := c) (k := k) (adr := adF c ib i) (leaf := leafF c k z ib i) a 0 (fb.take a) (by simp; omega)
    rw [signF, trees, t.1, List.map_cons, t.2, u.2]
    exact ⟨congrArg (lo · :: _) (u.1.trans (by simp)), rfl⟩
structure Set.Ok (S : Set) : Prop where
  ne : S.hs ≠ []
  ix : S.hs.sum ≤ 64
  fb : S.k * S.a ≤ 192
theorem draw_fits {S : Set} (o : S.Ok) (h x) : S.hs.reverse.sum = (draw S h).1.length ∧ S.k * S.a ≤ (draw S h).2.length ∧ top c k z S.hs.reverse x = root c k z S := by
  have a := o.ix; have b := o.fb
  refine ⟨by simp [draw, bitsOf]; omega, by simpa [draw, bitsOf] using b, ?_⟩
  cases e : S.hs with
  | nil => exact (o.ne e).elim
  | cons => simp [top, root, e]
theorem sign_ok {S : Set} (o : S.Ok) (w : ∀ l b, (z.w l b).length = 64) {ak m p r g} (a : ak = root c (key (kL c) S p) z S) (h : sign c z S ak m p r = some g) : verify c S ak m g ∧ windowed S c ak m g := by
  simp only [sign, Option.map_eq_some_iff] at h
  obtain ⟨ls, e, rfl⟩ := h
  have f := draw_fits (c := c) (k := key (kL c) S p) (z := z) o (digest (kL c) (key (kL c) S p) ak m r)
  obtain ⟨p1, p2, p3, p4⟩ := signL_ok w _ _ _ _ (f Z).1 e
  have u := signF_ok (c := c) (k := key (kL c) S p) (z := z) (ib := (draw S (digest (kL c) (key (kL c) S p) ak m r)).1) _ 0 _ (f Z).2.1
  rw [(f _).2.2, ← a, ← u.1] at p4; rw [← u.1] at p3
  refine ⟨?_, p3⟩
  simp only [verify, Sig.shape, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨u.2, p1⟩, p2⟩, p4⟩
/-- the device's signature passes under the key of its seed -/
theorem signOf_ok {S : Set} (o : S.Ok) {m seed path opt g} (h : signOf c S m seed path opt = some g) : verify c S (keyOf c S seed path) m g ∧ windowed S c (keyOf c S seed path) m g :=
  sign_ok o (fun _ _ => by simp [secOf, xof, four, List.range, List.range.loop]) rfl h
end ChainSigSet
#print axioms ChainSigSet.signOf_ok
