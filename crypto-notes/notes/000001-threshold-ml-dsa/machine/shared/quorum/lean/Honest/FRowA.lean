import Honest.FPhDef
/-! The rows of message 3 give the keys. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

theorem ra_len (l : List Place) (g : Place → Nat → FP) : (l.flatMap fun k => tab 10 (g k)).length = 10 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp only [tab, List.length_map, List.length_range]; omega
theorem ra_skip (A B : List FP) {n m : Nat} (h : n = A.length + m) : (A ++ B).getD n 0 = B.getD m 0 := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
theorem ra_tab (g : Nat → FP) (B : List FP) {e : Nat} (he : e < 10) : (tab 10 g ++ B).getD e 0 = g e := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [tab, List.length_map, List.length_range]; exact he)]
  simp only [tab, List.getElem?_map, List.getElem?_range he, Option.map_some, Option.getD_some]
theorem ra_get (g : Place → Nat → FP) (B : List FP) {e : Nat} (he : e < 10) {k : Place} : ∀ (l : List Place) (v : Nat), l[v]? = some k →
    ((l.flatMap fun k => tab 10 (g k)) ++ B).getD (10 * v + e) 0 = g k e
  | [], _, h => by simp at h
  | a :: l, 0, h => by
    obtain rfl : a = k := Option.some.inj h
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_zero, Nat.zero_add]; exact ra_tab _ _ he
  | a :: l, v + 1, h => by
    rw [List.flatMap_cons, List.append_assoc, ra_skip _ _ (m := 10 * v + e) (by simp only [tab, List.length_map, List.length_range]; omega)]
    exact ra_get g B he l v h
theorem ra_part (G : E2E.PartySlot) (z : Sec) (p j : Nat) (y : FP) : partAt G z p j y =
    [y] ++ ((G.peers.flatMap fun l => tab 10 fun e => farAt z p l (20 * j + e) * y + farAt z p l (20 * j + 10 + e)) ++
    ((tab 10 fun e => curve G z p G.f (20 * j + e) G.i * y + curve G z p (2 * G.f) (20 * j + 10 + e) G.i) ++
    (rests G z p G.f (20 * j) ++ (rests G z p (2 * G.f) (20 * j + 10) ++ [])))) := by
  simp only [partAt, List.cons_append, List.append_assoc, List.nil_append, List.append_nil]
theorem ra_rests (G : E2E.PartySlot) (z : Sec) (p d n : Nat) : (rests G z p d n).length = 10 * (G.peers.length - d) := by
  unfold rests; rw [ra_len, List.length_drop]
theorem ra_ten (g : Nat → FP) : (tab 10 g).length = 10 := by simp only [tab, List.length_map, List.length_range]
theorem ra_nodup {R : Par} (hR : R.Ok) : R.S.Nodup := hR.S_sorted.imp fun h e => by subst e; exact Nat.lt_irrefl _ h
theorem ra_peers {R : Par} (hR : R.Ok) {i : Place} (hi : i ∈ R.S) : (R.partySlot i).peers.length = R.S.length - 1 := by
  have : (R.partySlot i).peers.length + 1 = R.S.length := by
    first
      | exact length_filter_ne (ra_nodup hR) hi
      | exact (congrArg (·.length + 1) (List.filter_congr fun x _ => decide_eq_decide.2 Iff.rfl)).trans (length_filter_ne (ra_nodup hR) hi)
  omega
theorem part_len {R : Par} (hR : R.Ok) {i : Place} (hi : i ∈ R.S) (z : Sec) (p j : Nat) (y : FP) : (partAt (R.partySlot i) z p j y).length = partLen R := by
  rw [ra_part]
  simp only [List.length_append, ra_len, ra_rests, ra_ten, ra_peers hR hi, List.length_nil, List.length_singleton]
  show _ + (_ + (_ + (10 * (_ - R.f) + (10 * (_ - 2 * R.f) + 0)))) = 11 + 10 * (R.S.length - 1 + (R.S.length - 1 - R.f) + (R.S.length - 1 - 2 * R.f))
  omega
/-- The curve through (0, u) and the values at l. -/
theorem ra_through {l : List Place} (hl : Distinct ptP l) (u : FP) (v : Place → FP) :
    IsPoly (l.length + 1) (through l u v) ∧ through l u v 0 = u ∧ ∀ k ∈ l, through l u v (ptP k) = v k := by
  have D : Distinct ptO (none :: l.map some) := by
    unfold Distinct
    rw [List.map_cons, List.map_map, List.nodup_cons]
    refine ⟨fun h => ?_, hl⟩
    obtain ⟨k, -, e⟩ := List.mem_map.1 h
    exact placePt_ne (by decide) k e
  refine ⟨?_, interp_pt D _ (j := none) List.mem_cons_self,
    fun k hk => interp_pt D _ (j := some k) (List.mem_cons_of_mem _ (List.mem_map_of_mem hk))⟩
  have := interp_isPoly (pt := ptO) D.nodup (fun k : Option Place => k.elim u v)
  rw [List.length_cons, List.length_map] at this
  exact this
theorem ra_curve {G : E2E.PartySlot} (hG : Distinct ptP G.peers) (z : Sec) (p d n : Nat) (X : List Place) :
    Fit ptP d X (curve G z p d n) (xiAt z p n) ∧ ∀ k u, G.peers[u]? = some k → u < d → curve G z p d n k = ownAt z p k n := by
  obtain ⟨a, b, c⟩ := ra_through (hG.take d) (xiAt z p n) (ownAt z p · n)
  refine ⟨⟨_, a.mono (by rw [List.length_take]; omega), fun _ _ => rfl, b⟩, fun k u h hu => c k ?_⟩
  exact List.mem_iff_getElem?.2 ⟨u, by rw [List.getElem?_take_of_lt hu, h]⟩
/-- A correction, or nothing at a seeded place. -/
theorem ra_rest {G : E2E.PartySlot} (hG : Distinct ptP G.peers) (z : Sec) (p d n : Nat) (B : List FP) {k : Place} {u e : Nat} (he : e < 10)
    (h : G.peers[u]? = some k) : (if d ≤ u then (rests G z p d n ++ B).getD (10 * (u - d) + e) 0 else 0) =
      curve G z p d (n + e) k - ownAt z p k (n + e) := by
  by_cases c : d ≤ u
  · rw [if_pos c]
    exact ra_get (fun k e => curve G z p d (n + e) k - ownAt z p k (n + e)) B he _ _ (by rw [List.getElem?_drop, ← h]; congr 1; omega)
  · rw [if_neg c, (ra_curve hG z p d (n + e) []).2 k u h (by omega)]; grind
theorem ra_idx {l : List Place} {k : Place} (h : k ∈ l) : l[l.idxOf k]? = some k := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]
/-- The parts j of X, on shares xs of b, give b ka_j + kz_j for each owner l in X. -/
theorem row_zero {R : Par} (hR : R.Ok) {z : Place → Sec} {p j : Nat} (hp : p < 32) (hj : j < 3)
    (pairs : ∀ i ∈ R.S, ∀ l ∈ R.S, l ≠ i → ∀ p n, p < 32 → n < 60 → ownAt (z i) p l n = farAt (z l) p i n)
    {X : List Place} (hX : X.Nodup ∧ X ⊆ R.S ∧ 2 * R.f < X.length) {xs : Place → FP} {b : FP} (fit : Fit ptP R.f R.S xs b)
    {π : Place → List FP} (hπ : ∀ i ∈ X, π i = partAt (R.partySlot i) (z i) p j (xs i)) {l : Place} (hl : l ∈ X) {e : Nat} (he : e < 10) :
    interp ptP X (pointAt R π l e) 0 = b * xiAt (z l) p (20 * j + e) + xiAt (z l) p (20 * j + 10 + e) := by
  have dS : Distinct ptP R.S := placePt_distinct (by decide) (ra_nodup hR) (Or.inl hR.S_old)
  have dG : Distinct ptP (R.partySlot l).peers := dS.filter _
  have lS := hX.2.1 hl
  have gl := ra_peers hR lS
  have F := (((fit.subset hX.2.1).mul (ra_curve dG (z l) p R.f (20 * j + e) X).1).mono (d' := 2 * R.f) (by omega)).add
    (ra_curve dG (z l) p (2 * R.f) (20 * j + 10 + e) X).1
  refine ((F.congr fun i hi => ?_).eq_interp (dS.subset hX.1 hX.2.1) hX.2.2).symm
  have iS := hX.2.1 hi
  unfold pointAt
  dsimp only
  by_cases c : i = l
  · subst c
    rw [if_pos rfl, hπ i hi, ra_part, ra_skip _ _ (m := 10 * (R.S.length - 1) + e) (by rw [List.length_singleton]; omega),
      ra_skip _ _ (m := e) (by rw [ra_len, gl]), ra_tab _ _ he]
    show curve (R.partySlot i) (z i) p R.f _ i * _ + curve (R.partySlot i) (z i) p (2 * R.f) _ i = _
    grind
  · have m1 : l ∈ others R i := List.mem_filter.2 ⟨lS, decide_eq_true fun h => c h.symm⟩
    have m2 : i ∈ others R l := List.mem_filter.2 ⟨iS, decide_eq_true c⟩
    have t1 : (π i).getD (1 + 10 * (others R i).idxOf l + e) 0 =
        farAt (z i) p l (20 * j + e) * xs i + farAt (z i) p l (20 * j + 10 + e) := by
      rw [hπ i hi, ra_part, ra_skip _ _ (m := 10 * (others R i).idxOf l + e) (by rw [List.length_singleton]; omega)]
      exact ra_get (fun l e => farAt (z i) p l (20 * j + e) * xs i + farAt (z i) p l (20 * j + 10 + e)) _ he _ _ (ra_idx m1)
    have t0 : (π i).headD 0 = xs i := by rw [hπ i hi, ra_part]; rfl
    have s : ∀ m, (π l).getD (11 + 10 * (R.S.length - 1) + m) 0 =
        (rests (R.partySlot l) (z l) p R.f (20 * j) ++ (rests (R.partySlot l) (z l) p (2 * R.f) (20 * j + 10) ++ [])).getD m 0 := fun m => by
      rw [hπ l hl, ra_part, ra_skip _ _ (m := 10 * (R.S.length - 1) + (10 + m)) (by rw [List.length_singleton]; omega),
        ra_skip _ _ (m := 10 + m) (by rw [ra_len, gl]), ra_skip _ _ (m := m) (by rw [ra_ten])]
      rfl
    have a1 := ra_rest dG (z l) p R.f (20 * j) (rests (R.partySlot l) (z l) p (2 * R.f) (20 * j + 10) ++ []) he (ra_idx m2)
    have a2 := ra_rest dG (z l) p (2 * R.f) (20 * j + 10) [] he (ra_idx m2)
    rw [← s, ← Nat.add_assoc] at a1
    rw [← ra_skip (rests (R.partySlot l) (z l) p R.f (20 * j)) _ rfl, ← s, ra_rests, gl, ← Nat.add_assoc, ← Nat.add_assoc] at a2
    rw [if_neg c, t1, t0]
    refine (congr (congrArg _ (congrArg _ (congrArg (· * xs i) a1))) a2).trans ?_
    rw [pairs l lS i iS c p _ hp (by omega), pairs l lS i iS c p _ hp (by omega)]
    grind
end
end Threshold.Moulin.Hon
