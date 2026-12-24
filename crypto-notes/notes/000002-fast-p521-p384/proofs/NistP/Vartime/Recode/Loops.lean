import NistP.Vartime.Recode.Facts
/-!
# The recoder as functions on arrays, and what it returns

The functions follow the method, turn by turn.
-/
namespace NistP.Vartime.Recode
open Isa NistP.Shell

variable {c : SlotParams} {k : ℕ → W} {widths signs : W} {t u i o : ℕ} {p n v : W} {done l A B S : List PosStep} {m m' x : ℕ → W}

def put (f : ℕ → W) (i : ℕ) (v : W) : ℕ → W := fun j => if j = i then v else f j

theorem Begun.congr {o' : ℕ} (h : Begun m o l) (e : ∀ j ≤ l.length, m' (o' + j) = m (o + j)) : Begun m' o' l :=
  ⟨(e 0 (Nat.zero_le _)).trans h.1, fun i hi => by rw [Nat.add_assoc, e _ (by omega), ← Nat.add_assoc]; exact h.2 i hi⟩

theorem Listed.congr {o' : ℕ} (h : Listed m o l) (e : ∀ j ≤ l.length + 1, m' (o' + j) = m (o + j)) : Listed m' o' l :=
  ⟨h.1.congr fun j hj => e j (by omega), by rw [Nat.add_assoc, e _ (by omega), ← Nat.add_assoc]; exact h.2⟩

theorem Begun.snoc {s : PosStep} (h : Begun m o l) : Begun (put m (o + (1 + l.length)) (keyed s)) o (l ++ [s]) := by
  refine ⟨(ite_eq_right (by omega)).trans h.1, fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  rw [put, List.getD_eq_getElem?_getD]
  split
  · rw [show i = l.length by omega]; simp
  · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact h.2 i (by omega)

theorem Begun.close (h : Begun m o l) : Listed (put m (o + (1 + l.length)) FAR) o l :=
  ⟨h.congr fun _ _ => ite_eq_right (by omega), ite_eq_left (by omega)⟩

/-! ## Windows -/

/-- A row's part of a turn: position, count, lists, and whether no window began. -/
def rowTurn (c : SlotParams) (x : ℕ → W) (w tag : W) (o : ℕ) (p n : W) (m : ℕ → W) : W × W × (ℕ → W) × Bool :=
  let q := (p >>> 6 &&& .ofNat 64 (c.stride - 1)).toNat
  let v := fetch (x q) (x (q + 1)) p
  let z := lowest (changes v)
  if changes v = 0 then (skip c p, n, m, true)
  else (p + w + z, n + 1, put m (o + (n &&& 127).toNat) (element p z v w (maskOf w) tag), false)

structure Win where
  live : Bool
  (p q n r : W)
  m : ℕ → W

def winTurn (c : SlotParams) (x : ℕ → W) (w w' tag tag' : W) (s : Win) : Win :=
  if s.live = false then s else
  let a := rowTurn c x w tag 0 s.p s.n s.m
  if a.2.2.2 = true ∧ a.1 + s.q = .ofNat 64 (2 * stop c) then { s with live := false, p := a.1 } else
  let b := rowTurn c (fun j => x (c.stride + j)) w' tag' 128 s.q s.r a.2.2.1
  ⟨!decide (b.2.2.2 = true ∧ a.1 + b.1 = .ofNat 64 (2 * stop c)), a.1, b.1, a.2.1, b.2.1, b.2.2.1⟩

/-- The two lists and their lengths, for the rows `t` and `u`; `m` is what the array held before. -/
def windows (c : SlotParams) (k : ℕ → W) (widths signs : W) (t u : ℕ) (m : ℕ → W) : (ℕ → W) × W × W :=
  let s := (winTurn c (fun j => if j < c.stride then doubled c k t j else doubled c k u (j - c.stride)) (widthOf widths t) (widthOf widths u)
    (tagOf signs t) (tagOf signs u))^[126] ⟨true, 0, 0, 1, 1, put (put m 0 0) 128 0⟩
  (put (put s.m (s.n &&& 127).toNat FAR) (128 + (s.r &&& 127).toNat) FAR, s.n - 1, s.r - 1)

theorem Row.short (hc : Ours c) (h : RowSuits c k widths t) (r : Row c k widths signs t i p n done) : done.length ≤ 105 := by
  have := rowSteps_length (signs := signs) hc h
  rw [r.rest, List.length_append] at this
  omega

theorem Row.stay (r : Row c k widths signs t i p n done) (e : p.toNat = stop c) : Row c k widths signs t (i + 1) p n done :=
  ⟨r.le, by omega, r.count, r.rest⟩

theorem rowTurn_ok (hc : Ours c) (h : RowSuits c k widths t) (hx : ∀ j < c.W + 2, x j = doubled c k t j)
    (r : Row c k widths signs t i p n done) (b : Begun m o done) :
    let a := rowTurn c x (widthOf widths t) (tagOf signs t) o p n m
    ∃ done', Row c k widths signs t (i + 1) a.1 a.2.1 done' ∧ Begun a.2.2.1 o done' ∧ (∀ j, j < o ∨ o + 128 ≤ j → a.2.2.1 j = m j) ∧
      (a.2.2.2 = true → a.2.1 = n ∧ a.2.2.1 = m) := by
  obtain ⟨e, le⟩ := r.place hc
  simp only [rowTurn, e, hx _ (show p.toNat / 64 < c.W + 2 by omega), hx _ (show p.toNat / 64 + 1 < c.W + 2 by omega)]
  rw [← bitsAt]
  split
  · exact ⟨done, r.blank hc h ‹_›, b, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨s, e1, e2, e3, -, r'⟩ := r.digit hc h ‹_›
    rw [e1, e2]
    exact ⟨_, r', b.snoc, fun j hj => ite_eq_right (by omega), nofun⟩

def Win.Ok (c : SlotParams) (k : ℕ → W) (widths signs : W) (t u i : ℕ) (s : Win) : Prop :=
  ∃ A B, Row c k widths signs t i s.p s.n A ∧ Row c k widths signs u i s.q s.r B ∧ Begun s.m 0 A ∧ Begun s.m 128 B ∧
    (s.live = false → s.p.toNat = stop c ∧ s.q.toNat = stop c)

theorem winTurn_ok (hc : Ours c) (ht : RowSuits c k widths t) (hu : RowSuits c k widths u) (hx : ∀ j < c.W + 2, x j = doubled c k t j)
    (hy : ∀ j < c.W + 2, x (c.stride + j) = doubled c k u j) {s : Win} (h : s.Ok c k widths signs t u i) :
    (winTurn c x (widthOf widths t) (widthOf widths u) (tagOf signs t) (tagOf signs u) s).Ok c k widths signs t u (i + 1) := by
  obtain ⟨A, B, ra, rb, ba, bb, dead⟩ := h
  rw [winTurn]
  split
  · exact ⟨A, B, ra.stay (dead ‹_›).1, rb.stay (dead ‹_›).2, ba, bb, dead⟩
  obtain ⟨A', ra', ba', fa, blank⟩ := rowTurn_ok hc ht hx ra ba
  dsimp only
  generalize rowTurn c x _ _ 0 s.p s.n s.m = a at *
  split
  · rename_i e
    have st := (both_stopped hc ra'.le rb.le).1 e.2
    exact ⟨A', B, (blank e.1).1 ▸ ra', rb.stay st.2, (blank e.1).2 ▸ ba', bb, fun _ => st⟩
  · obtain ⟨B', rb', bb', fb, -⟩ := rowTurn_ok hc hu hy rb (bb.congr (m' := a.2.2.1) fun j _ => fa _ (by omega))
    have := ra'.short hc ht
    exact ⟨A', B', ra', rb', ba'.congr fun j _ => fb _ (by omega), bb', fun e =>
      (both_stopped hc ra'.le rb'.le).1 (of_decide_eq_true ((Bool.not_eq_false' _).mp e)).2⟩

theorem windows_ok (hc : Ours c) (ht : RowSuits c k widths t) (hu : RowSuits c k widths u) (m : ℕ → W) :
    let r := windows c k widths signs t u m
    Listed r.1 0 (rowSteps c k widths signs t) ∧ Listed r.1 128 (rowSteps c k widths signs u) ∧
      r.2.1.toNat = (rowSteps c k widths signs t).length ∧ r.2.2.toNat = (rowSteps c k widths signs u).length := by
  have st : c.W + 2 ≤ c.stride := by rcases hc with rfl | rfl <;> decide
  have all (i : ℕ) : ((winTurn c (fun j => if j < c.stride then doubled c k t j else doubled c k u (j - c.stride)) (widthOf widths t)
      (widthOf widths u) (tagOf signs t) (tagOf signs u))^[i] ⟨true, 0, 0, 1, 1, put (put m 0 0) 128 0⟩).Ok c k widths signs t u i := by
    induction i with
    | zero => exact ⟨[], [], .start hc, .start hc, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩, nofun⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact winTurn_ok hc ht hu (fun j _ => ite_eq_left (by omega)) (fun j _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]) ih
  obtain ⟨A, B, ra, rb, ba, bb, -⟩ := all 126
  simp only [windows]
  generalize Nat.iterate _ 126 _ = s at *
  obtain ⟨rfl, a1, a2⟩ := ra.finished hc ht (.inr le_rfl)
  obtain ⟨rfl, b1, b2⟩ := rb.finished hc hu (.inr le_rfl)
  have less {n : W} {l : ℕ} (e : n.toNat = 1 + l) : (n - 1).toNat = l := by
    have := n.isLt
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + _) % _ = _; omega
  rw [a1, b1]
  exact ⟨(Nat.zero_add _ ▸ ba.close).congr fun j _ => ite_eq_right (by omega),
    Begun.close (bb.congr fun j _ => ite_eq_right (by omega)), less ra.count, less rb.count⟩

/-! ## Merges -/

structure Mrg where
  (i j k l : W)
  out : ℕ → W

def mergeTurn (room skip : ℕ) (form : W → W) (m : ℕ → W) (top : W) (s : Mrg) (n : ℕ) : Mrg :=
  let get (v : W) := m (v &&& .ofNat 64 (2 * room - 1)).toNat
  let first := (get s.i).ult (get s.j)
  let second := (get s.k).ult (get s.l)
  ⟨s.i - mask first, s.j + 1 + mask first, s.k - 1 - mask second, s.l + mask second,
    put (put s.out (n + skip) (form (if first then get s.i else get s.j))) (top - .ofNat 64 n &&& 255).toNat
      (form (if second then get s.l else get s.k))⟩

/-- The elements of two lists of `a` and `b` elements, from place `skip` on. -/
def merged (room skip : ℕ) (form : W → W) (m : ℕ → W) (a b : W) (out : ℕ → W) : Mrg :=
  (List.range (min 128 ((a + b + 1) >>> 1).toNat)).foldl (mergeTurn room skip form m (a + b - 1 + .ofNat 64 skip))
    ⟨1, .ofNat 64 (room + 1), a, .ofNat 64 room + b, out⟩

theorem merged_ok {room skip : ℕ} {form : W → W} {a b : W} (oA : Ordered A) (oB : Ordered B) (oS : Ordered S) (hp : (A ++ B).Perm S)
    (hA : Listed m 0 A) (hB : Listed m room B) (hr : room = 128 ∨ room = 256) (la : A.length + 2 ≤ room) (lb : B.length + 2 ≤ room)
    (ha : a.toNat = A.length) (hb : b.toNat = B.length) (hs : S.length + skip ≤ 256) (out : ℕ → W) :
    ∀ i < S.length, (merged room skip form m a b out).out (i + skip) = form (keyed (S.getD i default)) := by
  have len : S.length = A.length + B.length := by rw [← hp.length_eq, List.length_append]
  have low {v : W} (h : v.toNat < 2 * room) : (v &&& .ofNat 64 (2 * room - 1)).toNat = v.toNat := by
    rw [BitVec.toNat_and]
    rcases hr with rfl | rfl
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (by omega)
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 9).trans (by omega)
  have all (n : ℕ) (hn : 2 * n ≤ S.length + 1) :
      let s := (List.range n).foldl (mergeTurn room skip form m (a + b - 1 + .ofNat 64 skip)) ⟨1, .ofNat 64 (room + 1), a, .ofNat 64 room + b, out⟩
      Ends A B S room n s.i s.j s.k s.l ∧ ∀ i < S.length, i < n ∨ S.length - n ≤ i → s.out (i + skip) = form (keyed (S.getD i default)) := by
    induction n with
    | zero => exact ⟨.start hp ha hb (by omega) la lb, fun i _ _ => by omega⟩
    | succ n ih =>
      obtain ⟨e, w⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      generalize List.foldl _ _ (List.range n) = s at e w
      obtain ⟨h1, h2, h3, h4, f, g, e'⟩ := e.turn oA oB oS hA hB (by omega) la lb (by omega)
      have top : (a + b - 1 + .ofNat 64 skip - .ofNat 64 n &&& 255).toNat = S.length - 1 - n + skip := by
        rw [BitVec.toNat_and]
        refine (Nat.and_two_pow_sub_one_eq_mod _ 8).trans ?_
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, ha, hb]
        change (_ + ((2 ^ 64 - 1 + _) % _ + _) % _) % _ % _ = _
        omega
      simp only [List.foldl_cons, List.foldl_nil, mergeTurn, low h1, low h2, low h3, low h4, f, g, top]
      refine ⟨e', fun i hi hn => ?_⟩
      simp only [put]
      split
      · rw [show i = S.length - 1 - n by omega]
      · split
        · rw [show i = n by omega]
        · exact w i hi (by omega)
  have e : min 128 ((a + b + 1) >>> 1).toNat = (S.length + 1) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, ha, hb, Nat.shiftRight_eq_div_pow]
    change min 128 (((_ + _) % _ + 1) % _ / _) = _
    omega
  rw [merged, e]
  exact fun i hi => (all _ (by omega)).2 i hi (by omega)

/-- Two lists as one such list, and its length. -/
def half (m : ℕ → W) (a b : W) (out : ℕ → W) : (ℕ → W) × W :=
  (put (put (merged 128 1 id m a b out).out 0 0) (a + b - 1 + 1 + 1 &&& 255).toNat FAR, a + b)

theorem half_ok {a b : W} (oA : Ordered A) (oB : Ordered B) (oS : Ordered S) (hp : (A ++ B).Perm S) (hA : Listed m 0 A) (hB : Listed m 128 B)
    (la : A.length ≤ 126) (lb : B.length ≤ 126) (ha : a.toNat = A.length) (hb : b.toNat = B.length) (out : ℕ → W) :
    Listed (half m a b out).1 0 S ∧ (half m a b out).2.toNat = S.length := by
  have len : S.length = A.length + B.length := by rw [← hp.length_eq, List.length_append]
  have e : (a + b - 1 + 1 + 1 &&& 255).toNat = 0 + (1 + S.length) := by
    rw [BitVec.sub_add_cancel, BitVec.toNat_and]
    refine (Nat.and_two_pow_sub_one_eq_mod _ 8).trans ?_
    rw [BitVec.toNat_add, BitVec.toNat_add, ha, hb]
    change ((_ + _) % _ + 1) % _ % _ = _
    omega
  rw [half, e]
  exact ⟨Begun.close ⟨rfl, fun i hi => (ite_eq_right (by omega)).trans (by
    rw [Nat.zero_add, Nat.add_comm]
    exact merged_ok oA oB oS hp hA hB (.inl rfl) (by omega) (by omega) ha hb (by omega) out i hi)⟩,
    by rw [BitVec.toNat_add, ha, hb]; omega⟩

/-! ## The recoders -/

/-- The steps and their number; `lists`, `pairs` and `steps` are what these arrays held before. -/
def recodeTwo (c : SlotParams) (k : ℕ → W) (widths signs : W) (lists steps : ℕ → W) : (ℕ → W) × W :=
  let r := windows c k widths signs 0 2 lists
  ((merged 128 0 unkey r.1 r.2.1 r.2.2 steps).out, r.2.1 + r.2.2)

def recodeFour (c : SlotParams) (k : ℕ → W) (widths signs : W) (lists pairs steps : ℕ → W) : (ℕ → W) × W :=
  let r := windows c k widths signs 0 1 lists
  let r' := windows c k widths signs 2 3 r.1
  let h := half r.1 r.2.1 r.2.2 pairs
  let h' := half r'.1 r'.2.1 r'.2.2 fun i => pairs (256 + i)
  ((merged 256 0 unkey (fun j => if j < 256 then h.1 j else h'.1 (j - 256)) h.2 h'.2 steps).out, h.2 + h'.2)

/-- STATUS: P-384 and P-521: for two numbers that suit, the model of the recoder on words returns the words of the planned steps and their number. -/
theorem recodeTwo_ok (hc : Ours c) (h : Suits c [0, 2] k widths) (lists steps : ℕ → W) :
    let r := recodeTwo c k widths signs lists steps
    r.2.toNat = (planned c [0, 2] k widths signs).length ∧ ∀ i < r.2.toNat, r.1 i = unkey (keyed ((planned c [0, 2] k widths signs).getD i default)) := by
  obtain ⟨r0, r2, e⟩ := planned_two (signs := signs) hc h
  obtain ⟨a0, l0, b0⟩ := rowSteps_ordered (signs := signs) hc r0
  obtain ⟨a2, l2, b2⟩ := rowSteps_ordered (signs := signs) hc r2
  obtain ⟨o, p⟩ := sorted_ordered a0 a2 fun a ha b hb => by rw [b0 a ha, b2 b hb]; decide
  obtain ⟨w1, w2, w3, w4⟩ := windows_ok (signs := signs) hc r0 r2 lists
  have len := p.length_eq
  rw [List.length_append] at len
  have n : (recodeTwo c k widths signs lists steps).2.toNat = (planned c [0, 2] k widths signs).length := by
    rw [e, recodeTwo, BitVec.toNat_add, w3, w4]; omega
  refine ⟨n, fun i hi => ?_⟩
  rw [n, e] at hi
  rw [e]
  exact merged_ok (skip := 0) a0 a2 o p w1 w2 (.inl rfl) (by omega) (by omega) w3 w4 (by omega) steps i hi

/-- STATUS: The same for four numbers that suit, if at most 256 steps are planned. -/
theorem recodeFour_ok (hc : Ours c) (h : Suits c [0, 1, 2, 3] k widths) (hl : (planned c [0, 1, 2, 3] k widths signs).length ≤ 256)
    (lists pairs steps : ℕ → W) :
    let r := recodeFour c k widths signs lists pairs steps
    r.2.toNat = (planned c [0, 1, 2, 3] k widths signs).length ∧
      ∀ i < r.2.toNat, r.1 i = unkey (keyed ((planned c [0, 1, 2, 3] k widths signs).getD i default)) := by
  obtain ⟨r, e⟩ := planned_four (signs := signs) hc h
  obtain ⟨a0, l0, b0⟩ := rowSteps_ordered (signs := signs) hc (r 0 (by decide))
  obtain ⟨a1, l1, b1⟩ := rowSteps_ordered (signs := signs) hc (r 1 (by decide))
  obtain ⟨a2, l2, b2⟩ := rowSteps_ordered (signs := signs) hc (r 2 (by decide))
  obtain ⟨a3, l3, b3⟩ := rowSteps_ordered (signs := signs) hc (r 3 (by decide))
  obtain ⟨o1, p1⟩ := sorted_ordered a0 a1 fun x hx y hy => by rw [b0 x hx, b1 y hy]; decide
  obtain ⟨o2, p2⟩ := sorted_ordered a2 a3 fun x hx y hy => by rw [b2 x hx, b3 y hy]; decide
  obtain ⟨o, p⟩ := sorted_ordered o1 o2 fun x hx y hy => by
    rcases List.mem_append.1 (p1.symm.subset hx) with hx | hx <;> rcases List.mem_append.1 (p2.symm.subset hy) with hy | hy <;>
      simp only [b0 x, b1 x, b2 y, b3 y, hx, hy] <;> decide
  obtain ⟨w1, w2, w3, w4⟩ := windows_ok (signs := signs) hc (r 0 (by decide)) (r 1 (by decide)) lists
  obtain ⟨v1, v2, v3, v4⟩ := windows_ok (signs := signs) hc (r 2 (by decide)) (r 3 (by decide)) (windows c k widths signs 0 1 lists).1
  obtain ⟨g1, n1⟩ := half_ok a0 a1 o1 p1 w1 w2 l0 l1 w3 w4 pairs
  obtain ⟨g2, n2⟩ := half_ok a2 a3 o2 p2 v1 v2 l2 l3 v3 v4 fun i => pairs (256 + i)
  have len := p.length_eq
  have len1 := p1.length_eq
  have len2 := p2.length_eq
  rw [List.length_append] at len len1 len2
  have n : (recodeFour c k widths signs lists pairs steps).2.toNat = (planned c [0, 1, 2, 3] k widths signs).length := by
    rw [e, recodeFour, BitVec.toNat_add, n1, n2]; omega
  refine ⟨n, fun i hi => ?_⟩
  rw [n, e] at hi
  rw [e] at hl ⊢
  exact merged_ok (skip := 0) o1 o2 o p (g1.congr fun j _ => ite_eq_left (by omega))
    (g2.congr fun j _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.zero_add]) (.inr rfl) (by omega) (by omega) n1 n2
    (by omega) steps i hi

/-- The planner: the recoder's steps, and their number under the mask of the check. -/
def planner (c : SlotParams) (four : Bool) (lists pairs : ℕ → W) (x : List W) : List W :=
  let k := word (sub x 256 (4 * c.stride))
  let widths := word x (256 + 4 * c.stride)
  let signs := word x (257 + 4 * c.stride)
  let r := if four then recodeFour c k widths signs lists pairs (word x) else recodeTwo c k widths signs lists (word x)
  let steps := (List.range 256).map r.1
  steps ++ [r.2 &&& mask (slotCheck c (if four then [0, 1, 2, 3] else [0, 2]) (sub steps 0 c.most) r.2 k widths signs)]

/-- STATUS: P-384 and P-521: the model of the recoder on words, with the check, meets `PlanFullRel` for all arguments, whatever the arrays
of the recoder held before. -/
theorem planner_ok (hc : Ours c) (four : Bool) (lists pairs : ℕ → W) (x : List W) :
    PlanFullRel c (if four then [0, 1, 2, 3] else [0, 2]) x (planner c four lists pairs x) := by
  have most : c.most ≤ 256 := by rcases hc with rfl | rfl <;> decide
  have low (f : ℕ → W) (v : W) {i : ℕ} (hi : i < 256) : word ((List.range 256).map f ++ [v]) i = f i := by
    simp [word, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
  have part (f : ℕ → W) (v : W) : sub ((List.range 256).map f ++ [v]) 0 c.most = sub ((List.range 256).map f) 0 c.most := by
    refine List.ext_getElem (by rw [length_sub, length_sub]) fun i h1 _ => ?_
    rw [length_sub] at h1
    rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0, sub, sub, seg_getD h1, seg_getD h1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, show i < 256 by omega]
  have last (f : ℕ → W) (v : W) : word ((List.range 256).map f ++ [v]) 256 = v := by simp [word]
  cases four
  · refine planFull_of hc (.inl rfl) rfl rfl rfl ((last _ _).trans (by rw [planner, part])) fun s m => ?_
    obtain ⟨a, b⟩ := recodeTwo_ok hc s lists (word x)
    exact ⟨a, fun i hi => (low _ _ ((a ▸ hi).trans_le (m.trans most))).trans (b i hi)⟩
  · refine planFull_of hc (.inr rfl) rfl rfl rfl ((last _ _).trans (by rw [planner, part])) fun s m => ?_
    obtain ⟨a, b⟩ := recodeFour_ok hc s (m.trans most) lists pairs (word x)
    exact ⟨a, fun i hi => (low _ _ ((a ▸ hi).trans_le (m.trans most))).trans (b i hi)⟩

end NistP.Vartime.Recode
