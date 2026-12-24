import NistP.Vartime.Recode.Facts
import NistP.Cert.Shell.Turns
/-! # What the parts of the recoder do, on lists of words -/
namespace NistP.Vartime.Recode
open Isa NistP.Shell

/-! ## Calls of one function, each on the results of the one before -/

def iterCalls (f k : ℕ) (rest : ℕ → List Atom) : ℕ → List Atom → ℕ → ℕ → List Stmt
  | 0, _, _, _ => []
  | n + 1, st, i, j => .app f (st ++ rest j) k :: iterCalls f k rest n (nodesFrom i k) (i + k) (j + 1)

theorem sat_iter {F : Calls} {σ : ℕ → W} {f k N : ℕ} {rest : ℕ → List Atom} {I : ℕ → List W → Prop}
    (h : ∀ j < N, ∀ y, y.length = k → I j y → I (j + 1) (sub (F.fn f (y ++ (rest j).map (·.eval σ))) 0 k))
    (n : ℕ) {st : List Atom} {i j : ℕ} {r : List Stmt} (hs : Sat F σ i r)
    (e : st.length = k ∧ j + n < N ∧ r.take (n + 1) = iterCalls f k rest (n + 1) st i j) (h0 : I j (st.map (·.eval σ))) :
    I (j + n + 1) (seg σ (i + n * k) k) ∧ Sat F σ (i + (n + 1) * k) (r.drop (n + 1)) := by
  induction n generalizing st i j r with
  | zero | succ n ih =>
    obtain ⟨ht, hN, e⟩ := e
    obtain _ | ⟨s, r⟩ := r
    · cases e
    rw [List.take_succ_cons, iterCalls, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨res, hs⟩ := sat_app hs
    have k1 := h j (by omega) _ (by rw [List.length_map, ht]) h0
    rw [← List.map_append, res.part 0 k (by omega)] at k1
    first
    | have := ih hs ⟨by rw [← List.length_map (·.eval σ), eval_nodesFrom, length_seg], by omega, e⟩ (by rw [eval_nodesFrom]; exact k1)
      rw [show i + k + n * k = i + (n + 1) * k by rw [Nat.succ_mul]; omega,
        show i + k + (n + 1) * k = i + (n + 1 + 1) * k by rw [Nat.succ_mul (n + 1)]; omega,
        show j + 1 + n + 1 = j + (n + 1) + 1 by omega] at this
      exact this
    | simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]; exact ⟨k1, hs⟩

theorem word_left {y z : List W} {i : ℕ} (h : i < y.length) : word (y ++ z) i = word y i := by
  simp [word, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem word_right {y z : List W} {n : ℕ} (h : y.length = n) (i : ℕ) : word (y ++ z) (n + i) = word z i := by
  simp [word, List.getD_eq_getElem?_getD, ← h, List.getElem?_append_right]
theorem sub_left {y z : List W} {o n : ℕ} (h : o + n ≤ y.length) : sub (y ++ z) o n = sub y o n :=
  seg_congr fun j hj => word_left (by omega)
theorem sub_right {y z : List W} {m : ℕ} (h : y.length = m) (o n : ℕ) : sub (y ++ z) (m + o) n = sub z o n :=
  seg_congr fun j _ => by rw [Nat.add_assoc]; exact word_right h _
theorem word_sub {y : List W} {o n i : ℕ} (h : i < n) : word (sub y o n) i = word y (o + i) := seg_getD h
theorem sub_sub {y : List W} {o n a b : ℕ} (h : a + b ≤ n) : sub (sub y o n) a b = sub y (o + a) b :=
  seg_congr fun j hj => by rw [Nat.add_assoc]; exact word_sub (by omega)

/-- `new` is `old` with `v` at the place `j`. -/
def Put (n j : ℕ) (v : W) (old new : List W) : Prop := ∀ i < n, word new i = if j = i then v else word old i

variable {c : SlotParams} {k : ℕ → W} {widths signs : W} {t u i : ℕ}

/-! ## Windows -/

/-- Position, count and list of a row after `i` turns. -/
def Side (c : SlotParams) (k : ℕ → W) (widths signs : W) (t i : ℕ) (p n : W) (l : List W) : Prop :=
  ∃ done, Row c k widths signs t i p n done ∧ Begun (word l) 0 done

def Consts (c : SlotParams) (k : ℕ → W) (widths signs : W) (t : ℕ) (x : List W) (w msk tag : W) : Prop :=
  (∀ j ≤ c.W + 1, word x j = doubled c k t j) ∧ w = widthOf widths t ∧ msk = maskOf w ∧ tag = tagOf signs t

def RowIs (c : SlotParams) (p n w msk tag : W) (x : List W) (ch next idx e n1 sk : W) : Prop :=
  let q := (p >>> 6 &&& .ofNat 64 (c.stride - 1)).toNat
  let v := fetch (word x q) (word x (q + 1)) p
  let z := lowest (changes v)
  ch = changes v ∧ next = p + w + z ∧ idx = n &&& 127 ∧ e = element p z v w msk tag ∧ n1 = n + 1 ∧ sk = skip c p

def Leaves (c : SlotParams) (p q live r : W) : Prop := r = if p + q = .ofNat 64 (2 * stop c) then 0 else live

theorem Side.le {p n l} (h : Side c k widths signs t i p n l) : p.toNat ≤ stop c := let ⟨_, r, _⟩ := h; r.le

theorem Side.stay {p n l} (h : Side c k widths signs t i p n l) (e : p.toNat = stop c) : Side c k widths signs t (i + 1) p n l :=
  let ⟨d, r, b⟩ := h; ⟨d, ⟨r.le, by omega, r.count, r.rest⟩, b⟩

theorem Side.step (hc : Ours c) (hs : RowSuits c k widths t) {x p n l w msk tag ch next idx e n1 sk l' p' n' l''}
    (C : Consts c k widths signs t x w msk tag) (h : Side c k widths signs t i p n l) (R : RowIs c p n w msk tag x ch next idx e n1 sk)
    (st : Put 128 idx.toNat e l l') (hl : Sel (0 < ch.toNat) l'' l' l) (hp : Sel (0 < ch.toNat) p' next sk) (hn : Sel (0 < ch.toNat) n' n1 n) :
    Side c k widths signs t (i + 1) p' n' l'' := by
  obtain ⟨d, r, b⟩ := h
  obtain ⟨cx, rfl, rfl, rfl⟩ := C
  obtain ⟨pl, le⟩ := r.place hc
  simp only [RowIs, pl, cx _ (show p.toNat / 64 ≤ c.W + 1 by omega), cx _ (show p.toNat / 64 + 1 ≤ c.W + 1 by omega)] at R
  change _ = changes (bitsAt c k t p) ∧ _ = p + _ + lowest (changes (bitsAt c k t p)) ∧ _ ∧
    _ = element p (lowest (changes (bitsAt c k t p))) (bitsAt c k t p) _ _ _ ∧ _ at R
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := R
  by_cases z : changes (bitsAt c k t p) = 0
  · have z' : ¬ 0 < (changes (bitsAt c k t p)).toNat := by rw [z]; decide
    rw [hl.2 z', hp.2 z', hn.2 z']
    exact ⟨d, r.blank hc hs z, b⟩
  · have z' : 0 < (changes (bitsAt c k t p)).toNat := Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)
    rw [hl.1 z', hp.1 z', hn.1 z']
    obtain ⟨s, e1, e2, e3, -, r'⟩ := r.digit hc hs z
    rw [e1, e2] at st
    refine ⟨_, r', by rw [st 0 (by omega), ite_eq_right (by omega)]; exact b.1, fun j hj => ?_⟩
    rw [List.length_append, List.length_singleton] at hj
    rw [st _ (by omega)]
    split
    · obtain rfl : j = d.length := by omega
      simp [List.getD_eq_getElem?_getD]
    · rw [b.2 j (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- The state of the loop: whether it goes on, and two rows. -/
def Both (c : SlotParams) (k : ℕ → W) (widths signs : W) (t u i : ℕ) (live p q n m : W) (la lb : List W) : Prop :=
  Side c k widths signs t i p n la ∧ Side c k widths signs u i q m lb ∧ (live = 0 → p.toNat = stop c ∧ q.toNat = stop c)

theorem pos_iff (a : W) : 0 < a.toNat ↔ a ≠ 0 := by simp [BitVec.toNat_eq, Nat.pos_iff_ne_zero]

theorem Both.turn (hc : Ours c) {live p q n m la lb p1 n1 la1 live1 q1 m1 lb1 live2 sk sk' lv lv' lb2 m2 q2 live3 la3 lb3 m3 n3 q3 p3 live4} {ch ch' : W}
    (h : Both c k widths signs t u i live p q n m la lb)
    (A : Side c k widths signs t (i + 1) p1 n1 la1) (a1 : Sel (0 < BitVec.toNat ch) p1 sk' sk) (a2 : Leaves c sk q live lv)
    (a3 : Sel (0 < ch.toNat) live1 live lv)
    (B : Side c k widths signs u (i + 1) q1 m1 lb1) {sq sq'} (b1 : Sel (0 < BitVec.toNat ch') q1 sq' sq) (b2 : Leaves c p1 sq live1 lv')
    (b3 : Sel (0 < ch'.toNat) live2 live1 lv')
    (s1 : Sel (0 < live1.toNat) lb2 lb1 lb) (s2 : Sel (0 < live1.toNat) m2 m1 m) (s3 : Sel (0 < live1.toNat) q2 q1 q)
    (s4 : Sel (0 < live1.toNat) live3 live2 live1)
    (o1 : Sel (0 < live.toNat) la3 la1 la) (o2 : Sel (0 < live.toNat) lb3 lb2 lb) (o3 : Sel (0 < live.toNat) m3 m2 m)
    (o4 : Sel (0 < live.toNat) n3 n1 n) (o5 : Sel (0 < live.toNat) q3 q2 q) (o6 : Sel (0 < live.toNat) p3 p1 p)
    (o7 : Sel (0 < live.toNat) live4 live3 live) : Both c k widths signs t u (i + 1) live4 p3 q3 n3 m3 la3 lb3 := by
  obtain ⟨hA, hB, hl⟩ := h
  by_cases l : 0 < live.toNat
  · rw [o1.1 l, o2.1 l, o3.1 l, o4.1 l, o5.1 l, o6.1 l, o7.1 l]
    by_cases l1 : 0 < live1.toNat
    · rw [s1.1 l1, s2.1 l1, s3.1 l1, s4.1 l1]
      refine ⟨A, B, fun z => ?_⟩
      by_cases g : 0 < ch'.toNat
      · exact absurd ((b3.1 g).symm.trans z) ((pos_iff _).1 l1)
      · rw [b3.2 g, b2] at z
        rw [← b1.2 g] at z
        exact (both_stopped hc A.le B.le).1 (by_contra fun ne => (pos_iff _).1 l1 ((ite_eq_right ne).symm.trans z))
    · rw [s1.2 l1, s2.2 l1, s3.2 l1, s4.2 l1]
      have z : live1 = 0 := by_contra fun ne => l1 ((pos_iff _).2 ne)
      have e : p1.toNat = stop c ∧ q.toNat = stop c := by
        by_cases g : 0 < ch.toNat
        · exact absurd ((a3.1 g).symm.trans z) ((pos_iff _).1 l)
        · rw [a3.2 g, a2] at z
          rw [← a1.2 g] at z
          exact (both_stopped hc A.le hB.le).1 (by_contra fun ne => (pos_iff _).1 l ((ite_eq_right ne).symm.trans z))
      exact ⟨A, hB.stay e.2, fun _ => e⟩
  · rw [o1.2 l, o2.2 l, o3.2 l, o4.2 l, o5.2 l, o6.2 l, o7.2 l]
    have e := hl (by_contra fun ne => l ((pos_iff _).2 ne))
    exact ⟨hA.stay e.1, hB.stay e.2, hl⟩

theorem Side.close (hc : Ours c) (hs : RowSuits c k widths t) {p n l idx l' cnt} (h : Side c k widths signs t 126 p n l)
    (e : idx = n &&& 127) (st : Put 128 idx.toNat FAR l l') (e' : cnt = n - 1) :
    Listed (word l') 0 (rowSteps c k widths signs t) ∧ cnt.toNat = (rowSteps c k widths signs t).length := by
  obtain ⟨d, r, b⟩ := h
  obtain ⟨rfl, e2, e3⟩ := r.finished hc hs (.inr (Nat.le_refl _))
  rw [e, e2] at st
  refine ⟨⟨⟨by rw [st 0 (by omega), ite_eq_right (by omega)]; exact b.1, fun j hj => ?_⟩, ?_⟩, ?_⟩
  · rw [st _ (by omega), ite_eq_right (by omega)]; exact b.2 j hj
  · rw [st _ (by omega), ite_eq_left (by omega)]
  · have := r.count
    rw [e', BitVec.toNat_sub]; simp; omega

/-! ## Merges -/

variable {A B S : List PosStep} {room : ℕ}

def PickIs (room : ℕ) (form : W → W) (i j k l top n : W) (lists : List W) (front back i' j' k' l' idx : W) : Prop :=
  let m := fun v : W => word lists (v &&& .ofNat 64 (2 * room - 1)).toNat
  front = form (if (m i).ult (m j) then m i else m j) ∧ back = form (if (m k).ult (m l) then m l else m k) ∧
  i' = i - mask ((m i).ult (m j)) ∧ j' = j + 1 + mask ((m i).ult (m j)) ∧ k' = k - 1 - mask ((m k).ult (m l)) ∧
  l' = l + mask ((m k).ult (m l)) ∧ idx = (top - n) &&& 255

/-- The first and the last `n` words are in place. -/
def Filled (form : W → W) (skip : ℕ) (out : List W) (S : List PosStep) (n : ℕ) : Prop :=
  ∀ m < S.length, m < n ∨ S.length ≤ m + n → word out (m + skip) = form (keyed (S.getD m default))

def Merging (A B S : List PosStep) (room : ℕ) (form : W → W) (skip n : ℕ) (i j k l : W) (out : List W) : Prop :=
  Ends A B S room (min n ((S.length + 1) / 2)) i j k l ∧ Filled form skip out S (min n ((S.length + 1) / 2))

/-- Two ordered lists with room for their ends, and the list that they merge into. -/
structure Two (A B S : List PosStep) (room : ℕ) (lists : List W) : Prop where
  oA : Ordered A
  oB : Ordered B
  oS : Ordered S
  perm : (A ++ B).Perm S
  hr : room = 128 ∨ room = 256
  la : A.length + 2 ≤ room
  lb : B.length + 2 ≤ room
  ls : S.length ≤ 254
  hA : Listed (word lists) 0 A
  hB : Listed (word lists) room B

theorem Merging.turn {lists form skip n i j k l out top front back i' j' k' l' idx o1 o2 o3 i2 j2 k2 l2} {trips cnt due : W}
    (T : Two A B S room lists) (hs : skip ≤ 1) (h : Merging A B S room form skip n i j k l out) (hn : BitVec.toNat cnt = n) (n128 : n < 128)
    (ht : BitVec.toNat trips = (S.length + 1) / 2) (htop : 0 < S.length → BitVec.toNat top = S.length - 1 + skip)
    (hd : due = Op.eval .ltu cnt trips 0#64) (P : PickIs room form i j k l top cnt lists front back i' j' k' l' idx)
    (f : Put 256 (cnt.toNat + skip) front out o1) (b : Put 256 idx.toNat back o1 o2) (s : Sel (0 < due.toNat) o3 o2 out)
    (sv : Sel (0 < due.toNat) [i2, j2, k2, l2] [i', j', k', l'] [i, j, k, l]) : Merging A B S room form skip (n + 1) i2 j2 k2 l2 o3 := by
  have := n_ltu hd
  by_cases d : 0 < due.toNat
  · have lt : 2 * n < S.length := by omega
    have ls := T.ls
    obtain ⟨e, fl⟩ := h
    rw [Nat.min_eq_left (by omega)] at e fl
    obtain ⟨b1, b2, b3, b4, x, y, e'⟩ := Ends.turn T.oA T.oB T.oS T.hA T.hB (by have := T.hr; omega) T.la T.lb lt e
    have m : ∀ v : W, v.toNat < 2 * room → (v &&& .ofNat 64 (2 * room - 1)).toNat = v.toNat := fun v hv => by
      rcases T.hr with rfl | rfl
      · rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt hv)
      · rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 9).trans (Nat.mod_eq_of_lt hv)
    simp only [PickIs, m _ b1, m _ b2, m _ b3, m _ b4, x, y] at P
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := P
    have ix : ((top - cnt) &&& 255).toNat = S.length - 1 - n + skip := by
      have := htop (by omega)
      rw [BitVec.toNat_and, show (255 : W).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]; omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa using sv.1 d
    rw [s.1 d, Merging, Nat.min_eq_left (by omega)]
    refine ⟨e', fun a ha hm => ?_⟩
    rw [b _ (by omega), ix, f _ (by omega), hn]
    split
    · rw [show a = S.length - 1 - n by omega]
    · split
      · rw [show a = n by omega]
      · exact fl a ha (by omega)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa using sv.2 d
    rw [s.2 d, Merging, show min (n + 1) ((S.length + 1) / 2) = min n ((S.length + 1) / 2) by omega]
    exact h

theorem Two.start {lists form skip out} {x y l top trips sum : W} (T : Two A B S room lists) (hs : skip ≤ 1) (hx : x.toNat = A.length)
    (hy : y.toNat = B.length) (el : l = .ofNat 64 room + y) (et : top = x + y - 1 + .ofNat 64 skip) (er : trips = (x + y + 1) >>> 1)
    (es : sum = x + y) : Merging A B S room form skip 0 1 (.ofNat 64 (room + 1)) x l out ∧ trips.toNat = (S.length + 1) / 2 ∧
      (0 < S.length → top.toNat = S.length - 1 + skip) ∧ sum.toNat = S.length ∧ (skip = 1 → ((top + 1) &&& 255).toNat = 1 + S.length) := by
  have len : S.length = A.length + B.length := by rw [← T.perm.length_eq, List.length_append]
  have ls := T.ls
  have s : (x + y).toNat = S.length := by rw [BitVec.toNat_add]; omega
  subst el et er es
  refine ⟨⟨by rw [Nat.zero_min]; exact Ends.start T.perm hx hy (by have := T.hr; omega) T.la T.lb, fun m hm h => by omega⟩, ?_, fun h => ?_, s, ?_⟩
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, s, Nat.shiftRight_eq_div_pow]; simp; omega
  · rw [BitVec.toNat_add, BitVec.toNat_sub, s]; simp; omega
  · rintro rfl
    rw [BitVec.toNat_and, show (255 : W).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_sub, s]
    simp; omega

theorem Merging.all {lists form skip i j k l out} (T : Two A B S room lists) (h : Merging A B S room form skip 128 i j k l out) :
    ∀ m < S.length, word out (m + skip) = form (keyed (S.getD m default)) := fun m hm => h.2 m hm (by have := T.ls; omega)

/-- The words of the steps, as the planner hands them on. -/
def Written (out : List W) (S : List PosStep) : Prop := ∀ m < S.length, word out m = unkey (keyed (S.getD m default))

theorem listed_of_all {out old new : List W} {idx : ℕ} (ls : S.length ≤ 254) (h : ∀ m < S.length, word out (m + 1) = keyed (S.getD m default))
    (e : old = 0 :: sub out 1 255) (hi : idx = 1 + S.length) (st : Put 256 idx FAR old new) : Listed (word new) 0 S := by
  subst e hi
  refine ⟨⟨by rw [st 0 (by omega), ite_eq_right (by omega)]; rfl, fun m hm => ?_⟩, by rw [st _ (by omega), ite_eq_left (by omega)]⟩
  rw [st _ (by omega), ite_eq_right (by omega), ← h m hm, Nat.zero_add, Nat.add_comm 1 m]
  exact (word_sub (y := out) (o := 1) (n := 255) (i := m) (by omega)).trans (by rw [Nat.add_comm])

theorem Listed.halves {x y : List W} (lx : x.length = room) (la : A.length + 2 ≤ room) (hA : Listed (word x) 0 A) (hB : Listed (word y) 0 B) :
    Listed (word (x ++ y)) 0 A ∧ Listed (word (x ++ y)) room B := by
  have l : ∀ i < room, word (x ++ y) i = word x i := fun i h => word_left (by omega)
  have r := fun i => word_right (z := y) lx i
  refine ⟨⟨⟨(l _ (by omega)).trans hA.1.1, fun i h => (l _ (by omega)).trans (hA.1.2 i h)⟩, (l _ (by omega)).trans hA.2⟩,
    ⟨(r 0).trans hB.1.1, fun i h => ?_⟩, ?_⟩
  · rw [Nat.add_assoc, r]; simpa using hB.1.2 i h
  · rw [Nat.add_assoc, r]; simpa using hB.2

end NistP.Vartime.Recode
