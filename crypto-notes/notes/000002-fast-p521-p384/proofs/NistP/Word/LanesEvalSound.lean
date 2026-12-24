import NistP.Word.LanesArithSound
/-! # The evaluation of functions on lanes -/
namespace NistP.Word.Lanes
open Isa Isa.Sym

variable {K : Nat} {x f : Nat → Bool} {nd b : Bool}

theorem Col.zero (z : ∀ p, p < K + 3 → f p = false) (e : nd = true → b = false) : Col K x f nd b :=
  .plain (fun p hp => z _ (by omega)) fun n _ => by rw [e n, z 0 (by omega)]

theorem top_eq : top = 2 ^ 64 := rfl

theorem high_bits (q : Nat) : (ones <<< 64).testBit q = (decide (64 ≤ q) && decide (q < 128)) := by
  rw [Nat.testBit_shiftLeft, ones_bit]
  by_cases e : 64 ≤ q
  · simp only [e, decide_true, Bool.true_and]; congr 1; apply propext; omega
  · simp [e]

theorem opLane_of_lt {o : Op} {a b c : Nat} (k : Nat.blt (a ||| b ||| c) top = true) :
    opLane o a b c = (o.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)).toNat := by
  unfold opLane; rw [k, cond_true]
theorem opLane_of_ge {o : Op} {a b c : Nat} (k : Nat.blt (a ||| b ||| c) top = false) : opLane o a b c = ones <<< 64 := by
  unfold opLane; rw [k, cond_false]

section
variable {S : Shape} {c : Nat} {X : Nat} {w : W} (h : S.Ok) (hc : c < S.n)
include h hc

/-- A lane below `2 ^ 64` holds a constant. -/
theorem lane_const (hx : Rel S x c ones X w) (hl : S.lane X c < top) : w = BitVec.ofNat 64 (S.lane X c) := by
  rw [top_eq] at hl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have z : ∀ p, 1 ≤ p → p < S.K + 3 → col S c X i p = false := fun p hp hp' => by
    have := lane_bit S X c (64 * p + i)
    have q : 64 * p + i < S.w := by rw [h.w]; omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega)))] at this
    simpa [col, q] using this.symm
  rw [(hx i hi).con (by simp [ones_bit, hi]) (z 1 (by omega) (by omega)) (z 2 (by omega) (by omega)), BitVec.getLsbD_ofNat,
    lane_bit]
  simp [col, hi, show i < S.w by rw [h.w]; omega]

theorem byLanes_rel {o : Op} {Y Z : Nat} {u v : W} (hx : Rel S x c ones X w) (hy : Rel S x c ones Y u)
    (hz : Rel S x c ones Z v) : Rel S x c ones (S.byLanes o X Y Z) (o.eval w u v) := by
  have e : ∀ r, r < S.w → (S.byLanes o X Y Z).testBit (S.w * c + r) =
      (opLane o (S.lane X c) (S.lane Y c) (S.lane Z c)).testBit r := fun r hr => by
    rw [Shape.byLanes, testBit_pack hr]; simp [hc]
  refine lane_rel h hc e fun i hi => ?_
  cases k : Nat.blt (S.lane X c ||| S.lane Y c ||| S.lane Z c) top
  · rw [opLane_of_ge k]
    refine .plain (fun p hp => ?_) fun _ z => ?_
    · rw [high_bits]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    · rw [high_bits] at z; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at z; omega
  · rw [opLane_of_lt k]
    have k : (S.lane X c ||| S.lane Y c ||| S.lane Z c) < top := by simpa [Nat.blt_eq] using k
    have lx : S.lane X c < top := Nat.lt_of_le_of_lt (Nat.le_trans Nat.left_le_or Nat.left_le_or) k
    have ly : S.lane Y c < top := Nat.lt_of_le_of_lt (Nat.le_trans Nat.right_le_or Nat.left_le_or) k
    have lz : S.lane Z c < top := Nat.lt_of_le_of_lt Nat.right_le_or k
    rw [lane_const h hc hx lx, lane_const h hc hy ly, lane_const h hc hz lz]
    exact word_col _ i hi

end

/-! ## Choices -/

abbrev MemoOk (S : Shape) (x : Nat → Bool) (c : Nat) (τ : Nat → W) (M : Memo) : Prop :=
  ∀ i nd X, M.get i = some (nd, X) → Rel S x c nd X (τ i)

/-- `g` keeps the memory good, and gives `w` if `p`. -/
def Gives (S : Shape) (x : Nat → Bool) (c : Nat) (τ : Nat → W) (need : Nat) (p : Prop) (w : W) (g : Memo → Nat × Memo) : Prop :=
  ∀ M, MemoOk S x c τ M → MemoOk S x c τ (g M).2 ∧ (p → Rel S x c need (g M).1 w)

section
variable {S : Shape} {c : Nat} {τ : Nat → W} {need : Nat} {w : W} (h : S.Ok) (hc : c < S.n)
include h hc

theorem pickL_gives {B : Nat} {y z : Memo → Nat × Memo} (hy : Gives S x c τ need (B.testBit (S.w * c) = true) w y)
    (hz : Gives S x c τ need (B.testBit (S.w * c) = false) w z) : Gives S x c τ need True w (pickL S B y z) := by
  intro M hM
  have bs : (B &&& S.starts).testBit (S.w * c) = B.testBit (S.w * c) := by
    have := h.starts_bit hc h.pos; rw [Nat.add_zero] at this; rw [Nat.testBit_and, this]; simp
  simp only [pickL, force_eq]
  cases e0 : Nat.beq (B &&& S.starts) 0
  · cases e1 : Nat.beq (B &&& S.starts) S.starts
    · simp only [Bool.cond_false]
      obtain ⟨m1, r1⟩ := hy M hM
      obtain ⟨m2, r2⟩ := hz _ m1
      refine ⟨m2, fun _ => choose_rel h hc (fun k => ?_) fun k => ?_⟩
      · rw [bs] at k; exact r1 k
      · rw [bs] at k; exact r2 k
    · have k : B.testBit (S.w * c) = true := by
        have := h.starts_bit hc h.pos; rw [Nat.add_zero] at this
        rw [← bs, Nat.eq_of_beq_eq_true e1, this]; rfl
      simp only [Bool.cond_false, Bool.cond_true]
      exact ⟨(hy M hM).1, fun _ => (hy M hM).2 k⟩
  · have k : B.testBit (S.w * c) = false := by rw [← bs, Nat.eq_of_beq_eq_true e0, Nat.zero_testBit]
    simp only [Bool.cond_true]
    exact ⟨(hz M hM).1, fun _ => (hz M hM).2 k⟩

/-- A lane of which only the bits below `k` of plane 0 may be set. -/
theorem narrow_lane {A k : Nat} (hk : k ≤ 64) (e : Nat.beq (A &&& (2 ^ k - 1) * S.starts) A = true) :
    S.lane A c < 2 ^ k := by
  have e := Nat.eq_of_beq_eq_true e
  have kk : 2 ^ k - 1 < 2 ^ S.w := h.small (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) (by decide)))
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [lane_bit]
  by_cases hw : i < S.w
  · rw [← e, Nat.testBit_and, h.const_bit hc kk hw, Nat.testBit_two_pow_sub_one]; simp; omega
  · simp [hw]

theorem lane_testBit {A r : Nat} (hr : r < S.w) : A.testBit (S.w * c + r) = (S.lane A c).testBit r := by
  rw [lane_bit]; simp [hr]

/-- The value of a word in a lane of which only plane 0 may be set. -/
theorem narrow_val {A k : Nat} {u : W} (hk : k ≤ 64) (e : Nat.beq (A &&& (2 ^ k - 1) * S.starts) A = true)
    (hx : Rel S x c ones A u) : u.toNat = S.lane A c := by
  have l := narrow_lane h hc hk e
  have : u = BitVec.ofNat 64 (S.lane A c) :=
    lane_const h hc hx (Nat.lt_of_lt_of_le l (by rw [top_eq]; exact Nat.pow_le_pow_right (by decide) hk))
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) hk))]

end

/-! ## Evaluation -/

/-- `ev` evaluates the atoms of a function whose nodes are `τ`, for the bits that are needed. -/
def EvOk (S : Shape) (x : Nat → Bool) (c : Nat) (τ : Nat → W) (ev : Ev) : Prop :=
  ∀ a need M, MemoOk S x c τ M → MemoOk S x c τ (ev a need M).2 ∧ Rel S x c need (ev a need M).1 (a.eval τ)

theorem evens_getD {α : Type} (d : α) : ∀ (l : List α) (i : Nat), (evens l).getD i d = l.getD (2 * i) d
  | [], _ => by simp [evens]
  | [a], i => by cases i <;> simp [evens]
  | a :: b :: r, 0 => by simp [evens]
  | a :: b :: r, i + 1 => by
    simp only [evens, List.getD_cons_succ]
    rw [evens_getD d r i, show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; simp

theorem getD_half {α : Type} (d : α) (l : List α) (a : Nat) :
    l.getD a d = if a % 2 = 1 then (evens l.tail).getD (a / 2) d else (evens l).getD (a / 2) d := by
  split
  · rw [evens_getD]; cases l with
    | nil => simp
    | cons y r => rw [List.tail_cons, show a = 2 * (a / 2) + 1 by omega, List.getD_cons_succ]; congr 1; omega
  · rw [evens_getD]; congr 1; omega

section
variable {S : Shape} {c : Nat} {x : Nat → Bool} {τ : Nat → W} (h : S.Ok) (hc : c < S.n)
include h hc

theorem selL_ok {ev : Ev} (hev : EvOk S x c τ ev) (need : Nat) :
    ∀ (k A : Nat) (l : List Atom) (a : Nat), a < 2 ^ k → (∀ t, t < k → A.testBit (S.w * c + t) = a.testBit t) →
      Gives S x c τ need True ((l.getD a (.c 0)).eval τ) (selL S ev need k A l)
  | 0, A, l, a, ha, _ => fun M hM => by
    obtain rfl : a = 0 := by simpa using ha
    have := hev (l.headD (.c 0)) need M hM
    simp only [selL]
    cases l <;> exact ⟨this.1, fun _ => this.2⟩
  | k + 1, A, l, a, ha, hA => by
    have b0 : A.testBit (S.w * c) = decide (a % 2 = 1) := by
      have := hA 0 (by omega); rw [Nat.add_zero] at this; rw [this, Nat.testBit_zero]
    have half : ∀ t, t < k → (A >>> 1).testBit (S.w * c + t) = (a / 2).testBit t := fun t ht => by
      rw [Nat.testBit_shiftRight, show 1 + (S.w * c + t) = S.w * c + (t + 1) by omega, hA _ (by omega),
        Nat.testBit_div_two]
    have ha2 : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    rw [getD_half]
    refine pickL_gives h hc (fun M hM => ?_) fun M hM => ?_
    · have := selL_ok hev need k (A >>> 1) (evens l.tail) (a / 2) ha2 half M hM
      exact ⟨this.1, fun k1 => by rw [b0] at k1; rw [if_pos (by simpa using k1)]; exact this.2 trivial⟩
    · have := selL_ok hev need k (A >>> 1) (evens l) (a / 2) ha2 half M hM
      exact ⟨this.1, fun k1 => by rw [b0] at k1; rw [if_neg (by simpa using k1)]; exact this.2 trivial⟩

theorem catL_ok {ev : Ev} (hev : EvOk S x c τ ev) (need : Nat) : ∀ (l : List Slice) (off : Nat) (M : Memo),
    MemoOk S x c τ M → MemoOk S x c τ (catL S ev need l off M).2 ∧ ∀ i, i < 64 →
      Col S.K x (col S c (catL S ev need l off M).1 i) (need.testBit i && decide (off ≤ i)) (bit τ l (i - off)) ∧
        (i < off → ∀ p, p < S.K + 3 → col S c (catL S ev need l off M).1 i p = false)
  | [], off, M, hM => ⟨hM, fun i _ => ⟨.zero (fun _ _ => Nat.zero_testBit _) fun _ => by simp [bit],
      fun _ _ _ => Nat.zero_testBit _⟩⟩
  | s :: r, off, M, hM => by
    simp only [catL]
    cases e64 : Nat.ble 64 off
    · have off64 : off < 64 := Nat.lt_of_not_le fun k => by rw [Nat.ble_eq_true_of_le k] at e64; cases e64
      simp only [Bool.cond_false, force_eq]
      generalize hlen : min s.len (min (64 - s.lo) (64 - off)) = len
      have l1 : len ≤ s.len := by omega
      have l2 : s.lo + len ≤ 64 ∨ len = 0 := by omega
      have l3 : len + off ≤ 64 := by omega
      -- the bits of the slice beyond `len` are zero
      have beyond : ∀ i, i < 64 → off + len ≤ i → i < off + s.len → bit τ (s :: r) (i - off) = false := fun i hi a b => by
        simp only [bit, show i - off < s.len by omega, if_true]
        exact BitVec.getLsbD_of_ge _ _ (by omega)
      have value : ∀ i, off ≤ i → i < off + s.len → bit τ (s :: r) (i - off) = (s.src.eval τ).getLsbD (s.lo + (i - off)) :=
        fun i a b => by simp [bit, show i - off < s.len by omega]
      have later : ∀ i, off + s.len ≤ i → bit τ (s :: r) (i - off) = bit τ r (i - (off + s.len)) := fun i a => by
        simp only [bit, show ¬ i - off < s.len by omega, if_false]; congr 1; omega
      cases z : Nat.beq ((need >>> off) % 2 ^ len) 0
      · simp only [Bool.cond_false]
        obtain ⟨m1, r1⟩ := hev s.src (((need >>> off) % 2 ^ len) <<< s.lo) M hM
        generalize ev s.src (((need >>> off) % 2 ^ len) <<< s.lo) M = p at m1 r1
        obtain ⟨X, M1⟩ := p
        obtain ⟨m2, r2⟩ := catL_ok hev need r (off + s.len) M1 m1
        generalize catL S ev need r (off + s.len) M1 = q at m2 r2
        obtain ⟨Y, M2⟩ := q
        simp only at r1 r2 ⊢
        refine ⟨m2, fun i hi => ?_⟩
        have cm : ∀ p, p < S.K + 3 → col S c (S.move X s.lo len off ||| Y) i p =
            (decide (off ≤ i) && decide (i - off < len) && col S c X (s.lo + (i - off)) p || col S c Y i p) := fun p hp => by
          simp only [col, Nat.testBit_or, h.move_bit hc l3 hp hi]
        by_cases a : i < off
        · have y0 := (r2 i hi).2 (by omega)
          have na : ¬ off ≤ i := by omega
          refine ⟨.zero (fun p hp => by rw [cm p hp, y0 p hp]; simp [na]) fun n => by simp [na] at n, fun _ p hp => ?_⟩
          rw [cm p hp, y0 p hp]; simp [na]
        by_cases b : i < off + len
        · have y0 := (r2 i hi).2 (by omega)
          have xc := r1 (s.lo + (i - off)) (by omega)
          refine ⟨(xc.congr fun p hp => by rw [cm p hp, y0 p hp]; simp [show off ≤ i by omega, show i - off < len by omega]).weaken
            fun n => ⟨?_, value i (by omega) (by omega)⟩, fun k => absurd k a⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at n
          rw [Nat.testBit_shiftLeft, show s.lo + (i - off) - s.lo = i - off by omega, Nat.testBit_mod_two_pow,
            Nat.testBit_shiftRight, show off + (i - off) = i by omega]
          simp [n.1, show i - off < len by omega]
        by_cases d : i < off + s.len
        · have y0 := (r2 i hi).2 (by omega)
          refine ⟨.zero (fun p hp => by rw [cm p hp, y0 p hp]; simp [show ¬ i - off < len by omega]) fun _ => beyond i hi (by omega) d,
            fun k => absurd k a⟩
        · refine ⟨((r2 i hi).1.congr fun p hp => by rw [cm p hp]; simp [show ¬ i - off < len by omega]).weaken fun n => ?_,
            fun k => absurd k a⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at n
          exact ⟨by simp [n.1, show off + s.len ≤ i by omega], later i (by omega)⟩
      · simp only [Bool.cond_true]
        have z := Nat.eq_of_beq_eq_true z
        obtain ⟨m2, r2⟩ := catL_ok hev need r (off + s.len) M hM
        refine ⟨m2, fun i hi => ?_⟩
        by_cases a : i < off
        · have na : ¬ off ≤ i := by omega
          exact ⟨.zero (fun p hp => (r2 i hi).2 (by omega) p hp) fun n => by simp [na] at n, fun _ => (r2 i hi).2 (by omega)⟩
        by_cases d : i < off + s.len
        · refine ⟨.zero (fun p hp => (r2 i hi).2 d p hp) fun n => ?_, fun k => absurd k a⟩
          by_cases b : i < off + len
          · have : ((need >>> off) % 2 ^ len).testBit (i - off) = need.testBit i := by
              rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show off + (i - off) = i by omega]; simp [show i - off < len by omega]
            rw [z, Nat.zero_testBit] at this
            simp [← this] at n
          · exact beyond i hi (by omega) d
        · refine ⟨(r2 i hi).1.weaken fun n => ?_, fun k => absurd k a⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at n
          exact ⟨by simp [n.1, show off + s.len ≤ i by omega], later i (by omega)⟩
    · have off64 : 64 ≤ off := Nat.le_of_ble_eq_true e64
      simp only [Bool.cond_true]
      exact ⟨hM, fun i hi => ⟨.zero (fun _ _ => Nat.zero_testBit _) fun n => by simp [show ¬ off ≤ i by omega] at n,
        fun _ _ _ => Nat.zero_testBit _⟩⟩

end

/-! ## Inputs -/

theorem fixBits_get (i : Nat) : ∀ (bits : List Bits) (v : Nat) (a : List Arg),
    (fixBits bits v a)[i]? = a[i]?.map (fixOne i bits v)
  | [], _, a => by simp [fixBits, fixOne]
  | s :: r, v, a => by
    rw [fixBits, fixBits_get i r, List.getElem?_modify]
    cases a[i]? with
    | none => rfl
    | some l =>
      simp only [Option.map_some, fixOne]
      by_cases e : s.i = i
      · simp [e]
      · simp [e, Nat.beq_eq]

theorem fixOne_val {xs : List W} {bits : List Bits} {k i : Nat} (hb : bits.all (fun s => Nat.ble s.len 64) = true) (hi : i < k) :
    Arg.val xs (fixOne i bits (catNat (xs.getD · 0) (bits.map (·.slice))) (whole (.n i))) = xs.getD i 0 := by
  have e := congrArg (·[i]?) (fixBits_val xs bits (idArgs k) hb fun j l hl => by
    simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨j', hj, rfl⟩ := hl
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    simp [Arg.val, Sym.catEval_whole, Atom.eval])
  simp only [List.getElem?_map, fixBits_get, idArgs, List.getElem?_range hi, Option.map_some] at e
  simpa [Arg.val, Sym.catEval_whole, Atom.eval] using e

theorem testBit_labelWord {m t i : Nat} (hi : i < 64) : (labelWord m t).testBit i = (64 * m + i).testBit t := by
  have low : ∀ t, t < 6 → (64 * m + i).testBit t = i.testBit t := fun t ht => by
    rw [show 64 * m + i = 2 ^ 6 * m + i by rfl, Nat.testBit_two_pow_mul_add _ (by omega), if_pos ht]
  match t with
  | 0 => rw [low 0 (by omega)]; show (0xaaaaaaaaaaaaaaaa : Nat).testBit i = i.testBit 0; clear low; revert i; decide
  | 1 => rw [low 1 (by omega)]; show (0xcccccccccccccccc : Nat).testBit i = i.testBit 1; clear low; revert i; decide
  | 2 => rw [low 2 (by omega)]; show (0xf0f0f0f0f0f0f0f0 : Nat).testBit i = i.testBit 2; clear low; revert i; decide
  | 3 => rw [low 3 (by omega)]; show (0xff00ff00ff00ff00 : Nat).testBit i = i.testBit 3; clear low; revert i; decide
  | 4 => rw [low 4 (by omega)]; show (0xffff0000ffff0000 : Nat).testBit i = i.testBit 4; clear low; revert i; decide
  | 5 => rw [low 5 (by omega)]; show (0xffffffff00000000 : Nat).testBit i = i.testBit 5; clear low; revert i; decide
  | t + 6 =>
    rw [show 64 * m + i = 2 ^ 6 * m + i by rfl, Nat.testBit_two_pow_mul_add _ (by omega), if_neg (by omega),
      show t + 6 - 6 = t by omega, labelWord]
    cases m.testBit t <;> simp [ones_bit, hi]

theorem lab_unique {K : Nat} {f : Nat → Bool} {a b : Nat} (ha : Lab K f a) (hb : b < 2 ^ K)
    (e : ∀ t, t < K → f (t + 3) = b.testBit t) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < K
  · rw [← ha.2 t ht, e t ht]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem pack_lt {w f} : ∀ n, pack w f n < 2 ^ (w * n)
  | 0 => by simp [pack]
  | n + 1 => by
    rw [pack, force_eq]
    have a := pack_lt (w := w) (f := f) n
    have b : (f n % 2 ^ w) <<< (w * n) < 2 ^ (w * (n + 1)) := by
      rw [Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * n))]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    have c : 2 ^ (w * n) ≤ 2 ^ (w * (n + 1)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    exact Nat.or_lt_two_pow (by omega) b

/-- The input bit with the number `l`. -/
def inBit (xs : List W) (l : Nat) : Bool := (xs.getD (l / 64) 0).getLsbD (l % 64)

theorem lo_hi_bit {A B : Nat} (ha : A < 2 ^ 64) (hb : B < 2 ^ 64) (q : Nat) :
    (A ||| B <<< 64).testBit q = if q < 64 then A.testBit q else if q < 128 then B.testBit (q - 64) else false := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases a : q < 64
  · simp [a, show ¬ q ≥ 64 by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases b : q < 128
    · simp [a, b, show q ≥ 64 by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [a, b]

theorem argLane_col {xs : List W} {K m : Nat} {l : Arg} (hl : Arg.val xs l = xs.getD m 0) {i : Nat} (hi : i < 64) :
    Col K (inBit xs) (fun p => (argLane K m l).testBit (64 * p + i)) true ((xs.getD m 0).getLsbD i) := by
  obtain ⟨s0, s1⟩ := between (xs.getD · 0) l
  have hv : catEval (xs.getD · 0) l = xs.getD m 0 := hl
  rw [hv] at s0 s1
  have known : (~~~(minV l ^^^ maxV l)).getLsbD i = true → (xs.getD m 0).getLsbD i = (minV l).getLsbD i := fun k => by
    have a := s0 i; have b := s1 i
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at k
    revert a b k; cases (xs.getD m 0).getLsbD i <;> cases (minV l).getLsbD i <;> cases (maxV l).getLsbD i <;> simp
  unfold argLane inLane
  generalize ~~~(minV l ^^^ maxV l) = kn at known ⊢
  have kb : kn.toNat.testBit i = kn.getLsbD i := rfl
  have vb : (minV l).toNat.testBit i = (minV l).getLsbD i := rfl
  have x1 : (ones ^^^ kn.toNat).testBit i = !kn.getLsbD i := by rw [Nat.testBit_xor, ones_bit, kb]; simp [hi]
  have a1 : (minV l).toNat &&& kn.toNat < 2 ^ 64 := Nat.and_lt_two_pow _ kn.isLt
  have b1 : ones ^^^ kn.toNat < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) kn.isLt
  cases e : Nat.ble (64 * (m + 1)) (2 ^ K)
  · rw [cond_false]
    refine .plain (fun p hp => ?_) fun _ z => ?_
    · rw [lo_hi_bit a1 b1, if_neg (by omega), if_neg (by omega)]
    · rw [lo_hi_bit a1 b1, if_neg (by omega), if_pos (by omega), show 64 * 1 + i - 64 = i by omega, x1] at z
      rw [lo_hi_bit a1 b1, if_pos (by omega), show 64 * 0 + i = i by omega, Nat.testBit_and, vb, kb]
      have : kn.getLsbD i = true := by simpa using z
      rw [known this, this, Bool.and_true]
  · rw [cond_true]
    have hK : 64 * (m + 1) ≤ 2 ^ K := Nat.le_of_ble_eq_true e
    have P : ∀ p, p < K + 3 → (pack 64 (inPlane m (minV l).toNat kn.toNat) (K + 3)).testBit (64 * p + i) =
        (inPlane m (minV l).toNat kn.toNat p).testBit i := fun p hp => by rw [testBit_pack hi]; simp [hp]
    refine ⟨fun k t ht => ?_, fun _ _ k2 => ?_, fun _ _ k2 l' hl' => ?_⟩
    · rw [P _ (by omega)] at k ⊢
      simp only [inPlane, Nat.testBit_and, x1] at k ⊢
      simp [k]
    · rw [P 0 (by omega)]
      rw [P 2 (by omega)] at k2
      simp only [inPlane, x1, Nat.testBit_and, vb, kb] at k2 ⊢
      have : kn.getLsbD i = true := by simpa using k2
      rw [known this, this, Bool.and_true]
    · rw [P 2 (by omega)] at k2
      simp only [inPlane, x1] at k2
      have k2 : kn.getLsbD i = false := by simpa using k2
      have u := lab_unique (b := 64 * m + i) hl' (by omega) fun t ht => by
        rw [P _ (by omega)]; simp [inPlane, Nat.testBit_and, testBit_labelWord hi, x1, k2]
      rw [P 0 (by omega), u]
      simp [inPlane, Nat.testBit_and, kb, k2, inBit, show (64 * m + i) / 64 = m by omega, show (64 * m + i) % 64 = i by omega]

end NistP.Word.Lanes
