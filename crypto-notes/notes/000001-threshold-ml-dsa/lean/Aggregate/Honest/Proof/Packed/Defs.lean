import Aggregate.Honest.Statement.RegistrationTest

/-!
# The tree of a registration on packed numbers: definitions

A number holds many values in lanes of 64 or 128 bits. One test computes the 256 leaves under a node of height four and hashes them side by side, with a
128-bit lane per leaf. This file imports no library.
-/

namespace Aggregate.Honest.Packed

noncomputable section

/-- k at the value of n, worked out once. -/
def now {β : Type} (n : Nat) (z : β) (k : Nat → β) : β := @Nat.rec (fun _ => β) z (fun m _ => k m) (Nat.succ n)
/-- Lane i of width c, and n lanes that hold v. -/
def dig (c x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul c i)) (Nat.pow (nat_lit 2) c)
@[inherit_doc dig]
def rep (c v n : Nat) : Nat := @Nat.rec (fun _ => Nat) (nat_lit 0) (fun _ ih => Nat.add v (Nat.shiftLeft ih c)) n
/-- k at the values of f on the n numbers from i on, and on the members of a list. -/
def keep {β : Type} (z : β) (f : Nat → Nat) (n : Nat) : Nat → (List Nat → β) → β :=
  @Nat.rec (fun _ => Nat → (List Nat → β) → β) (fun _ k => k []) (fun _ ih i k =>
    now (f i) z fun v => now (Nat.succ i) z fun j => ih j fun l => k (v :: l)) n
@[inherit_doc keep]
def each {α β : Type} (z : β) (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  @List.rec α (fun _ => (List Nat → β) → β) (fun k => k []) (fun a _ ih k => now (f a) z fun v => ih fun r => k (v :: r)) l
@[inherit_doc keep]
def both {β : Type} (z : β) (f : Nat → Nat → Nat) (l : List Nat) : List Nat → (List Nat → β) → β :=
  @List.rec Nat (fun _ => List Nat → (List Nat → β) → β) (fun _ k => k []) (fun a _ ih l' k =>
    @List.rec Nat (fun _ => β) z (fun b r' _ => now (f a b) z fun v => ih r' fun r => k (v :: r)) l') l

/-! ## Values of a leaf -/

/-- A prime, its factor for division, the generator's powers that lead from the first point of 64 leaves to the others, and the count of words. -/
structure Half where
  (q inv steps words : Nat)
  /-- For each of the 64 coefficients, the rows of all offsets, in the lanes of the values. -/
  rows : List (List Nat)

/-- Lanes of 128 bits, modulo q. The number t has ones in the low 51 bits of each lane. -/
def cut (H : Half) (t x : Nat) : Nat := now x (nat_lit 0) fun x =>
  Nat.sub x (Nat.mul H.q (Nat.land (Nat.shiftRight (Nat.mul H.inv x) (nat_lit 77)) t))
/-- Lanes of 64 bits modulo q, where the odd lanes end s bits above the even ones. The number m has ones in the low 64 bits of each lane of 128. -/
def reduce (H : Half) (m t s x : Nat) : Nat := now x (nat_lit 0) fun x =>
  Nat.add (cut H t (Nat.land x m)) (Nat.shiftLeft (cut H t (Nat.land (Nat.shiftRight x (nat_lit 64)) m)) s)
/-- The first n powers of y modulo q, from p on, in lanes of 32 bits. -/
def powersK (q y n : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => nat_lit 0) (fun _ ih p =>
    Nat.add p (Nat.shiftLeft (now (Nat.mod (Nat.mul p y) q) (nat_lit 0) ih) (nat_lit 32))) n
/-- The sum of f on the n numbers from i on. -/
def sumK (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => nat_lit 0) (fun _ ih i => Nat.add (f i) (now (Nat.succ i) (nat_lit 0) ih)) n
/-- The sum of the products of two lists. -/
def mix (a : List Nat) : List Nat → Nat :=
  @List.rec Nat (fun _ => List Nat → Nat) (fun _ => nat_lit 0) (fun x _ ih l =>
    @List.rec Nat (fun _ => Nat) (nat_lit 0) (fun r l' _ => Nat.add (Nat.mul x r) (ih l')) l) a
/-- The sum of the members of a list times the powers of z, from p on. -/
def horner (q z : Nat) (c : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => nat_lit 0) (fun x _ ih p =>
    Nat.add (Nat.mul p x) (now (Nat.mod (Nat.mul p z) q) (nat_lit 0) ih)) c

/-- The count of keys, the first lane of powers and, for each power column, its exponent over 64 (256 for an exponent below 64), in lanes of 32 bits. -/
structure Form where
  (n first count high : Nat)

/-- The columns for the point z, with the offsets added up. -/
def columnsK {β : Type} (d : β) (F : Form) (H : Half) (m t z : Nat) (k : List Nat → β) : β :=
  now (dig (nat_lit 32) (powersK H.q z (nat_lit 65) (nat_lit 1)) (nat_lit 64)) d fun y => now (powersK H.q y (nat_lit 256) (nat_lit 1)) d fun P =>
  now (Nat.mod (sumK (dig (nat_lit 32) P) (Nat.sub (nat_lit 256) F.n) F.n) H.q) d fun last =>
  now (sumK (fun j => Nat.shiftLeft (dig (nat_lit 32) P (dig (nat_lit 32) F.high j)) (Nat.mul (nat_lit 64) (Nat.add F.first j))) F.count (nat_lit 0)) d fun e =>
  keep d (dig (nat_lit 32) P) F.n (nat_lit 0) fun a =>
    @List.rec (List Nat) (fun _ => β) d (fun r rs _ => now (reduce H m t (nat_lit 64) (Nat.add e (mix (nat_lit 1 :: last :: a) r))) d fun c =>
      each d (fun r => reduce H m t (nat_lit 64) (mix (nat_lit 1 :: last :: a) r)) rs fun cs => k (c :: cs)) H.rows
/-- The words of one half of leaf number r among 64, in lanes of 128 bits. -/
def wordsK (H : Half) (m t z : Nat) (c : List Nat) (r : Nat) : Nat :=
  now (Nat.mod (Nat.mul z (dig (nat_lit 32) H.steps r)) H.q) (nat_lit 0) fun z => reduce H m t (nat_lit 32) (horner H.q z c (nat_lit 1))

/-! ## From leaves to words -/

/-- The lanes below 512 whose number has bit d clear. -/
def mask (d : Nat) : Nat := rep (Nat.shiftLeft (nat_lit 256) d) (Nat.pred (Nat.pow (nat_lit 2) (Nat.shiftLeft (nat_lit 128) d))) (Nat.shiftRight (nat_lit 256) d)
/-- Swaps the number of a member with the low d bits of the number of a lane. -/
def turn {β : Type} (z : β) (d : Nat) : List Nat → (List Nat → β) → β :=
  @Nat.rec (fun _ => List Nat → (List Nat → β) → β) (fun l k => k l) (fun d ih l k =>
    now (mask d) z fun M => now (Nat.shiftLeft (nat_lit 128) d) z fun s => now (Nat.shiftLeft M s) z fun M' => now (Nat.pow (nat_lit 2) d) z fun h =>
    both z (fun a b => Nat.lor (Nat.land a M) (Nat.shiftLeft (Nat.land b M) s)) (l.take h) (l.drop h) fun lo =>
    both z (fun a b => Nat.lor (Nat.land (Nat.shiftRight a s) M) (Nat.land b M')) (l.take h) (l.drop h) fun hi =>
    ih lo fun x => ih hi fun y => k (x ++ y)) d

/-! ## The hash -/

/-- A state of 25 numbers. -/
structure StK where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Nat)

/-- The low 64 bits of each lane, rotated by r. -/
def rotK (m x r : Nat) : Nat := (fun y => Nat.land (Nat.lor y (Nat.shiftRight y (nat_lit 64))) m) (Nat.shiftLeft (Nat.land x m) r)
def roundK (m rc : Nat) (s : StK) : StK :=
  let c0 := Nat.xor s.a0 (Nat.xor s.a5 (Nat.xor s.a10 (Nat.xor s.a15 s.a20)))
  let c1 := Nat.xor s.a1 (Nat.xor s.a6 (Nat.xor s.a11 (Nat.xor s.a16 s.a21)))
  let c2 := Nat.xor s.a2 (Nat.xor s.a7 (Nat.xor s.a12 (Nat.xor s.a17 s.a22)))
  let c3 := Nat.xor s.a3 (Nat.xor s.a8 (Nat.xor s.a13 (Nat.xor s.a18 s.a23)))
  let c4 := Nat.xor s.a4 (Nat.xor s.a9 (Nat.xor s.a14 (Nat.xor s.a19 s.a24)))
  let d0 := rotK m c1 (nat_lit 1)
  let d1 := rotK m c2 (nat_lit 1)
  let d2 := rotK m c3 (nat_lit 1)
  let d3 := rotK m c4 (nat_lit 1)
  let d4 := rotK m c0 (nat_lit 1)
  let b0 := Nat.xor (Nat.xor s.a0 c4) d0
  let b1 := rotK m (Nat.xor (Nat.xor s.a6 c0) d1) (nat_lit 44)
  let b2 := rotK m (Nat.xor (Nat.xor s.a12 c1) d2) (nat_lit 43)
  let b3 := rotK m (Nat.xor (Nat.xor s.a18 c2) d3) (nat_lit 21)
  let b4 := rotK m (Nat.xor (Nat.xor s.a24 c3) d4) (nat_lit 14)
  let b5 := rotK m (Nat.xor (Nat.xor s.a3 c2) d3) (nat_lit 28)
  let b6 := rotK m (Nat.xor (Nat.xor s.a9 c3) d4) (nat_lit 20)
  let b7 := rotK m (Nat.xor (Nat.xor s.a10 c4) d0) (nat_lit 3)
  let b8 := rotK m (Nat.xor (Nat.xor s.a16 c0) d1) (nat_lit 45)
  let b9 := rotK m (Nat.xor (Nat.xor s.a22 c1) d2) (nat_lit 61)
  let b10 := rotK m (Nat.xor (Nat.xor s.a1 c0) d1) (nat_lit 1)
  let b11 := rotK m (Nat.xor (Nat.xor s.a7 c1) d2) (nat_lit 6)
  let b12 := rotK m (Nat.xor (Nat.xor s.a13 c2) d3) (nat_lit 25)
  let b13 := rotK m (Nat.xor (Nat.xor s.a19 c3) d4) (nat_lit 8)
  let b14 := rotK m (Nat.xor (Nat.xor s.a20 c4) d0) (nat_lit 18)
  let b15 := rotK m (Nat.xor (Nat.xor s.a4 c3) d4) (nat_lit 27)
  let b16 := rotK m (Nat.xor (Nat.xor s.a5 c4) d0) (nat_lit 36)
  let b17 := rotK m (Nat.xor (Nat.xor s.a11 c0) d1) (nat_lit 10)
  let b18 := rotK m (Nat.xor (Nat.xor s.a17 c1) d2) (nat_lit 15)
  let b19 := rotK m (Nat.xor (Nat.xor s.a23 c2) d3) (nat_lit 56)
  let b20 := rotK m (Nat.xor (Nat.xor s.a2 c1) d2) (nat_lit 62)
  let b21 := rotK m (Nat.xor (Nat.xor s.a8 c2) d3) (nat_lit 55)
  let b22 := rotK m (Nat.xor (Nat.xor s.a14 c3) d4) (nat_lit 39)
  let b23 := rotK m (Nat.xor (Nat.xor s.a15 c4) d0) (nat_lit 41)
  let b24 := rotK m (Nat.xor (Nat.xor s.a21 c0) d1) (nat_lit 2)
  ⟨Nat.xor (Nat.xor b0 (Nat.land (Nat.xor m b1) b2)) rc,
   Nat.xor b1 (Nat.land (Nat.xor m b2) b3),
   Nat.xor b2 (Nat.land (Nat.xor m b3) b4),
   Nat.xor b3 (Nat.land (Nat.xor m b4) b0),
   Nat.xor b4 (Nat.land (Nat.xor m b0) b1),
   Nat.xor b5 (Nat.land (Nat.xor m b6) b7),
   Nat.xor b6 (Nat.land (Nat.xor m b7) b8),
   Nat.xor b7 (Nat.land (Nat.xor m b8) b9),
   Nat.xor b8 (Nat.land (Nat.xor m b9) b5),
   Nat.xor b9 (Nat.land (Nat.xor m b5) b6),
   Nat.xor b10 (Nat.land (Nat.xor m b11) b12),
   Nat.xor b11 (Nat.land (Nat.xor m b12) b13),
   Nat.xor b12 (Nat.land (Nat.xor m b13) b14),
   Nat.xor b13 (Nat.land (Nat.xor m b14) b10),
   Nat.xor b14 (Nat.land (Nat.xor m b10) b11),
   Nat.xor b15 (Nat.land (Nat.xor m b16) b17),
   Nat.xor b16 (Nat.land (Nat.xor m b17) b18),
   Nat.xor b17 (Nat.land (Nat.xor m b18) b19),
   Nat.xor b18 (Nat.land (Nat.xor m b19) b15),
   Nat.xor b19 (Nat.land (Nat.xor m b15) b16),
   Nat.xor b20 (Nat.land (Nat.xor m b21) b22),
   Nat.xor b21 (Nat.land (Nat.xor m b22) b23),
   Nat.xor b22 (Nat.land (Nat.xor m b23) b24),
   Nat.xor b23 (Nat.land (Nat.xor m b24) b20),
   Nat.xor b24 (Nat.land (Nat.xor m b20) b21)⟩
def settle {β : Type} (z : β) (s : StK) (k : StK → β) : β :=
  now s.a0 z fun a0 => now s.a1 z fun a1 => now s.a2 z fun a2 => now s.a3 z fun a3 => now s.a4 z fun a4 =>
  now s.a5 z fun a5 => now s.a6 z fun a6 => now s.a7 z fun a7 => now s.a8 z fun a8 => now s.a9 z fun a9 =>
  now s.a10 z fun a10 => now s.a11 z fun a11 => now s.a12 z fun a12 => now s.a13 z fun a13 => now s.a14 z fun a14 =>
  now s.a15 z fun a15 => now s.a16 z fun a16 => now s.a17 z fun a17 => now s.a18 z fun a18 => now s.a19 z fun a19 =>
  now s.a20 z fun a20 => now s.a21 z fun a21 => now s.a22 z fun a22 => now s.a23 z fun a23 => now s.a24 z fun a24 =>
  k ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
def constants : List Nat := [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002,
  0x8000000000000080, 0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
/-- The rounds with the constants l. The number u has a one in each lane. -/
def roundsK {β : Type} (z : β) (m u : Nat) (k : StK → β) (l : List Nat) : StK → β :=
  @List.rec Nat (fun _ => StK → β) k (fun rc _ ih s => settle z (roundK m (Nat.mul rc u) s) ih) l
def callK {β : Type} (z : β) (m u : Nat) (w : List Nat) (s : StK) (k : StK → β) : β :=
  roundsK z m u k constants ⟨w.getD 0 0, w.getD 1 0, w.getD 2 0, w.getD 3 0, w.getD 4 0, w.getD 5 0, w.getD 6 0, w.getD 7 0, w.getD 8 0, w.getD 9 0, w.getD 10 0, w.getD 11 0, w.getD 12 0, w.getD 13 0, w.getD 14 0, w.getD 15 0, 0,
    s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24⟩
def chainK {β : Type} (z : β) (m u : Nat) (k : StK → β) (n : Nat) : List Nat → StK → β :=
  @Nat.rec (fun _ => List Nat → StK → β) (fun w s => callK z m u w s k) (fun _ ih w s => callK z m u (w.take 16) s (ih (w.drop 16))) n
/-- The hash of len words in each lane, at the tag 1. -/
def hashK {β : Type} (z : β) (m u : Nat) (salt : List Nat) (dom len : Nat) (w : List Nat) (k : List Nat → β) : β :=
  chainK z m u (fun s => k [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6]) ((len - 1) / 16) w
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, salt.getD 0 0 * u, salt.getD 1 0 * u, salt.getD 2 0 * u, salt.getD 3 0 * u,
      salt.getD 4 0 * u, salt.getD 5 0 * u, Nat.xor 1 ((dom * 2 ^ 16 + len * 2 ^ 40) % 2 ^ 64) * u, salt.getD 6 0 * u⟩
/-- One level of the tree, where the four children of lane p lie in the lanes p + j n. -/
def levelK {β : Type} (z : β) (salt : List Nat) (dom n : Nat) (D : List Nat) (k : List Nat → β) : β :=
  now (rep 128 18446744073709551615 n) z fun m => now (rep 128 1 n) z fun u =>
    hashK z m u salt dom 28 ([0, 1, 2, 3].flatMap fun j => D.map fun x => Nat.land (Nat.shiftRight x (128 * n * j)) m) k

/-- The members of four lists in turn. -/
def weave (a : List Nat) : List Nat → List Nat → List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat → List Nat → List Nat) (fun _ _ _ => []) (fun x _ ih b c d =>
    x :: b.headD 0 :: c.headD 0 :: d.headD 0 :: ih b.tail c.tail d.tail) a

/-- Four levels over the digests D of 256 nodes end in the digest that v holds in lanes of 64 bits. -/
def upK (salt : List Nat) (dom v : Nat) (D : List Nat) : Bool :=
  levelK false salt dom 64 D fun d1 => levelK false salt dom 16 d1 fun d2 => levelK false salt dom 4 d2 fun d3 => levelK false salt dom 1 d3 fun d4 =>
  Nat.beq (d4.foldr (fun x r => Nat.add (Nat.mod x 18446744073709551616) (Nat.shiftLeft r 64)) 0) v
/-- The node in lane p, among 256. -/
def place (p : Nat) : Nat := 64 * (p % 4) + 16 * (p / 4 % 4) + 4 * (p / 16 % 4) + p / 64
/-- The same, over the digests f 0 to f 255. -/
def blockK (salt : List Nat) (dom : Nat) (f : Nat → Nat) (v : Nat) : Bool :=
  keep false (fun l => sumK (fun p => Nat.shiftLeft (dig 64 (f (place p)) l) (128 * p)) 256 0) 7 0 (upK salt dom v)

/-- The same, over 256 leaves. These are the leaves from 256 b on. -/
def nodeK (F : Form) (H0 H1 : Half) (salt : List Nat) (dom b v : Nat) : Bool :=
  now (rep 128 18446744073709551615 256) false fun m => now (rep 128 2251799813685247 256) false fun t => now (rep 128 1 256) false fun u =>
  let half (H : Half) (h g : Nat) (k : List Nat → Bool) : Bool :=
    now (Reg.point h (64 * (4 * b + g))) false fun z => columnsK false F H m t z fun c => keep false (wordsK H m t z c) 64 0 k
  let group (g : Nat) (k : List Nat → Bool) : Bool := half H0 0 g fun a => half H1 1 g fun c =>
    both false (fun x y => Nat.add x (Nat.shiftLeft y (128 * H0.words))) a c k
  group 0 fun g0 => group 1 fun g1 => group 2 fun g2 => group 3 fun g3 =>
  turn false 8 (weave g0 g1 g2 g3) fun x =>
  hashK false m u salt dom (H0.words + H1.words) (x ++ x.map (Nat.shiftRight · (128 * 256))) (upK salt (dom + 1) v)

/-- Digest b of a table that holds 256 digests in each number. -/
def entryAt (V : List Nat) (b : Nat) : Nat := dig 448 (V.getD (b / 256) 0) (b % 256)
/-- Row c of offset s at place u. -/
def rowAt (T : List (List Nat)) (s c u : Nat) : Nat := now s 0 fun s => now c 0 fun c => dig 24 ((T.getD s []).getD c 0) u
/-- f holds at the n numbers from i on, and at n members of a list with their numbers. -/
def allK (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true) (fun _ ih i => @Bool.rec (fun _ => Bool) false (now (Nat.succ i) false ih) (f i)) n
@[inherit_doc allK]
def walk (f : Nat → Nat → Bool) (n : Nat) : List Nat → Nat → Bool :=
  @Nat.rec (fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun _ ih l i => @List.rec Nat (fun _ => Bool) false (fun x r _ =>
    @Bool.rec (fun _ => Bool) false (now (Nat.succ i) false (ih r)) (now x false (f i))) l) n

end

/-- f holds from a on, below b. -/
def Span (f : Nat → Bool) (a b : Nat) : Prop := ∀ j, a ≤ j → j < b → f j = true
theorem Span.one {f : Nat → Bool} {a : Nat} (h : f a = true) : Span f a (a + 1) := fun j x y => (show j = a by omega) ▸ h
theorem Span.trans {f : Nat → Bool} {a b c : Nat} (h : Span f a b) (k : Span f b c) : Span f a c :=
  fun j x y => (Nat.lt_or_ge j b).elim (h j x) fun z => k j z y

end Aggregate.Honest.Packed
