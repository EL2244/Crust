import LedgerRules.GateAlgebraLemmas
/-! The byte instance: 32-byte words, BLAKE3 of a tag block and words. -/
namespace LedgerRules.ChainCircuits
/-- four little-endian limbs, lowest first -/
structure W4 where (a b c d : UInt64) deriving DecidableEq, Inhabited, Hashable
namespace W4
def toNat (x : W4) : Nat := limbs x.a x.b x.c x.d
def ofNat (n : Nat) : W4 := ⟨.ofNat n, .ofNat (n / 2 ^ 64), .ofNat (n / 2 ^ 128), .ofNat (n / 2 ^ 192)⟩
def lt (x y : W4) : Bool :=
  if x.d = y.d then if x.c = y.c then if x.b = y.b then x.a < y.a else x.b < y.b else x.c < y.c else x.d < y.d
def z : W4 := ⟨0, 0, 0, 0⟩
def bytes (x : W4) : List UInt8 := [x.a, x.b, x.c, x.d].flatMap fun v => (List.range 8).map fun i => (v >>> UInt64.ofNat (8 * i)).toUInt8
theorem toNat_lt (x : W4) : x.toNat < 2 ^ 256 := by
  have := x.a.toNat_lt; have := x.b.toNat_lt; have := x.c.toNat_lt; have := x.d.toNat_lt; simp only [toNat, limbs]; omega
theorem ofNat_toNat (x : W4) : ofNat x.toNat = x := by
  obtain ⟨a, b, c, d⟩ := x
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  simp only [ofNat, toNat, limbs, mk.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
theorem toNat_ofNat {n} (h : n < 2 ^ 256) : (ofNat n).toNat = n := by
  simp only [ofNat, toNat, limbs, UInt64.toNat_ofNat']; omega
theorem toNat_inj {x y : W4} (h : x.toNat = y.toNat) : x = y := by rw [← ofNat_toNat x, h, ofNat_toNat]
theorem lt_iff (x y : W4) : lt x y = decide (x.toNat < y.toNat) := by
  have := x.a.toNat_lt; have := x.b.toNat_lt; have := x.c.toNat_lt; have := y.a.toNat_lt; have := y.b.toNat_lt; have := y.c.toNat_lt
  simp only [lt, toNat, limbs, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt]
  repeat' split
  all_goals (apply decide_eq_decide.2; omega)
end W4
def hex (l : List UInt8) : String := .ofList (l.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

namespace ByteBridge
structure S where (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : UInt32)
@[inline] def ror (x k : UInt32) : UInt32 := x >>> k ||| x <<< (32 - k)
@[inline] def gU (a b c d x y : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := a + b + x; let d1 := ror (d ^^^ a1) 16; let c1 := c + d1; let b1 := ror (b ^^^ c1) 12
  let a3 := a1 + b1 + y; let d2 := ror (d1 ^^^ a3) 8; let c2 := c1 + d2
  (a3, ror (b1 ^^^ c2) 7, c2, d2)
@[inline] def rnd (s m : S) : S :=
  let a := gU s.v0 s.v4 s.v8 s.v12 m.v0 m.v1; let b := gU s.v1 s.v5 s.v9 s.v13 m.v2 m.v3
  let c := gU s.v2 s.v6 s.v10 s.v14 m.v4 m.v5; let d := gU s.v3 s.v7 s.v11 s.v15 m.v6 m.v7
  let e := gU a.1 b.2.1 c.2.2.1 d.2.2.2 m.v8 m.v9; let f := gU b.1 c.2.1 d.2.2.1 a.2.2.2 m.v10 m.v11
  let g := gU c.1 d.2.1 a.2.2.1 b.2.2.2 m.v12 m.v13; let h := gU d.1 a.2.1 b.2.2.1 c.2.2.2 m.v14 m.v15
  ⟨e.1, f.1, g.1, h.1, h.2.1, e.2.1, f.2.1, g.2.1, g.2.2.1, h.2.2.1, e.2.2.1, f.2.2.1, f.2.2.2, g.2.2.2, h.2.2.2, e.2.2.2⟩
@[inline] def prm (m : S) : S := ⟨m.v2, m.v6, m.v3, m.v10, m.v7, m.v0, m.v4, m.v13, m.v1, m.v11, m.v12, m.v5, m.v9, m.v14, m.v15, m.v8⟩
def rnds : Nat → S → S → S
  | 0, s, _ => s
  | n + 1, s, m => rnds n (rnd s m) (prm m)
@[inline] def lo (x : UInt64) : UInt32 := x.toUInt32
@[inline] def hi (x : UInt64) : UInt32 := (x >>> 32).toUInt32
@[inline] def pk (l h : UInt32) : UInt64 := l.toUInt64 ||| h.toUInt64 <<< 32
@[inline] def un (x y : W4) : S := ⟨lo x.a, hi x.a, lo x.b, hi x.b, lo x.c, hi x.c, lo x.d, hi x.d, lo y.a, hi y.a, lo y.b, hi y.b, lo y.c, hi y.c, lo y.d, hi y.d⟩
def IV : W4 := ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB⟩
/-- compression, low half: counter, length + 2^32 flags, chaining value, block -/
def cmp (t lf : UInt64) (k p q : W4) : W4 :=
  let s := rnds 7 (un k ⟨IV.a, IV.b, t, lf⟩) (un p q)
  ⟨pk (s.v0 ^^^ s.v8) (s.v1 ^^^ s.v9), pk (s.v2 ^^^ s.v10) (s.v3 ^^^ s.v11), pk (s.v4 ^^^ s.v12) (s.v5 ^^^ s.v13), pk (s.v6 ^^^ s.v14) (s.v7 ^^^ s.v15)⟩
def cmpF (t lf : UInt64) (k p q : W4) : W4 :=
  let m0 := un p q; let m1 := prm m0; let m2 := prm m1; let m3 := prm m2; let m4 := prm m3; let m5 := prm m4
  let s := rnd (rnd (rnd (rnd (rnd (rnd (rnd (un k ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, t, lf⟩) m0) m1) m2) m3) m4) m5) (prm m5)
  ⟨pk (s.v0 ^^^ s.v8) (s.v1 ^^^ s.v9), pk (s.v2 ^^^ s.v10) (s.v3 ^^^ s.v11), pk (s.v4 ^^^ s.v12) (s.v5 ^^^ s.v13), pk (s.v6 ^^^ s.v14) (s.v7 ^^^ s.v15)⟩
@[csimp] theorem cmp_fast : @cmp = @cmpF := by funext t f k p q; simp only [cmp, cmpF, rnds, IV]
def lf (n fl : Nat) : UInt64 := .ofNat (n + 2 ^ 32 * fl)
@[inline] def lfF (n fl : Nat) : UInt64 := .ofNat n + 4294967296 * .ofNat fl
@[csimp] theorem lf_fast : @lf = @lfF := by funext n fl; simp [lf, lfF, UInt64.ofNat_add, UInt64.ofNat_mul]
/-- one chunk: e = flags of the last block (2, or 10 at the root), f = 1 on the first block -/
def chunk (t : UInt64) (e : Nat) : Nat → W4 → List W4 → W4
  | f, k, [] => cmp t (lf 0 (e + f)) k .z .z
  | f, k, [a] => cmp t (lf 32 (e + f)) k a .z
  | f, k, [a, b] => cmp t (lf 64 (e + f)) k a b
  | f, k, a :: b :: l => chunk t e 0 (cmp t (lf 64 f) k a b) l
/-- r = 8 at the root -/
def tree : Nat → Nat → Nat → List W4 → W4
  | 0, t, r, xs => chunk (.ofNat t) (2 + r) 1 IV xs
  | h + 1, t, r, xs => if xs.length ≤ 32 * 2 ^ h then tree h t r xs else
      cmp 0 (lf 64 (4 + r)) IV (tree h t 0 (xs.take (32 * 2 ^ h))) (tree h (t + 2 ^ h) 0 (xs.drop (32 * 2 ^ h)))
/-- BLAKE3 of a string of words -/
def hash (xs : List W4) : W4 := tree xs.length.log2 0 8 xs
theorem tree_short {xs : List W4} (l : xs.length ≤ 32) (h t r) : tree h t r xs = chunk (.ofNat t) (2 + r) 1 IV xs := by
  induction h with
  | zero => rfl
  | succ h ih => have := Nat.two_pow_pos h; rw [tree, ite_eq_left (by omega), ih]
end ByteBridge

/-- tag block, 64 B: a fixed domain string, mode (0 for a list of words), role, net; chain id -/
def tagBlock (net : UInt64) (chid : W4) (mode : UInt64) (t : Nat) : List W4 := [⟨0x00687361682d7170, mode, .ofNat t, net⟩, chid]
variable (net : UInt64) (chid : W4)
def hashT (t : Nat) (xs : List W4) : W4 := ByteBridge.hash (tagBlock net chid 0 t ++ xs)
/-- chaining value after the tag block -/
def tagCv (t : Nat) : W4 := ByteBridge.cmp 0 (ByteBridge.lf 64 1) ByteBridge.IV ⟨0x00687361682d7170, 0, .ofNat t, net⟩ chid
theorem hashT_short {t xs} (a : xs ≠ []) (b : xs.length ≤ 30) : hashT net chid t xs = ByteBridge.chunk 0 10 0 (tagCv net chid t) xs := by
  rw [hashT, ByteBridge.hash, ByteBridge.tree_short (by simp [tagBlock]; omega)]
  cases xs with
  | nil => exact (a rfl).elim
  | cons => rfl
def numW (k : Int) : W4 := .ofNat (k % 2 ^ 256).toNat
def numF (k : Int) : W4 := if 0 ≤ k ∧ k < 4611686018427387904 then ⟨.ofNat k.toNat, 0, 0, 0⟩ else numW k
theorem numF_eq (k) : numF k = numW k := by
  unfold numF; split
  · simp only [numW, W4.ofNat, W4.mk.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_zero]; omega
  · rfl
/-- The byte instance -/
def opsB : Ops W4 where
  H := hashT net chid
  num := numW
  lt := W4.lt
/-- the same, with the tag blocks' chaining values cached -/
def opsF : Ops W4 := let tab := (Array.range 256).map (tagCv net chid)
  { opsB net chid with
    num := numF
    H := fun t xs => match tab[t]? with
      | some k => if xs ≠ [] ∧ xs.length ≤ 30 then ByteBridge.chunk 0 10 0 k xs else hashT net chid t xs
      | none => hashT net chid t xs }
@[csimp] theorem opsB_fast : @opsB = @opsF := by
  funext net chid; simp only [opsB, opsF, Ops.mk.injEq, and_true]
  refine ⟨?_, (funext numF_eq).symm⟩
  funext t xs; split
  · next k e =>
    split
    · next h =>
      obtain ⟨i, a, rfl⟩ := Option.map_eq_some_iff.1 (Array.getElem?_map ▸ e)
      obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.1 a
      rw [hashT_short _ _ h.1 h.2, Array.getElem_range]
    · rfl
  · rfl
def low (x : W4) : UInt64 := x.a

theorem num_toNat (x : W4) : (opsB net chid).num (x.toNat : Nat) = x := by
  have := x.toNat_lt
  have e : Int.toNat ((x.toNat : Int) % 2 ^ 256) = x.toNat := by omega
  exact (congrArg W4.ofNat e).trans x.ofNat_toNat
theorem pk_eq (a b c d) : (val (opsB net chid)).pk a b c d = ⟨a, b, c, d⟩ := num_toNat net chid ⟨a, b, c, d⟩
theorem num_inj {m n : Nat} (hm : m < 2 ^ 256) (hn : n < 2 ^ 256) (h : (opsB net chid).num m = (opsB net chid).num n) : m = n := by
  rw [← W4.toNat_ofNat hm, ← W4.toNat_ofNat hn, num_toNat, num_toNat] at h
  rw [← W4.toNat_ofNat hm, h, W4.toNat_ofNat hn]
theorem lt_irr (a) : (opsB net chid).lt a a = false := by simp [opsB, W4.lt_iff]
theorem lt_tr (a b c) : (opsB net chid).lt a b = true → (opsB net chid).lt b c = true → (opsB net chid).lt a c = true := by
  simp only [opsB, W4.lt_iff, decide_eq_true_eq]; omega
theorem lt_tot (a b) (h : a ≠ b) : (opsB net chid).lt a b = true ∨ (opsB net chid).lt b a = true := by
  have : a.toNat ≠ b.toNat := fun e => h (W4.toNat_inj e)
  simp only [opsB, W4.lt_iff, decide_eq_true_eq]; omega
/-- the hashed string fixes net, chain id, mode, role and words (for bytes: input_inj) -/
theorem tag_inj {n n' p p' m m' t t' xs ys} (a : t < 2 ^ 64) (b : t' < 2 ^ 64)
    (h : tagBlock n p m t ++ xs = tagBlock n' p' m' t' ++ ys) : n = n' ∧ p = p' ∧ m = m' ∧ t = t' ∧ xs = ys := by
  simp only [tagBlock, List.cons_append, List.nil_append, List.cons.injEq, W4.mk.injEq, true_and] at h
  have := UInt64.toNat_inj.2 h.1.2.1
  simp only [UInt64.toNat_ofNat'] at this
  exact ⟨h.1.2.2, h.2.1, h.1.1, by omega, h.2.2⟩

end LedgerRules.ChainCircuits
