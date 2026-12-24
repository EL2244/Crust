import LedgerRules.ByteHash
import CircuitAlgebra.InstructionSet
import Forms.KeccakLanes
import Words.Blake2b
/-! For the back end's verifier: BLAKE3 in all modes on bytes, BLAKE2b-256, the field F = K[Y]/(Y^3 + Y + 1) on machine words. -/
namespace LedgerRules.BackendDecider
open LedgerRules.ChainCircuits
abbrev U := UInt64
abbrev Ws := Array U
@[inline] def g8 (b : ByteArray) (lim o : Nat) : U := if o < lim then (b.get! o).toUInt64 else 0
def w64 (b : ByteArray) (lim o : Nat) : U := g8 b lim o ||| g8 b lim (o + 1) <<< 8 ||| g8 b lim (o + 2) <<< 16 ||| g8 b lim (o + 3) <<< 24 ||| g8 b lim (o + 4) <<< 32 ||| g8 b lim (o + 5) <<< 40 ||| g8 b lim (o + 6) <<< 48 ||| g8 b lim (o + 7) <<< 56
def w4 (b : ByteArray) (lim o : Nat) : W4 := ⟨w64 b lim o, w64 b lim (o + 8), w64 b lim (o + 16), w64 b lim (o + 24)⟩
def put (b : ByteArray) (x : U) : ByteArray := (List.range 8).foldl (fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8) b
def bytes (m : Ws) : ByteArray := m.foldl put .empty
def words (b : ByteArray) : Ws := (Array.range (b.size / 8)).map fun i => w64 b b.size (8 * i)
def ws4 (x : W4) : Ws := #[x.a, x.b, x.c, x.d]
def of4 (m : Ws) (o := 0) : W4 := ⟨m[o]!, m[o + 1]!, m[o + 2]!, m[o + 3]!⟩
/-- a call not yet made: counter, length, flags, chaining value, block -/
structure Out where
  (t len fl : Nat)
  (k p q : W4)
def Out.cv (o : Out) : W4 := LedgerRules.ChainCircuits.ByteBridge.cmp o.t.toUInt64 (LedgerRules.ChainCircuits.ByteBridge.lf o.len o.fl) o.k o.p o.q
def Out.root (o : Out) (i : Nat) (r := 8) : Ws := let s := LedgerRules.ChainCircuits.ByteBridge.rnds 7 (LedgerRules.ChainCircuits.ByteBridge.un o.k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, i.toUInt64, LedgerRules.ChainCircuits.ByteBridge.lf o.len (o.fl + r)⟩) (LedgerRules.ChainCircuits.ByteBridge.un o.p o.q)
  let h : W4 := ⟨LedgerRules.ChainCircuits.ByteBridge.pk s.v8 s.v9, LedgerRules.ChainCircuits.ByteBridge.pk s.v10 s.v11, LedgerRules.ChainCircuits.ByteBridge.pk s.v12 s.v13, LedgerRules.ChainCircuits.ByteBridge.pk s.v14 s.v15⟩
  #[LedgerRules.ChainCircuits.ByteBridge.pk s.v0 s.v1 ^^^ h.a, LedgerRules.ChainCircuits.ByteBridge.pk s.v2 s.v3 ^^^ h.b, LedgerRules.ChainCircuits.ByteBridge.pk s.v4 s.v5 ^^^ h.c, LedgerRules.ChainCircuits.ByteBridge.pk s.v6 s.v7 ^^^ h.d, h.a ^^^ o.k.a, h.b ^^^ o.k.b, h.c ^^^ o.k.c, h.d ^^^ o.k.d]
variable (k : W4) (fl : Nat) (b : ByteArray)
def chunk (t lim : Nat) : Nat → Nat → Nat → W4 → Out
  | 0, f, o, c => ⟨t, lim - o, fl + 2 + f, c, w4 b lim o, w4 b lim (o + 32)⟩
  | n + 1, f, o, c => chunk t lim n 0 (o + 64) (Out.cv ⟨t, 64, fl + f, c, w4 b lim o, w4 b lim (o + 32)⟩)
def tree : Nat → Nat → Nat → Out
  | 0, t, lim => chunk fl b t lim ((lim - 1024 * t - 1) / 64) 1 (1024 * t) k
  | h + 1, t, lim => if lim ≤ 1024 * (t + 2 ^ h) then tree h t lim else ⟨0, 64, fl + 4, k, (tree h t (1024 * (t + 2 ^ h))).cv, (tree h (t + 2 ^ h) lim).cv⟩
def xof (n : Nat) : Ws := let o := tree k fl b (b.size / 1024).log2.succ 0 b.size; ((Array.range ((n + 7) / 8)).flatMap (o.root ·)).extract 0 n
def hsh (b : ByteArray) : Ws := xof LedgerRules.ChainCircuits.ByteBridge.IV 0 b 4
def kh (k : W4) (m : Ws) (n := 4) : Ws := xof k 16 (bytes m) n
def dk (c : String) (m : Ws) (n := 4) : Ws := xof (of4 (xof LedgerRules.ChainCircuits.ByteBridge.IV 32 c.toUTF8 4)) 64 (bytes m) n
/-- BLAKE2b, 32 bytes, no key; p = the first word of the personal string; m = whole words, little-endian -/
def b2 (p : U) (m : Ws) : Ws := let y := Words.blake2b 32 p.toBitVec 0 (m.toList.flatMap fun x => (Standards.bytesLE (n := 8) x.toBitVec).toList)
  #[⟨y[0]⟩, ⟨y[1]⟩, ⟨y[2]⟩, ⟨y[3]⟩]
/-! The same function on machine words, for compiled code. The loop counts bytes in one word and needs one block at least. -/
namespace Fast
def iv2 : Ws := #[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
def sig2 : Array Nat := #[0x0123456789abcdef, 0xea489fd61c02b753, 0xb8c052fdae367194, 0x7931dcbe265a40f8, 0x905724afe1bc683d, 0x2c6a0b834d75fe19, 0xc51fed4a0763928b, 0xdb7ec13950f4862a, 0x6fe9b308c2d714a5, 0xa2847615fb9e3cd0]
def loop (p : U) (m : Ws) : Ws := Id.run do
  let mut h := (iv2.modify 0 (· ^^^ 0x01010020)).modify 6 (· ^^^ p); let n := (m.size + 15) / 16; let ro (x r : U) := x >>> r ||| x <<< (64 - r)
  for i in [0:n] do
    let mut v := (h ++ iv2).modify 12 (· ^^^ (8 * min m.size (16 * i + 16)).toUInt64); if i + 1 = n then v := v.modify 14 (~~~·)
    for r in [0:12] do for j in [0:8] do
      let e := j / 4; let a := j % 4; let b := 4 + (a + e) % 4; let c := 8 + (a + 2 * e) % 4; let d := 12 + (a + 3 * e) % 4
      for (u, r1, r2) in [(0, (32 : U), (24 : U)), (1, 16, 63)] do
        v := v.set! a (v[a]! + v[b]! + m.getD (16 * i + sig2[r % 10]! >>> (60 - 8 * j - 4 * u) % 16) 0); v := v.set! d (ro (v[d]! ^^^ v[a]!) r1); v := v.set! c (v[c]! + v[d]!); v := v.set! b (ro (v[b]! ^^^ v[c]!) r2)
    h := h.mapIdx fun j x => x ^^^ v[j]! ^^^ v[j + 8]!
  return h.extract 0 4
def b2 (p : U) (m : Ws) : Ws := if 0 < m.size ∧ m.size < 2 ^ 61 then loop p m else BackendDecider.b2 p m
section
open Standards Standards.Rfc7693 Agree Agree.Blake2b
attribute [local instance] BLAKE2b
theorem block_bytes (m : Array UInt64) (i : Nat) (j : Fin 16) :
    (Agree.Blake2b.block (Lanes.bytes (Lanes.bv m.toList)) i)[j] = (m.getD (16 * i + j) 0).toBitVec := by
  ext z hz
  have := Lanes.getD_bytes (Lanes.bv m.toList) (128 * i + 8 * j + z / 8) (Nat.mod_lt z (show 0 < 8 by omega))
  rw [show (128 * i + 8 * j + z / 8) / 8 = 16 * i + j by omega,
    show 8 * ((128 * i + 8 * j + z / 8) % 8) + z % 8 = z by omega] at this
  simp only [Agree.Blake2b.block, Fin.getElem_fin, Vector.getElem_ofFn, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
    Lanes.testBit_natOfBytesLE, List.getD_eq_getElem?_getD, List.getElem?_take, show z / 8 < 8 by omega, if_true,
    List.getElem?_drop, hz, decide_true, Bool.true_and, List.getElem?_map, Array.getElem?_toList,
    Array.getD_eq_getD_getElem?] at *
  rw [this]; cases m[16 * i + j]? <;> rfl
/-- The twelve rounds on block `i`. -/
def rounds (m : Array UInt64) (i : Nat) (v : Array UInt64) : Array UInt64 :=
  (List.range 12).foldl (init := v) fun v r => (List.range 8).foldl (init := v) fun v j =>
    [(0, (32 : UInt64), (24 : UInt64)), (1, 16, 63)].foldl (init := v) fun v (u, r1, r2) =>
      let a := j % 4; let b := 4 + (a + j / 4) % 4; let c := 8 + (a + 2 * (j / 4)) % 4; let d := 12 + (a + 3 * (j / 4)) % 4
      let v := v.set! a (v[a]! + v[b]! + m.getD (16 * i + sig2[r % 10]! >>> (60 - 8 * j - 4 * u) % 16) 0)
      let v := v.set! d (Agree.Blake2b.ro (v[d]! ^^^ v[a]!) r1)
      let v := v.set! c (v[c]! + v[d]!)
      v.set! b (Agree.Blake2b.ro (v[b]! ^^^ v[c]!) r2)
theorem rounds_eq (m : Array UInt64) (i : Nat) (v : Array UInt64) (hv : v.size = 16) : vec 16 (rounds m i v) =
    (List.range 192).foldl (step (Agree.Blake2b.block (Lanes.bytes (Lanes.bv m.toList)) i)) (vec 16 v) := by
  have table : ∀ r < 12, ∀ j < 8, ∀ u < 2, sig2[r % 10]! >>> (60 - 8 * j - 4 * u) % 16 =
      (order (16 * r + (2 * j + u))).val := by decide +kernel
  have places : ∀ j < 8, j % 4 = (place j 0).val ∧ 4 + ((place j 0).val + j / 4) % 4 = (place j 1).val ∧
      8 + ((place j 0).val + 2 * (j / 4)) % 4 = (place j 2).val ∧
      12 + ((place j 0).val + 3 * (j / 4)) % 4 = (place j 3).val := by decide
  have nest {σ : Type} (f : σ → Nat → σ) (s : σ) : (List.range 192).foldl f s = (List.range 12).foldl (fun s r =>
      (List.range 8).foldl (fun s j => f (f s (16 * r + (2 * j + 0))) (16 * r + (2 * j + 1))) s) s := by
    rw [show List.range 192 = (List.range 12).flatMap fun r => (List.range 8).flatMap fun j =>
      [16 * r + (2 * j + 0), 16 * r + (2 * j + 1)] by decide +kernel]
    simp only [List.foldl_flatMap, List.foldl]
  rw [nest]
  refine (foldl_vec _ (fun v hv r hr => foldl_vec _ (fun v hv j hj => ⟨by simpa using hv, ?_⟩) v hv) v hv).2
  rw [List.mem_range] at hr hj
  obtain ⟨p0, p1, p2, p3⟩ := places j hj
  simp only [List.foldl, step, show ∀ u < 2, (16 * r + (2 * j + u)) / 2 % 8 = j by omega, block_bytes,
    show (16 * r + (2 * j + 0)) % 2 = 0 by omega, show (16 * r + (2 * j + 1)) % 2 = 1 by omega, if_true,
    Nat.one_ne_zero, if_false, ← table r hr j hj, Nat.lt_add_one, Nat.zero_lt_two, p0, p1, p2, p3]
  rw [← vec_half hv _ _ _ _ _ (by omega) (by omega), ← vec_half (by simpa using hv) _ _ _ _ _ (by omega) (by omega)]
  rfl
theorem loop_eq (p : UInt64) (m : Array UInt64) (h : 0 < m.size ∧ m.size < 2 ^ 61) : Lanes.bv (loop p m).toList =
    (chain (personal 32 p.toBitVec 0) (Lanes.bytes (Lanes.bv m.toList))).toList.take 4 := by
  simp only [loop, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ite_pure_yield, bind_pure_comp, map_pure, ← List.range_eq_range']
  have len : (Lanes.bytes (Lanes.bv m.toList)).length = 8 * m.size := by simp [Lanes.length_bytes]
  obtain ⟨h1, h2⟩ := chain_eq (data := Lanes.bytes (Lanes.bv m.toList)) (by omega) (iv := iv2) (by decide) (rounds m)
    (rounds_eq m) ((iv2.modify 0 (· ^^^ 0x01010020)).modify 6 (· ^^^ p)) (by simp [iv2])
  rw [show personal 32 p.toBitVec 0 = vec 8 _ from ?_, ← h2, len,
    show ((m.size + 15) / 16 - 0 + 1 - 1) / 1 = (8 * m.size - 1) / 128 + 1 by omega]
  · rw [len] at h1
    generalize hz : List.foldl _ _ (List.range ((8 * m.size - 1) / 128 + 1)) = z
    generalize hz' : List.foldl _ _ (List.range ((8 * m.size - 1) / 128 + 1)) = z' at h1
    obtain rfl : z = z' := by
      rw [← hz, ← hz']
      refine congrArg (List.foldl · _ _) (funext fun h => funext fun i => ?_)
      rw [show min (8 * m.size) (128 * i + 128) = 8 * min m.size (16 * i + 16) by omega]
      by_cases c : i = (8 * m.size - 1) / 128
      · simp only [if_pos c, if_pos (show i + 1 = (m.size + 15) / 16 by omega)]; rfl
      · have same (v : Array UInt64) : v.modify 14 (fun x => x) = v := by ext1 <;> simp [Array.getElem_modify]
        simp only [if_neg c, if_neg (show ¬ i + 1 = (m.size + 15) / 16 by omega), same]; rfl
    match z, h1 with
    | ⟨[_, _, _, _, _, _, _, _]⟩, _ => rfl
  · rw [vec_modify (by simp [iv2]) 6 (by omega), vec_modify (by simp [iv2]) 0 (by omega),
      show vec 8 iv2 = BLAKE2b.IV by decide]
    ext1 i hi
    simp only [personal, Vector.getElem_set]
    repeat' split
    all_goals first | with_reducible rfl | omega | (subst i; rfl) | skip
    exact (by decide : (0x6a09e667f3bcc908 : BitVec 64) ^^^ 0x01010000 ^^^ 32 = 0x6a09e667f3bcc908 ^^^ 0x01010020)
end
end Fast
@[csimp] theorem b2_eq_fast : @b2 = @Fast.b2 := by
  funext p m
  rw [Fast.b2]; split
  next h =>
    have e := Fast.loop_eq p m h
    rw [Agree.Lanes.bytes, List.flatMap_map] at e
    rw [b2, Words.blake2b_eq]
    change _ = (Agree.Blake2b.chain (Agree.Blake2b.personal ((32 : BitVec 8).setWidth 64) _ _) _).toList.take 4 at e
    generalize Agree.Blake2b.chain _ _ = y, Fast.loop p m = o at e ⊢
    obtain ⟨⟨l⟩, hl⟩ := y
    match l, hl, o, e with
    | [_, _, _, _, _, _, _, _], _, ⟨[_, _, _, _]⟩, e => simp only [Agree.Lanes.bv, List.map, List.take, Vector.toList_mk, List.cons.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e; rfl
  next => rfl
structure F where (a b c : U) deriving DecidableEq, Inhabited
@[noinline] def km (a b : U) : U := RowChecker.kU a b
instance : Add F := ⟨fun x y => ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c⟩⟩
def F.mul (x y : F) : F := let p3 := km x.b y.c ^^^ km x.c y.b; let p4 := km x.c y.c
  ⟨km x.a y.a ^^^ p3, km x.a y.b ^^^ km x.b y.a ^^^ p3 ^^^ p4, km x.a y.c ^^^ km x.b y.b ^^^ km x.c y.a ^^^ p4⟩
instance : Mul F := ⟨F.mul⟩
instance : OfNat F 0 := ⟨⟨0, 0, 0⟩⟩
instance : OfNat F 1 := ⟨⟨1, 0, 0⟩⟩
def F.t (x : F) : TowerField.T := ⟨x.a.toBitVec, x.b.toBitVec, x.c.toBitVec⟩
/-- the product in F is that of the tower field -/
theorem F.t_mul (x y : F) : (x * y).t = TowerField.fmul x.t y.t := by rw [RowChecker.fmul_fast]; rfl
def kf (a : U) : F := ⟨a, 0, 0⟩
def frob : Nat → F → F | 0, x => x | n + 1, x => frob n (x * x)
def inv (x : F) : F := ((List.range 191).foldl (fun (r, s) _ => let s := s * s; (r * s, s)) ((1 : F), x)).1
abbrev Fs := Array F
def sum (n : Nat) (f : Nat → F) : F := n.fold (fun i _ s => s + f i) 0
def prod (n : Nat) (f : Nat → F) : F := n.fold (fun i _ s => s * f i) 1
/-- entry x = product over bits b of r_b or 1 + r_b -/
def eq (r : Fs) : Fs := r.foldl (fun t y => let p := t.map (· * y); (t.zipWith (· + ·) p) ++ p) #[1]
def ten (z : F) (m : Nat) : Fs := (m.fold (fun _ _ (t, z) => (t ++ t.map (· * z), z * z + z)) ((#[1] : Fs), z)).1
def pows (x : F) (n : Nat) : Fs := n.fold (fun _ _ t => t.push (t.back! * x)) #[1]
def lg (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1
#guard hsh "abc".toUTF8 = #[0x33514638acb33764, 0xb58d3a27753bb6ff, 0x03db795d4658c548, 0x859dbdd56c9c35fd]
#guard let x : F := ⟨3, 5, 9⟩; x * inv x = 1
#print axioms F.t_mul
end LedgerRules.BackendDecider
