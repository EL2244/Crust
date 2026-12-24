import Common.Basic
import Common.Hops.Statement.ExpandA
import Common.MLDSA
import Refine.MoulinMajorityFull.Proof.AbsTables
import Refine.MoulinMajorityFull.Proof.FipsShake
import Refine.MoulinMajorityFull.Proof.HashTables
import Refine.MoulinMajorityFull.Proof.Keccak.Spec
import Refine.MoulinMajorityFull.Proof.SpongeClaim
import Refine.MoulinMajorityFull.Proof.SpongeSpec
import Refine.MoulinMajorityFull.Proof.SpongeWitness
import Refine.MoulinMajorityFull.Proof.StreamXof
import Refine.MoulinMajorityFull.Witness.Top.Spec
import Replay.Boxes
import Replay.Kem
import Replay.Sha3Eq
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.HashTypes
import Rust.MoulinMajorityFull.Models.Ring
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Hash
import Rust.Std.Bytes
import MoulinMajority.Model.Bytes.Encoding
import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Proof.ByteEncode
/-! The class of outside functions at the standard tables, in a form that runs, and faster forms of the models of hash.rs.
The output of a sponge runs as a cursor: the state that holds the present block, and a place in it. -/
open Aeneas Aeneas.Std Result MoulinMajority Refine.MoulinMajorityFull Replay.Sha3
open Common Rust
namespace Replay

/-- The rate in lanes, the state, and the place in its block. -/
structure Cur where (n : Nat) (s : St) (off : Nat)
@[noinline] def Cur.out (c : Cur) : Xof := fun i =>
  fin8 ((permute^[(c.off + i) / (8 * c.n)] c.s).byte ((c.off + i) % (8 * c.n)))
structure Quad where (a b c d : Cur)
@[noinline] def Quad.out (q : Quad) (l : Nat) : Xof :=
  if l = 0 then q.a.out else if l = 1 then q.b.out else if l = 2 then q.c.out else if l = 3 then q.d.out else 0

/-! ## Trusted: a function that was made as Cur.out c or Quad.out q shows its c or q -/
@[extern "wr_captured"] unsafe def captured {α β : Type} (f probe : @& α) : Option β := none
def probeCur : Xof := Cur.out ⟨0, .zero, 0⟩
def probeQuad : Nat → Xof := Quad.out ⟨⟨0, .zero, 0⟩, ⟨0, .zero, 0⟩, ⟨0, .zero, 0⟩, ⟨0, .zero, 0⟩⟩
@[inline] unsafe def curOfImpl (x : Xof) : Option {c : Cur // c.out = x} := captured x probeCur
@[inline] unsafe def quadOfImpl (x : Nat → Xof) : Option {q : Quad // q.out = x} := captured x probeQuad
@[implemented_by curOfImpl] def curOf (x : Xof) : Option {c : Cur // c.out = x} := none
@[implemented_by quadOfImpl] def quadOf (x : Nat → Xof) : Option {q : Quad // q.out = x} := none

/-! ## Cursors -/
def steps : Nat → St → St
  | 0, s => s
  | k + 1, s => steps k (permute s)
def Cur.past (c : Cur) (k : Nat) : Cur := ⟨c.n, steps ((c.off + k) / (8 * c.n)) c.s, if c.n = 0 then c.off + k else (c.off + k) % (8 * c.n)⟩
theorem steps_eq : ∀ k s, steps k s = permute^[k] s
  | 0, _ => rfl
  | k + 1, s => by rw [steps, steps_eq k, Function.iterate_succ_apply]
theorem Cur.past_out (c : Cur) (k : Nat) : (c.past k).out = Xof.past c.out k := by
  funext i
  obtain ⟨n, s, off⟩ := c
  simp only [Cur.past, Cur.out, Xof.past, steps_eq]
  split
  · next h => subst h; simp [Nat.add_assoc]
  · next h =>
    have hm : 0 < 8 * n := by omega
    generalize 8 * n = m at hm
    rw [← Function.iterate_add_apply, ← Nat.add_assoc, Nat.mod_add_mod]
    congr 3
    conv_rhs => rw [← Nat.div_add_mod (off + k) m, Nat.add_assoc, Nat.mul_add_div hm]
    omega
def Cur.bytes (c : Cur) (k : Nat) : ByteArray := (squeeze c.n ((c.off + k + 8 * c.n - 1) / (8 * c.n)) c.s .empty).2.extract c.off (c.off + k)
theorem Cur.bytes_eq (c : Cur) (h : c.n ≠ 0) (k : Nat) : toBytes (c.bytes k) = Xof.first c.out k := by
  obtain ⟨n, s, off⟩ := c
  have hm : 0 < 8 * n := by dsimp only at h; omega
  have e (b : ByteArray) (x y : Nat) : view (b.extract x y) = ((view b).drop x).take (y - x) := by
    simp [view, ByteArray.data_extract, List.map_take, List.map_drop]
  have big : off + k ≤ 8 * n * ((off + k + 8 * n - 1) / (8 * n)) := by
    have a := Nat.div_add_mod (off + k + 8 * n - 1) (8 * n)
    have b := Nat.mod_lt (off + k + 8 * n - 1) hm
    omega
  rw [toBytes_eq, Cur.bytes, e, view_squeeze n (by omega), view_empty, List.nil_append]
  dsimp only
  apply List.ext_getElem (by simp [Xof.first]; omega)
  intro i h1 h2
  simp [Xof.first, Cur.out, byte_eq, iterate_eq]
@[noinline] def slowPast (x : Xof) (k i : Nat) : Fin 256 := x (k + i)
def past (x : Xof) (k : Nat) : Xof := match curOf x with
  | some c => (c.1.past k).out
  | none => slowPast x k
def first (x : Xof) (k : Nat) : Bytes := match curOf x with
  | some c => if c.1.n = 0 then (List.range k).map x else toBytes (c.1.bytes k)
  | none => (List.range k).map x
@[csimp] theorem past_eq : @Xof.past = @past := by
  funext x k
  unfold past
  cases curOf x with
  | none => rfl
  | some c => dsimp only; rw [Cur.past_out, c.2]
@[csimp] theorem first_eq : @Xof.first = @first := by
  funext x k
  unfold first
  cases curOf x with
  | none => rfl
  | some c =>
    dsimp only
    split
    · rfl
    · next h => rw [Cur.bytes_eq _ h, c.2]

/-! ## The models of hash.rs -/
section
open moulin_majority_full moulin_majority_full.hash
/-- The bytes of k lanes from lane l on, pushed to a list. -/
def pushBlock (s : St) : (k l : Nat) → {n : Nat} → Data.ListN.ListN U8 n → Data.ListN.ListN U8 (n + 8 * k)
  | 0, _, _, v => v
  | k + 1, l, n, v =>
    let w := s.get l
    let b (x : UInt64) : U8 := ⟨cut 8 (by decide) x⟩
    recast (pushBlock s k (l + 1) (push (push (push (push (push (push (push (push v (b w)) (b (w >>> 8))) (b (w >>> 16))) (b (w >>> 24)))
      (b (w >>> 32))) (b (w >>> 40))) (b (w >>> 48))) (b (w >>> 56)))) (by omega)
@[noinline] def refillSlow (s : hash.Stream) : Result hash.Stream :=
  let held : alloc.vec.Vec U8 := s.held
  ok ⟨⟨s.sponge.out.past held.val.length, 0⟩, alloc.vec.Vec.from (unbytes (s.sponge.out.first held.val.length)) (by simp), 0#usize⟩
def refill (s : hash.Stream) : Result hash.Stream :=
  match s with
  | ⟨⟨out, p⟩, held, a⟩ =>
    match curOf out with
    | some c =>
      if h : c.1.off = 0 ∧ (show alloc.vec.Vec U8 from held).slice.leng = 8 * c.1.n ∧ 0 < c.1.n then
        ok ⟨⟨Cur.out ⟨c.1.n, permute c.1.s, 0⟩, 0⟩,
          (⟨⟨0 + 8 * c.1.n, pushBlock c.1.s c.1.n 0 (shrink (show alloc.vec.Vec U8 from held).slice.list 0 (Nat.zero_le _)),
            by have := (show alloc.vec.Vec U8 from held).slice.bound; omega⟩⟩ : alloc.vec.Vec U8), 0#usize⟩
      else refillSlow ⟨⟨out, p⟩, held, a⟩
    | none => refillSlow ⟨⟨out, p⟩, held, a⟩
theorem list_push {α : Type} {n : Nat} (l : Data.ListN.ListN α n) (x : α) : (push l x).toList = l.toList ++ [x] := toList_ofList ..
theorem list_recast {α : Type} {n m : Nat} (l : Data.ListN.ListN α n) (h : n = m) : (recast l h).toList = l.toList := by
  subst h; rfl
theorem cut_byte (x : UInt64) : (⟨cut 8 (by decide) x⟩ : U8) = Rust.unbyte (fin8 x.toUInt8) := by
  have m : mask 8 = 255 := by decide
  refine congrArg UScalar.mk (BitVec.eq_of_toNat_eq ?_)
  simp only [cut, up, m, BitVec.toNat_ofNatLT, UInt64.toNat_and, BitVec.toNat_ofFin, fin8, UInt64.toNat_toUInt8]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8
theorem list_pushBlock (s : St) : ∀ (k l : Nat) {n : Nat} (v : Data.ListN.ListN U8 n), (pushBlock s k l v).toList =
    v.toList ++ unbytes ((List.range (8 * k)).map fun j => Refine.MoulinMajorityFull.Keccak.Spec.readByte s.vec (8 * l + j))
  | 0, _, _, _ => by simp [pushBlock, unbytes]
  | k + 1, l, n, v => by
    have w := view_pushWord .empty s l
    simp only [pushWord, view_push, view_empty, List.nil_append] at w
    rw [pushBlock, list_recast, list_pushBlock s k, show 8 * (k + 1) = 8 + 8 * k by omega, List.range_add, List.map_append, ← w,
      List.map_map]
    simp only [list_push, cut_byte, unbytes, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    iterate 9 congr 1
    congr 1
    exact List.map_congr_left fun j _ => congrArg _ (by dsimp only; omega)
@[csimp] theorem refill_eq : @hash.Stream.refill = @refill := by
  funext ⟨⟨out, p⟩, held, a⟩
  unfold refill
  dsimp only
  cases curOf out with
  | none => rfl
  | some c =>
    dsimp only
    split
    · next h =>
      obtain ⟨⟨n, s, off⟩, rfl⟩ := c
      obtain ⟨h0, hl, hn⟩ := h
      dsimp only at h0 hl hn ⊢
      subst h0
      have len : (show alloc.vec.Vec U8 from held).val.length = 8 * n := by
        rw [← hl]; exact Data.ListN.ListN_length _
      unfold hash.Stream.refill
      dsimp only
      congr 2
      · rw [len, ← Cur.past_out]
        simp [Cur.past, steps, Nat.div_self (show 0 < 8 * n by omega), show n ≠ 0 by omega]
      · refine congrArg alloc.vec.Vec.mk (Slice.ext _ _ ?_)
        rw [Slice.from_val, len]
        show _ = Data.ListN.ListN.toList _
        rw [list_pushBlock, shrink, toList_ofList, List.take_zero, List.nil_append, Xof.first]
        congr 1
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.1 hj
        simp [Cur.out, byte_eq, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
    · rfl

/-- The cursor of stream l. No function is formed on the way, so that the stream's own function is the one that is read. -/
def laneCur [X : MoulinMajority.Rust.Ext] (s : Slice hash.Stream) (l : Nat) :
    Option {c : Cur // c.out = (s.val[l]?.map (·.sponge.out)).getD (X.calls.shake256 [])} :=
  match s.val[l]? with
  | some x => curOf x.sponge.out
  | none => curOf (X.calls.shake256 [])
def joinFast [X : MoulinMajority.Rust.Ext] (s : Slice hash.Stream) : Result Four :=
  if s.val.length ≤ 4 ∧ ∀ x ∈ s.val, x.sponge.place = 136 then
    match laneCur s 0, laneCur s 1, laneCur s 2, laneCur s 3 with
    | some a, some b, some c, some d => ok ⟨Quad.out ⟨a.1, b.1, c.1, d.1⟩⟩
    | _, _, _, _ => never fun _ => ok ⟨fun l => if l < 4 then (s.val[l]?.map (·.sponge.out)).getD (X.calls.shake256 []) else 0⟩
  else fail .panic
@[csimp] theorem join_eq : @Four.join = @joinFast := by
  funext X s
  unfold Four.join joinFast
  split
  · split
    · next a b c d _ _ _ _ =>
      congr 2
      funext l
      unfold Quad.out
      dsimp only
      rw [a.2, b.2, c.2, d.2]
      rcases l with _ | _ | _ | _ | l <;> simp
    · rfl
  · rfl

/-- Writes k words of the cursor's output at the places i, i + 4 and so on, and gives the cursor after them. -/
def lane {m : Nat} (hm : m < 2 ^ 64) (n : Nat) : (k : Nat) → (s : St) → (l i : Nat) → (k = 0 ∨ i + 4 * (k - 1) < m) →
    Data.ListN.ListN U64 m → Cur × Data.ListN.ListN U64 m
  | 0, s, l, _, _, v => (⟨n, s, 8 * l⟩, v)
  | k + 1, s, l, i, h, v =>
    let v := set v (lo i) (by have : i < m := by omega
                              simp only [lo, UInt64.toNat_ofNat']; rwa [Nat.mod_eq_of_lt (by omega)]) ⟨cut 64 (by decide) (s.get l)⟩
    if l + 1 = n then lane hm n k (permute s) 0 (i + 4) (by omega) v else lane hm n k s (l + 1) (i + 4) (by omega) v
def Cur.aligned (c : Cur) : Bool := c.off % 8 = 0 ∧ c.off < 8 * c.n
def wordsFast (f : Four) (out : Slice U64) : Result (Four × Slice U64) :=
  match out, quadOf f.lanes with
  | ⟨m, v, hb⟩, some q =>
    if q.1.a.aligned && q.1.b.aligned && q.1.c.aligned && q.1.d.aligned then
      have hm : m < 2 ^ 64 := leng_lt ⟨m, v, hb⟩
      let (a, v) := lane hm q.1.a.n (m / 4) q.1.a.s (q.1.a.off / 8) 0 (by omega) v
      let (b, v) := lane hm q.1.b.n (m / 4) q.1.b.s (q.1.b.off / 8) 1 (by omega) v
      let (c, v) := lane hm q.1.c.n (m / 4) q.1.c.s (q.1.c.off / 8) 2 (by omega) v
      let (d, v) := lane hm q.1.d.n (m / 4) q.1.d.s (q.1.d.off / 8) 3 (by omega) v
      ok (⟨Quad.out ⟨a, b, c, d⟩⟩, ⟨m, v, hb⟩)
    else never fun _ => Four.words f ⟨m, v, hb⟩
  | out, none => never fun _ => Four.words f out
theorem lead_out {n l : Nat} (s : St) (h : l < n) : lead (Cur.out ⟨n, s, 8 * l⟩) 8 = (s.get l).toNat := by
  have e (i : Nat) (hi : i < 8) : (Cur.out ⟨n, s, 8 * l⟩ i).val = (s.get l).toNat / 2 ^ (8 * i) % 256 := by
    have a : 8 * l + i < 8 * n := by omega
    simp only [Cur.out, Nat.div_eq_of_lt a, Nat.mod_eq_of_lt a, Function.iterate_zero, id, St.byte]
    rw [show (8 * l + i) / 8 = l by omega, show (8 * l + i) % 8 = i by omega, low _ _ hi]
    simp [Nat.shiftRight_eq_div_pow]
  have := (s.get l).toNat_lt
  simp only [lead, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, e 0 (by omega), e 1 (by omega), e 2 (by omega),
    e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  omega
theorem past_last {n l : Nat} (s : St) (h : l + 1 = n) : Xof.past (Cur.out ⟨n, s, 8 * l⟩) 8 = Cur.out ⟨n, permute s, 8 * 0⟩ := by
  rw [← Cur.past_out]
  have e : 8 * l + 8 = 8 * n := by omega
  simp [Cur.past, e, steps, Nat.div_self (show 0 < 8 * n by omega), show n ≠ 0 by omega]
theorem past_next {n l : Nat} (s : St) (h : l + 1 < n) : Xof.past (Cur.out ⟨n, s, 8 * l⟩) 8 = Cur.out ⟨n, s, 8 * (l + 1)⟩ := by
  rw [← Cur.past_out]
  have e : 8 * l + 8 < 8 * n := by omega
  simp [Cur.past, steps, Nat.div_eq_of_lt e, Nat.mod_eq_of_lt e, show n ≠ 0 by omega, Nat.mul_add]
theorem cut_word (x : UInt64) : cut 64 (by decide) x = BitVec.ofNat 64 x.toNat := by
  have m : mask 64 = -1 := by decide
  refine BitVec.eq_of_toNat_eq ?_
  simp [cut, up, m]
theorem lane_spec {m : Nat} (hm : m < 2 ^ 64) (n : Nat) : ∀ (k : Nat) (s : St) (l i : Nat) (h : k = 0 ∨ i + 4 * (k - 1) < m)
    (v : Data.ListN.ListN U64 m), l < n →
    (lane hm n k s l i h v).1.out = Xof.past (Cur.out ⟨n, s, 8 * l⟩) (8 * k) ∧
    ∀ j, (lane hm n k s l i h v).2.toList[j]? = v.toList[j]?.map fun x =>
      if i ≤ j ∧ (j - i) % 4 = 0 ∧ (j - i) / 4 < k then
        ⟨BitVec.ofNat 64 (lead (Xof.past (Cur.out ⟨n, s, 8 * l⟩) (8 * ((j - i) / 4))) 8)⟩ else x
  | 0, s, l, i, h, v, hl => by simp [lane]
  | k + 1, s, l, i, h, v, hl => by
    have hi : i < m := by omega
    have step (s' : St) (l' : Nat) (hl' : l' < n) (e : Xof.past (Cur.out ⟨n, s, 8 * l⟩) 8 = Cur.out ⟨n, s', 8 * l'⟩) (h') (p) :
        (lane hm n k s' l' (i + 4) h' (set v (lo i) p ⟨cut 64 (by decide) (s.get l)⟩)).1.out =
          Xof.past (Cur.out ⟨n, s, 8 * l⟩) (8 * (k + 1)) ∧
        ∀ j, (lane hm n k s' l' (i + 4) h' (set v (lo i) p ⟨cut 64 (by decide) (s.get l)⟩)).2.toList[j]? = v.toList[j]?.map fun x =>
          if i ≤ j ∧ (j - i) % 4 = 0 ∧ (j - i) / 4 < k + 1 then
            ⟨BitVec.ofNat 64 (lead (Xof.past (Cur.out ⟨n, s, 8 * l⟩) (8 * ((j - i) / 4))) 8)⟩ else x := by
      obtain ⟨a, b⟩ := lane_spec hm n k s' l' (i + 4) h' (set v (lo i) p ⟨cut 64 (by decide) (s.get l)⟩) hl'
      refine ⟨by rw [a, ← e, past_past, show 8 + 8 * k = 8 * (k + 1) by omega], fun j => ?_⟩
      have li : (lo i).toNat = i := by simp only [lo, UInt64.toNat_ofNat']; omega
      rw [b, set, toList_ofList, li, List.getElem?_set, ← e]
      by_cases c : i = j
      · subst c
        have : i < v.toList.length := by rw [Data.ListN.ListN_length]; exact hi
        simp [this, cut_word, lead_out s hl]
      · rw [if_neg c]
        congr 1
        funext x
        by_cases d : i + 4 ≤ j ∧ (j - (i + 4)) % 4 = 0 ∧ (j - (i + 4)) / 4 < k
        · rw [if_pos d, if_pos (by omega), past_past, show 8 + 8 * ((j - (i + 4)) / 4) = 8 * ((j - i) / 4) by omega]
        · rw [if_neg d, if_neg (by omega)]
    rw [lane]
    split
    · next c => exact step _ 0 (by omega) (past_last s c) _ _
    · next c => exact step _ (l + 1) (by omega) (past_next s (by omega)) _ _
theorem aligned_out {c : Cur} (h : c.aligned = true) : c.off / 8 < c.n ∧ Cur.out ⟨c.n, c.s, 8 * (c.off / 8)⟩ = c.out := by
  obtain ⟨n, s, off⟩ := c
  simp only [Cur.aligned, decide_eq_true_eq] at h
  exact ⟨by dsimp only; omega, by rw [show 8 * (off / 8) = off by omega]⟩
@[csimp] theorem words_eq : @Four.words = @wordsFast := by
  funext f ⟨m, v, hb⟩
  unfold wordsFast
  cases quadOf f.lanes with
  | none => rfl
  | some q =>
    dsimp only
    split
    · next h =>
      obtain ⟨q, hq⟩ := q
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb'⟩, hc⟩, hd⟩ := h
      have hm : m < 2 ^ 64 := leng_lt ⟨m, v, hb⟩
      have len : (Slice.val ⟨m, v, hb⟩).length = m := Data.ListN.ListN_length _
      obtain ⟨a1, a2⟩ := lane_spec hm q.a.n (m / 4) q.a.s (q.a.off / 8) 0 (by omega) v (aligned_out ha).1
      generalize lane hm q.a.n (m / 4) q.a.s (q.a.off / 8) 0 _ v = A at a1 a2 ⊢
      obtain ⟨b1, b2⟩ := lane_spec hm q.b.n (m / 4) q.b.s (q.b.off / 8) 1 (by omega) A.2 (aligned_out hb').1
      generalize lane hm q.b.n (m / 4) q.b.s (q.b.off / 8) 1 _ A.2 = B at b1 b2 ⊢
      obtain ⟨c1, c2⟩ := lane_spec hm q.c.n (m / 4) q.c.s (q.c.off / 8) 2 (by omega) B.2 (aligned_out hc).1
      generalize lane hm q.c.n (m / 4) q.c.s (q.c.off / 8) 2 _ B.2 = C at c1 c2 ⊢
      obtain ⟨d1, d2⟩ := lane_spec hm q.d.n (m / 4) q.d.s (q.d.off / 8) 3 (by omega) C.2 (aligned_out hd).1
      generalize lane hm q.d.n (m / 4) q.d.s (q.d.off / 8) 3 _ C.2 = D at d1 d2 ⊢
      rw [(aligned_out ha).2] at a1 a2
      rw [(aligned_out hb').2] at b1 b2
      rw [(aligned_out hc).2] at c1 c2
      rw [(aligned_out hd).2] at d1 d2
      unfold Four.words
      dsimp only
      simp only [len]
      congr 2
      · congr 1
        funext l
        rw [← hq]
        unfold Quad.out
        dsimp only
        rw [a1, b1, c1, d1]
        rcases l with _ | _ | _ | _ | l <;> simp
        rfl
      · refine Slice.ext _ _ ?_
        rw [Slice.from_val]
        refine List.ext_getElem? fun j => ?_
        show _ = D.2.toList[j]?
        rw [d2, c2, b2, a2, List.getElem?_mapIdx]
        show Option.map _ v.toList[j]? = _
        simp only [Option.map_map]
        congr 1
        funext x
        simp only [Function.comp, wordOfFour, ← hq, Quad.out]
        clear a1 a2 b1 b2 c1 c2 d1 d2 len
        have r : 4 * (m / 4) ≤ j ∨ j < 4 * (m / 4) ∧ (j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) := by omega
        have no (i : Nat) (h : 4 * (m / 4) ≤ j ∧ i < 4 ∨ j % 4 ≠ i ∧ i < 4) : ¬ (i ≤ j ∧ (j - i) % 4 = 0 ∧ (j - i) / 4 < m / 4) := by omega
        have yes (i : Nat) (h : j < 4 * (m / 4) ∧ j % 4 = i) : (i ≤ j ∧ (j - i) % 4 = 0 ∧ (j - i) / 4 < m / 4) ∧ (j - i) / 4 = j / 4 := by omega
        rcases r with c | ⟨c, r | r | r | r⟩
        · rw [if_neg (by omega), if_neg (no 3 (by omega)), if_neg (no 2 (by omega)), if_neg (no 1 (by omega)), if_neg (no 0 (by omega))]
        · rw [if_pos c, if_neg (no 3 (by omega)), if_neg (no 2 (by omega)), if_neg (no 1 (by omega)), if_pos (yes 0 ⟨c, r⟩).1, (yes 0 ⟨c, r⟩).2, r]
          rfl
        · rw [if_pos c, if_neg (no 3 (by omega)), if_neg (no 2 (by omega)), if_pos (yes 1 ⟨c, r⟩).1, (yes 1 ⟨c, r⟩).2, r]
          rfl
        · rw [if_pos c, if_neg (no 3 (by omega)), if_pos (yes 2 ⟨c, r⟩).1, (yes 2 ⟨c, r⟩).2, r]
          rfl
        · rw [if_pos c, if_pos (yes 3 ⟨c, r⟩).1, (yes 3 ⟨c, r⟩).2, r]
          rfl
    · rfl

/-- The blocks lane, lane + 4 and so on of the first k rounds, before acc. -/
def laneUp (y : Slice U8) (lane : Nat) (hl : lane < 4) : (k : Nat) → 544 * k ≤ y.leng → Bytes → Bytes
  | 0, _, acc => acc
  | k + 1, h, acc => laneUp y lane hl k (by omega) (bytes (toList (window y.list (136 * (4 * k + lane)) 136 (by omega))) ++ acc)
def lanesFast [X : MoulinMajority.Rust.Ext] (y : Slice U8) (rounds : Usize) : Result (alloc.vec.Vec U8) :=
  if h : 544 * rounds.val ≤ y.leng then
    let a := first (X.calls.shake256 (laneUp y 0 (by decide) rounds.val h [])) 64
    let b := first (X.calls.shake256 (laneUp y 1 (by decide) rounds.val h [])) 64
    let c := first (X.calls.shake256 (laneUp y 2 (by decide) rounds.val h [])) 64
    let d := first (X.calls.shake256 (laneUp y 3 (by decide) rounds.val h [])) 64
    vec ((List.range 8).flatMap fun j => [a, b, c, d].flatMap fun x => (x.drop (8 * j)).take 8)
  else fail .panic
theorem laneUp_eq (y : Slice U8) (lane : Nat) (hl : lane < 4) : ∀ (k : Nat) (h : 544 * k ≤ y.leng) (acc : Bytes),
    laneUp y lane hl k h acc = laneInput (bytes y.val) k lane ++ acc
  | 0, _, _ => by simp [laneUp, laneInput]
  | k + 1, h, acc => by
    rw [laneUp, laneUp_eq y lane hl k, toList, window, toList_ofList, bytes_take, bytes_drop]
    simp [laneInput, List.range_succ, Slice.val]
theorem le_lead : ∀ (n : ℕ) (t : Xof), MoulinMajority.le n (lead t n) = t.first n
  | 0, _ => rfl
  | n + 1, t => by
    have := (t 0).isLt
    rw [Byte.le_succ, first_succ, lead_succ, show ((t 0).val + 256 * lead (t.past 1) n) / 256 = lead (t.past 1) n by omega, le_lead]
    exact congrArg (· :: _) (Fin.ext (by simp))
theorem first_part (t : Xof) {j : Nat} (h : j < 8) : ((t.first 64).drop (8 * j)).take 8 = (t.past (8 * j)).first 8 := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp [Xof.first, Xof.past]
theorem fours {α : Type} (g : Nat → Nat → List α) : ∀ n, ((List.range (4 * n)).flatMap fun j => g (j % 4) (j / 4)) =
    (List.range n).flatMap fun j => g 0 j ++ g 1 j ++ g 2 j ++ g 3 j
  | 0 => rfl
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
    simp only [List.range_succ, List.flatMap_append, fours g n, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      show 4 * n % 4 = 0 by omega, show 4 * n / 4 = n by omega, show (4 * n + 1) % 4 = 1 by omega, show (4 * n + 1) / 4 = n by omega,
      show (4 * n + 1 + 1) % 4 = 2 by omega, show (4 * n + 1 + 1) / 4 = n by omega, show (4 * n + 1 + 1 + 1) % 4 = 3 by omega,
      show (4 * n + 1 + 1 + 1) / 4 = n by omega]
@[csimp] theorem lanes_eq : @lanes = @lanesFast := by
  funext X y rounds
  have len : y.val.length = y.leng := Data.ListN.ListN_length _
  unfold lanes lanesFast
  rw [len]
  split
  · dsimp only
    simp only [laneUp_eq, List.append_nil, ← first_eq, wordOfFour, le_lead]
    refine congrArg vec ((fours (fun l j => ((X.calls.shake256 (laneInput (bytes y.val) rounds.val l)).past (8 * j)).first 8) 8).trans ?_)
    refine List.flatMap_congr fun j hj => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, first_part _ (List.mem_range.1 hj), List.append_nil, List.append_assoc]
  · rfl
end

/-! ## The class -/
open Refine.MoulinMajorityFull.Keccak.Spec (encodeString bytepad)
@[noinline] def digOf (b : ByteArray) : Dig := fun i => fin8 (b.get! i.val)
def hashRun (y : Bytes) : Dig := digOf (sha3_512 (ofBytes y))
def shake256Run (y : Bytes) : Xof := Cur.out ⟨17, absorbed 17 0x1F (ofBytes y), 0⟩
def cshakeRun (N S y : Bytes) : Xof :=
  if N = [] ∧ S = [] then shake256Run y
  else Cur.out ⟨17, absorbed 17 0x04 (pushAll y (ofBytes (Keccak.Spec.bytepad (Keccak.Spec.encodeString N ++ Keccak.Spec.encodeString S) 136))), 0⟩
def gRun (s y : Bytes) : Xof := cshakeRun [] s y
def prfRun (k s y : Bytes) : Xof := cshakeRun (text "KMAC") s (Keccak.Spec.bytepad (Keccak.Spec.encodeString k) 136 ++ y ++ [0, 1])
def decRun (secret ct : Bytes) : MoulinMajority.Coins := coinsOf (kemDecBytes secret ct)
/-- Tables with ML-KEM, on which the standard tables are laid. -/
noncomputable def base : Tables where
  fn f := by cases f <;> exact fun _ => 0
  ora z := by cases z <;> exact 0
  K := mlkem
  valid := kemValid
  hx _ _ := 0
  ux _ := Classical.choice inferInstance
  x128 _ _ := 0
  more _ _ := 0
  align := 0
noncomputable def tables : Tables := Keccak.standard base
/-- The first 1,344 bytes hold 256 values under q, or the input is no input of ExpandA. -/
def long (y : Bytes) : Bool :=
  y.length != 34 || (let b := shake128 (ofBytes y) 1344; 256 ≤ (Common.ExpandA.taken fun i => fin8 (b.get! i.val)).length)
noncomputable def short128 (y : Bytes) : Xof := tables.shake128 y
noncomputable def shake128Run (y : Bytes) : Xof := if long y then Cur.out ⟨21, absorbed 21 0x1F (ofBytes y), 0⟩ else short128 y
/-- The same tables, whose fields without code are read only when they are called. -/
noncomputable def tablesRun : Tables where
  fn f := tables.fn f
  ora z := tables.ora z
  K := { mlkem with dec := decRun }
  valid := kemValid
  hx y := tables.hx y
  ux p := tables.ux p
  x128 y := tables.x128 y
  more f := tables.more f
  align := 0
theorem tablesRun_eq : tablesRun = tables := rfl
theorem out_sponge (n : Nat) (d : UInt8) (m : ByteArray) :
    Cur.out ⟨n, absorbed n d m, 0⟩ = Keccak.sponge (8 * n) (fin8 d) (view m) := by
  funext i; rw [sponge_eq]; simp only [Cur.out, Nat.zero_add]
theorem shake256Run_is (y : Bytes) : shake256Run y = Keccak.shake256 y := by
  rw [shake256Run, out_sponge, view_ofBytes, Keccak.shake256]; rfl
theorem cshakeRun_is (N S y : Bytes) : cshakeRun N S y = Keccak.cshake256 N S y := by
  unfold cshakeRun; rewrite [Keccak.cshake256]
  split
  · exact shake256Run_is y
  · rw [out_sponge, view_pushAll, view_ofBytes]; rfl
theorem hashRun_eq (y : Bytes) : hashRun y = tablesRun.call (.hash y) := by
  rw [tablesRun_eq, show tables.call (.hash y) = Keccak.sha3 y from Keccak.standard_hash base y]
  funext i
  rw [hashRun, digOf, sha3_512_eq, view_ofBytes]
theorem gRun_eq : gRun = tablesRun.gx := by
  funext s y
  rw [tablesRun_eq, show tables.gx s y = _ from Keccak.standard_g base s y, gRun, cshakeRun_is]
theorem prfRun_eq : prfRun = tablesRun.prfx := by
  funext k s y
  rw [tablesRun_eq, show tables.prfx k s y = _ from Keccak.standard_prf base k s y, prfRun, cshakeRun_is, Keccak.kmacxof256]
theorem shake256Run_eq : shake256Run = tablesRun.shake256 := by
  funext y
  rw [tablesRun_eq, show tables.shake256 y = _ from Keccak.standard_shake256 base y, shake256Run_is]
theorem shake128Run_eq : shake128Run = tablesRun.shake128 := by
  funext y
  rw [tablesRun_eq]
  unfold shake128Run
  split
  · next h =>
    rw [out_sponge, view_ofBytes]
    refine ((Keccak.standard_shake128 base y fun p e => ?_).trans (Keccak.shake128_form y)).symm
    have l : y.length = 34 := by rw [e]; simp [Tables.entryBytes]
    simp only [long, l, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h
    have f : (fun i : Fin 1344 => fin8 ((shake128 (ofBytes y) 1344).get! i.val)) = Keccak.entryOut p := by
      funext i
      rw [get_view, shake128_eq, view_ofBytes, Keccak.entryOut, ← e, Xof.first, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt]
      rfl
    exact f ▸ h
  · rfl
/-! ## Trusted: note writes a point that the code asks to a file, if the run is told to, and gives y back -/
@[extern "wr_note"] def note (_kind : UInt8) (_key _label : @& Bytes) (y : Bytes) : Bytes := y
def hashNoted (y : Bytes) : Dig := hashRun (note 1 [] [] y)
def gNoted (s y : Bytes) : Xof := gRun s (note 2 [] s y)
def prfNoted (k s y : Bytes) : Xof := prfRun k s (note 3 k s y)
def shake256Noted (y : Bytes) : Xof := shake256Run (note 4 [] [] y)
def timesRun (a b : Int) : Int := moulin_majority_full.ring.center (a * b)
@[reducible] noncomputable def ext : MoulinMajority.Rust.Ext where
  toTables := tablesRun
  heldTimes := timesRun
  heldLeast := moulin_majority_full.ring.center
  calls := ⟨hashNoted, gNoted, prfNoted, shake256Noted, shake128Run, hashRun_eq, gRun_eq, prfRun_eq, shake256Run_eq, shake128Run_eq⟩
/-- The class that runs is the class of the witnesses of the claims, at the standard tables. -/
theorem ext_eq : ext = TopWitness.extOf tables := by
  have one (X : Tables) (c : Calls X) : c = Calls.of X := by
    obtain ⟨a, b, c, d, e, ha, rfl, rfl, rfl, rfl⟩ := c
    obtain rfl : a = fun y => X.call (.hash y) := funext ha
    rfl
  have two (X Y : Tables) (h : X = Y) (c : Calls X) :
      MoulinMajority.Rust.Ext.mk X timesRun moulin_majority_full.ring.center c = TopWitness.extOf Y := by
    subst h; rw [one X c]; rfl
  exact two _ _ tablesRun_eq _
def plainClasses : List String := ["MoulinMajority.Rust.Ext"]
end Replay
