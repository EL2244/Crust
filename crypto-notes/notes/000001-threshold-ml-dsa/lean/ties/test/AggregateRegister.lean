import AggregateCases
import Refine.Mldsa.Proof.KeccakRound
import Replay.Boxes
/-! DATA FILES HEADER [BYTE]: plays the path of the game with registration on the translated code. It makes the keys of the
named header from their seeds, registers them under the stored salt and weights, compares the header and the identifier with
the stored ones, loads the systems for the header, and runs each case on that list under the identifier that registration gave.
With BYTE, one bit of that byte of the first key is changed. DATA FILES refusals: runs the short lists that Register refuses.
The output is that of AggregateRun. Registration calls the permutation of mldsa about 75 million times, so it runs in a faster
form, which is proved equal to the translated one below. -/
open Aeneas Aeneas.Std Fips204.Keccak Refine.Mldsa Refine.Mldsa.Round
namespace Replay.Keccak

structure Lanes where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64)

@[always_inline, inline] def rotl (x k : UInt64) : UInt64 := x <<< k ||| x >>> (64 - k)
@[always_inline, inline] def chi (a b c : UInt64) : UInt64 := a ^^^ (~~~b &&& c)
def round (s : Lanes) (rc : UInt64) : Lanes :=
  let c0 := s.a0 ^^^ s.a5 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a1 ^^^ s.a6 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a2 ^^^ s.a7 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a3 ^^^ s.a8 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a4 ^^^ s.a9 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let d0 := c4 ^^^ rotl c1 1
  let d1 := c0 ^^^ rotl c2 1
  let d2 := c1 ^^^ rotl c3 1
  let d3 := c2 ^^^ rotl c4 1
  let d4 := c3 ^^^ rotl c0 1
  let b0 := s.a0 ^^^ d0
  let b1 := rotl (s.a6 ^^^ d1) 44
  let b2 := rotl (s.a12 ^^^ d2) 43
  let b3 := rotl (s.a18 ^^^ d3) 21
  let b4 := rotl (s.a24 ^^^ d4) 14
  let b5 := rotl (s.a3 ^^^ d3) 28
  let b6 := rotl (s.a9 ^^^ d4) 20
  let b7 := rotl (s.a10 ^^^ d0) 3
  let b8 := rotl (s.a16 ^^^ d1) 45
  let b9 := rotl (s.a22 ^^^ d2) 61
  let b10 := rotl (s.a1 ^^^ d1) 1
  let b11 := rotl (s.a7 ^^^ d2) 6
  let b12 := rotl (s.a13 ^^^ d3) 25
  let b13 := rotl (s.a19 ^^^ d4) 8
  let b14 := rotl (s.a20 ^^^ d0) 18
  let b15 := rotl (s.a4 ^^^ d4) 27
  let b16 := rotl (s.a5 ^^^ d0) 36
  let b17 := rotl (s.a11 ^^^ d1) 10
  let b18 := rotl (s.a17 ^^^ d2) 15
  let b19 := rotl (s.a23 ^^^ d3) 56
  let b20 := rotl (s.a2 ^^^ d2) 62
  let b21 := rotl (s.a8 ^^^ d3) 55
  let b22 := rotl (s.a14 ^^^ d4) 39
  let b23 := rotl (s.a15 ^^^ d0) 41
  let b24 := rotl (s.a21 ^^^ d1) 2
  ⟨chi b0 b1 b2 ^^^ rc, chi b1 b2 b3, chi b2 b3 b4, chi b3 b4 b0, chi b4 b0 b1,
   chi b5 b6 b7, chi b6 b7 b8, chi b7 b8 b9, chi b8 b9 b5, chi b9 b5 b6,
   chi b10 b11 b12, chi b11 b12 b13, chi b12 b13 b14, chi b13 b14 b10, chi b14 b10 b11,
   chi b15 b16 b17, chi b16 b17 b18, chi b17 b18 b19, chi b18 b19 b15, chi b19 b15 b16,
   chi b20 b21 b22, chi b21 b22 b23, chi b22 b23 b24, chi b23 b24 b20, chi b24 b20 b21⟩
def constants : _root_.Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

@[always_inline, inline] def read (a : Std.Array U64 25#usize) (i : UInt64) (h : i.toNat < 25 := by decide) : UInt64 :=
  lo (get a.list i h).val
@[always_inline, inline] def word (x : UInt64) : U64 := ⟨BitVec.ofNatLT (up x) x.toNat_lt⟩
def load (a : Std.Array U64 25#usize) : Lanes :=
  ⟨read a 0, read a 1, read a 2, read a 3, read a 4, read a 5, read a 6, read a 7, read a 8,
   read a 9, read a 10, read a 11, read a 12, read a 13, read a 14, read a 15, read a 16, read a 17,
   read a 18, read a 19, read a 20, read a 21, read a 22, read a 23, read a 24⟩
def Lanes.list (s : Lanes) : List UInt64 :=
  [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9, s.a10, s.a11, s.a12,
   s.a13, s.a14, s.a15, s.a16, s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24]
def store (s : Lanes) : Std.Array U64 25#usize := .from
  [word s.a0, word s.a1, word s.a2, word s.a3, word s.a4, word s.a5, word s.a6, word s.a7, word s.a8,
   word s.a9, word s.a10, word s.a11, word s.a12, word s.a13, word s.a14, word s.a15, word s.a16, word s.a17,
   word s.a18, word s.a19, word s.a20, word s.a21, word s.a22, word s.a23, word s.a24] rfl
def permute (a : Std.Array U64 25#usize) (n : Usize) : Result (Std.Array U64 25#usize) :=
  if n.val ≤ 24 then .ok (store ((List.range n.val).foldl (fun s i => round s constants[24 - n.val + i]!) (load a)))
  else never fun _ => mldsa.keccak.keccak_p a n

def Lanes.state (s : Lanes) : State := Vector.ofFn fun i => (s.list[i.val]!).toBitVec
theorem lane_state (s : Lanes) (l : ℕ) (h : l < 25) : lane s.state l = (s.list[l]!).toBitVec := by simp [lane, Lanes.state, h]
theorem rotl_bv (x k : UInt64) (h : 0 < k.toNat ∧ k.toNat < 64) : (rotl x k).toBitVec = x.toBitVec.rotateLeft k.toNat := by
  have e : (64 - k).toNat = 64 - k.toNat := sub_word 64 k (by simpa using h.2.le)
  rw [rotl, UInt64.toBitVec_or, shl_bv _ _ h.2, shr_bv _ _ (by omega), e, BitVec.rotateLeft_def, Nat.mod_eq_of_lt h.2]
theorem offsets : ∀ x < 5, ∀ y < 5, offset x y =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14][x + 5 * y]! := by decide +kernel
/-- The lane at column x and row y after theta, rho and pi. -/
def moved (A : State) (x y : ℕ) : Lane :=
  (lane A ((x + 3 * y) % 5 + 5 * x) ^^^ dcol A ((x + 3 * y) % 5)).rotateLeft (offset ((x + 3 * y) % 5) x)
theorem round_at (A : State) (c : Lane) (l : ℕ) (h : l < 25) : lane (Fips204.Keccak.round A c) l =
    moved A (l % 5) (l / 5) ^^^ (~~~moved A ((l % 5 + 1) % 5) (l / 5) &&& moved A ((l % 5 + 2) % 5) (l / 5)) ^^^
      if l = 0 then c else 0 := by
  have e := chi_at (pi (rho (theta A))) (l % 5) (l / 5) (by omega) (by omega)
  rw [prt_at _ _ _ _ (by omega) (by omega) rfl, prt_at _ _ _ _ (by omega) (by omega) rfl, prt_at _ _ _ _ (by omega) (by omega) rfl,
    show l % 5 + 5 * (l / 5) = l by omega] at e
  rw [moved, moved, moved, ← e, Fips204.Keccak.round, iota]
  by_cases z : l = 0
  · subst z; simp [lane]
  · simp [lane, z, h, Vector.getElem_set, Ne.symm z]
theorem turn_none (x : Lane) : x.rotateLeft 0 = x := by
  simp [BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero (Nat.le_refl 64)]
theorem xor_none (x : Lane) : x ^^^ 0 = x := BitVec.xor_zero
theorem round_state (s : Lanes) (c : UInt64) : (round s c).state = Fips204.Keccak.round s.state c.toBitVec := by
  refine lane_ext fun l h => ?_
  rw [round_at _ _ _ h, lane_state _ _ h]
  interval_cases l <;>
    simp (disch := decide) only [moved, dcol, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one,
      parity_lt, lane_state, offsets, Lanes.list, List.getElem!_cons_succ, List.getElem!_cons_zero, round, chi,
      UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, rotl_bv, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte,
      xor_none, turn_none, OfNat.ofNat_ne_zero, one_ne_zero]
theorem constants_bv : ∀ i < 24, constants[i]!.toBitVec = constant i := by decide +kernel
theorem read_bv (a : Std.Array U64 25#usize) (i : UInt64) (h : i.toNat < 25) : (read a i h).toBitVec = (a.val[i.toNat]!).bv := by
  rw [read, List.getElem!_eq_getElem?_getD, ← aval_eq, get_eq a.list i h]
  exact (lo_bv _).trans (BitVec.setWidth_eq _)
theorem load_state (a : Std.Array U64 25#usize) : (load a).state = st a := by
  refine lane_ext fun l h => ?_
  rw [lane_state _ _ h, lane_st _ _ h]
  interval_cases l <;> exact read_bv a _ (by decide)
theorem st_store (s : Lanes) : st (store s) = s.state := by
  refine lane_ext fun l h => ?_
  rw [lane_state _ _ h, lane_st _ _ h, show (store s).val = s.list.map word from Std.Array.from_val ..]
  interval_cases l <;> rfl
theorem st_injective {a b : Std.Array U64 25#usize} (h : st a = st b) : a = b := by
  refine Std.Array.ext _ _ (List.ext_getElem (a.property.trans b.property.symm) fun l ha hb => ?_)
  have e : (a.val[l]).bv = (b.val[l]).bv := by rw [lane_st' a l ha, lane_st' b l hb, h]
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat e)
theorem rounds_state (n k : ℕ) (h : n + k ≤ 24) (s : Lanes) :
    ((List.range k).foldl (fun s i => round s constants[n + i]!) s).state = rounds n k s.state := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, round_state, ih (by omega), rounds_succ, constants_bv _ (by omega)]
@[csimp] theorem permute_eq : @mldsa.keccak.keccak_p = @permute := by
  funext a n
  unfold permute
  split
  · next h =>
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (keccak_p_run a n h)
    refine e.trans (congrArg Result.ok (st_injective ?_))
    rw [hr, st_store, rounds_state _ _ (by omega), load_state, keccakP_form h]
    rfl
  · rfl

end Replay.Keccak

open aggregate_verify Replay
open Lean (Json)

def le64 (n : Nat) : Bytes := (List.range 8).map fun i => (n >>> (8 * i)).toUInt8
def blank (n : Nat) : Slice U8 := bytes (List.replicate n 0)
/-- Key i under a seed of keys. -/
def seeded (seed i : Nat) : Except String Bytes := do
  let xi := array 32#usize (le64 seed ++ le64 i ++ List.replicate 16 0).toByteArray
  let (made, pk, _) ← run (mldsa.sign.keygen .MlDsa65 xi (blank 1952) (blank 4032))
  if made then pure (ofSlice pk).toList else throw "keygen"
deriving instance Repr for key_list.ListError

variable [aggregate_verify.Ext]

def registered (keys : List Bytes) (weight : Nat → Nat) (salt : key_list.Salt) : Except String header.Header := do
  let list ← keys.zipIdx.mapM fun (k, i) =>
    if h : (word (weight i)).val ≠ 0 then pure (array 1952#usize k.toByteArray, ⟨word (weight i), h⟩) else throw "weight"
  match ← run (api.two_layer.register { run := fun _ _ _ => .ok () } (sliceOf list) salt ()) with
  | .Ok r => run r.header
  | .Err (.Duplicate i j) => throw s!"Duplicate({i.val}, {j.val})"
  | .Err (.SameAddress i j) => throw s!"SameAddress({i.val}, {j.val})"
  | .Err e => throw (last e)

def report (runs : List (String × String × (Unit → Except String String))) : IO UInt32 := do
  let mut wrong := 0
  for (label, want, play) in runs do
    let got := match play () with | .ok v => v | .error e => e
    IO.println s!"{if got = want then "pass" else "fail"}\t{label}\t{got}"
    (← IO.getStdout).flush
    if got ≠ want then wrong := wrong + 1
  IO.println s!"cases {runs.length} wrong {wrong}"
  return if wrong = 0 ∧ runs ≠ [] then 0 else 1

def refusals (all : Json) : IO UInt32 :=
  report <| ((items (field all "registrations")).filter fun c => number (field c "n") < 8).map fun c =>
    (text (field c "case"), text (field c "verdict"), fun _ => do
      let keys ← (List.range (number (field c "n"))).mapM (seeded (number (field all "key_seed")))
      let keys := (items (field c "keys")).foldl (init := keys) fun keys x => keys.set (number (item x 0)) <|
        if text (item x 1) = "copy" then keys.getD (number (item x 2)) [] else (List.range 1944).map (·.toUInt8) ++ unhex (item x 2)
      let _ ← registered keys (fun _ => (text (field c "weight")).toNat!) .Hashed
      pure "accept")

def whole (dir : String) (all : Json) (label : String) (flip : Option Nat) : IO UInt32 := do
  let some c := (items (field all "headers")).find? (fun c => text (field c "name") = label) | throw (.userError "no such header")
  let keys ← IO.ofExcept ((List.range (number (field c "n"))).mapM (seeded (number (field all "key_seed"))))
  let keys := flip.elim keys fun i => keys.modify 0 (·.modify i (· ^^^ 1))
  let weights := (items (field c "weights")).map number
  let salt := array 56#usize (unhex (field c "salt_bytes")).toByteArray
  let h ← IO.ofExcept (registered keys (fun i => weights.getD (i % weights.length) 0) (.Drawn salt))
  let (head, id) := (← file dir "header" label, ← file dir "id" label)
  let s ← IO.ofExcept (run (api.two_layer.load_for h))
  let on := (items (field all "cases") ++ items (field all "list_cases")).filter fun x =>
    text (field x (if field x "id" == .null then "header" else "id")) = label
  let cases ← on.mapM (Case.read dir)
  let same (b : Bool) := if b then "same" else "other"
  report <| ("header", "same", fun _ => return same ((ofVec (← run h.to_bytes)).toList = head)) ::
    ("identifier", "same", fun _ => return same ((← run (header.Id.trusted (bytes id))).map (·.val) = some h.id.val)) ::
    cases.map fun c => (c.label, c.want, fun _ => c.under h.id >>= c.play s)

omit [aggregate_verify.Ext] in
def main : List String → IO UInt32
  | dir :: table :: label :: rest => do
    let all ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/cases.json"))
    let X ← shipped table
    if label = "refusals" then @refusals X all else @whole X dir all label (rest[0]?.map (·.toNat!))
  | _ => return 1
