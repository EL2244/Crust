import WordProgramProof.ProfileTest
/-! Writes the events and checks of the key proof's verifier, as Lean's reference gives them, for the compiler of programs. Nothing here is trusted. -/
namespace RowTerms
open TowerProofs ReferenceVerifier SlotPrograms

unsafe def addrImpl {α : Type} (x : α) : USize := ptrAddrUnsafe x
@[implemented_by addrImpl] opaque addr {α : Type} (x : α) : USize

structure St where
  out : Array UInt64 := #[]
  n : Nat := 0
  seen : Std.HashMap USize Nat := {}
  maps : Std.HashMap USize Nat := {}
def q2 (c : Q) : List Nat := let x := BitVec.toNat c; [x % 2 ^ 64, x / 2 ^ 64]
def put (l : List Nat) : StateM St Nat := modifyGet fun s => (s.n, { s with out := l.foldl (·.push ·.toUInt64) s.out, n := s.n + 1 })
/-- records: 0 variable, 1 constant, 2 sum, 3 multiple, 4 Frobenius, 5 map, 6 view, 7 product -/
partial def node (t : Tm) : StateM St Nat := do
  if let some r := (← get).seen[addr t]? then return r
  let r ← match t with
    | .var n => put [0, n]
    | .con c => put (1 :: q2 c)
    | .add a b => do let a ← node a; let b ← node b; put [2, a, b]
    | .sc c a => do let a ← node a; put (3 :: a :: q2 c)
    | .frob j a => do let a ← node a; put [4, a, j]
    | .view m a => do
      let a ← node a
      let k ← match (← get).maps[addr m]? with
        | some k => pure k
        | none => do let k ← put (5 :: (List.range 128).flatMap fun i => q2 (m.getD i 0)); modify fun s => { s with maps := s.maps.insert (addr m) k }; pure k
      put [6, a, k]
    | .dot (.pair a b (.con _)) => do let a ← node a; let b ← node b; put [7, a, b]
    | _ => panic! "term"
  modify fun s => { s with seen := s.seen.insert (addr t) r }
  pure r
/-- kind, lanes, nonce, number, shift, bits, position -/
def event : KeccakPrograms.HI → List Nat
  | .cap a => [0, a.countP (· = none), 0, 0, 0, 0, 0]
  | .stm n => [1, n, 0, 0, 0, 0, 0]
  | .step a _ => let e := (a.getD 16 (some 0)).isNone.toNat; [2, a.countP (· = none) - e, e, 0, 0, 0, 0]
  | .seed _ => [3, 0, 0, 0, 0, 0, 0]
  | .qry x p w .. => [4, w, 0, x.1, x.2.1, x.2.2, p]
  | _ => []
def word (n : UInt64) : ByteArray := ⟨(Array.range 8).map fun i => (n >>> (8 * i).toUInt64).toUInt8⟩
/-- the format constant, the events, the records, the checks -/
def dump (b : ByteArray) : ByteArray := let s := shOf b; let z := (s.body (prOf b) (16, s.ncap)).2.2; let evs := s.evs (prOf b)
  let (r, st) := (z.2.mapM fun | .chk t => node t | _ => panic! "check" : StateM St _).run {}
  (((cidR b).l.map (·.toNat) ++ evs.length :: evs.flatMap event ++ [st.n]).toArray.map (·.toUInt64) ++ st.out ++ (r.length :: r).toArray.map (·.toUInt64)).foldl (· ++ word ·) .empty
end RowTerms
