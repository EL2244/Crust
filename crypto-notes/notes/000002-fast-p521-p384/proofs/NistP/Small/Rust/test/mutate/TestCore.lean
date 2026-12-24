import NistP.Edge.Core
/-! Pieces of code with the value that Core.lean's comments give them, or none; and pairs of runs that have to show different things.  Prints ok, or the first that fails. -/
open NistP.Edge
def u : Ty := ⟨64, false, true⟩
def s8 : Ty := ⟨8, true, false⟩
def k := Code.num
def call (f : String) (l : List Code) : Code := .call (.fn f) (l.foldr .arg .nil)
def on (p : Code) (i : Nat) : Code := .step 1 u p (k i)
def seqs : List Code → Code | [] => .unset | [a] => a | a :: r => .seq a (seqs r)
/-- Variable 0 points to 32 bytes at the address 4096, which hold 1, 2, ..; variable 1 to 32 bytes aligned to 8 without an address; 2 to 4 are free. -/
def go (c : Code) (fuel := 50) (p : Ptr := ⟨1, 0, 32, 0⟩) : Option (Val × List Event) :=
  let P : Program := ⟨[("f", ⟨2, 5, .ret c⟩), ("id", ⟨1, 1, .ret (.get 0)⟩), ("no", ⟨1, 1, .ret (k 3)⟩), ("own", ⟨0, 1, .ret (.alloca (k 8))⟩), ("scoped", ⟨0, 1, .scope 0 (k 8) 8 (.ret (.get 0))⟩), ("out", ⟨0, 0, .brk⟩),
    ("few", ⟨2, 1, .ret (k 1)⟩), ("far", ⟨1, 2, .seq (.set 2 (k 1)) (.ret (k 1))⟩), ("deep", ⟨0, 0, .seq (call "deep" []) (.ret (k 1))⟩), ("keep", ⟨1, 2, .scope 1 (k 8) 8 (.seq (.store 8 (.get 0) (.get 1)) (.ret (k 1)))⟩),
    ("keep'", ⟨1, 2, .scope 1 (k 8) 8 (seqs [.store 8 (.get 1) (.get 1), .copy false (.get 0) (.get 1) (k 8), .ret (k 1)])⟩), ("void", ⟨0, 0, .unset⟩)], [(8, [.val 8 (.int 7), .pad 2])]⟩
  let bytes := (Array.range 32).map fun i => Cell.byte (.ofNat (i + 1))
  match run P (fun f _ m => if f == "x" then some (.int 9, m) else none) fuel "f" [.ptr p, .ptr ⟨2, 0, 32, 0⟩] ⟨#[], #[⟨((Init.val 8 (.int 7)).cells ++ (Init.pad 2).cells).toArray, false, 8, none⟩, ⟨bytes, true, 1, some 4096⟩, ⟨bytes, true, 8, none⟩, ⟨bytes, true, 1, some 8193⟩], []⟩ with
  | some (.ok v, s) => some (v, s.seen) | _ => none
def a := Code.get 0
def b := Code.get 1
def then1 (c : Code) : Code := .seq c (k 1)
def part (o n : Nat) : Code := .narrow (on b o) (k n)
def cases : List (Code × Option Nat) := [
  (.load 2 (on a 2), some 0x403), (.load 2 (on a 1), none), (.load 4 (on a 2), none), (.load 8 (on b 4), none), (.load 8 (on b 8), some 0x100f0e0d0c0b0a09), (.load 16 b, none), (.load 1 (on b 32), none), (then1 (on b 32), some 1), (then1 (on b 33), none),
  (then1 (.step (-1) u b (k 1)), none), (.load 1 (.step (-1) u (on b 4) (k 1)), some 4), (.load 1 (.step 1 s8 (on b 4) (k 255)), some 4), (then1 (.step (-1) u (part 8 8) (k 1)), none), (then1 (on (part 8 8) 9), none), (.load 1 (on (part 8 8) 7), some 16),
  (.load 1 (on (part 8 8) 8), none), (then1 (part 8 25), none), (then1 (part 8 24), some 1), (then1 (.narrow (on (part 8 8) 4) (k 5)), none), (.span (.narrow (on (part 8 8) 4) (k 4)), some 4), (.span (on b 5), some 27), (.load 8 (.narrow (on (part 8 16) 8) (k 8)), some 0x1817161514131211),
  (.toInt (on a 5), some 4101), (.toInt (on (.narrow (on a 4) (k 8)) 1), some 4101), (.toInt b, none), (.load 4 (on (.toPtr (k 8193)) 3), some 0x07060504), (.load 4 (on (.toPtr (k 8193)) 1), none), (.load 1 (.toPtr (k 4096)), some 1), (.load 1 (.toPtr (k 4127)), some 32), (then1 (.toPtr (k 4128)), none), (then1 (.toPtr (k 4095)), none), (then1 (.toPtr (k 0)), none),
  (.load 1 (.step (-1) u (.toPtr (k 4097)) (k 1)), some 1), (.span (.toPtr (k 4100)), some 28),
  (then1 (.copy false b (on b 4) (k 8)), none), (then1 (.copy false (on b 4) b (k 8)), none), (then1 (.copy false (on b 8) b (k 8)), some 1), (then1 (.copy false b (on b 8) (k 8)), some 1), (.seq (.copy true (on b 1) b (k 8)) (.load 1 (on b 8)), some 8),
  (then1 (.copy false (on (part 8 16) 4) (on b 16) (k 8)), none), (then1 (.copy false (on b 16) (on (part 8 16) 4) (k 8)), none), (then1 (.copy false (on b 8) (on (part 8 16) 8) (k 8)), some 1), (then1 (.copy false (on (part 8 16) 8) (on b 8) (k 8)), some 1),
  (.seq (.copy false (on a 1) (on b 3) (k 1)) (.load 1 (on a 1)), some 4), (then1 (.copy false (.glob 0) b (k 1)), none), (then1 (.apart b (k 8) (on b 7) (k 1)), none), (then1 (.apart b (k 8) (on b 8) (k 1)), some 1), (then1 (.apart (on b 8) (k 1) b (k 9)), none), (then1 (.apart a (k 8) b (k 8)), some 1),
  (.seq (.fill (on b 1) (k 0x1ff) (k 2)) (.load 4 b), some 0x04ffff01), (then1 (.fill (on b 31) (k 0) (k 2)), none), (then1 (.probe 1 (on b 32)), none), (then1 (.probe 8 (on b 4)), none), (.load 8 (.glob 0), some 7), (.load 1 (on (.glob 0) 8), none), (then1 (.glob 4), none), (then1 (.store 1 (.glob 0) (k 1)), none),
  -- pointers in memory, and the ends of objects
  (.seq (.store 8 b a) (.load 1 (.load 8 b)), some 1), (then1 (.store 8 a b), none), (.seq (.store 8 b b) (.load 1 (on (.load 8 b) 8)), some 9), (then1 (.store 4 b a), none), (then1 (.store 8 b .unset), none), (.seq (.store 8 b a) (then1 (.load 4 b)), none), (.seq (.store 8 b a) (then1 (.load 1 (on b 1))), none),
  (seqs [.store 8 b a, .store 1 (on b 7) (k 0), .load 8 b, k 1], none), (seqs [.store 8 b a, .store 8 (on b 8) a, .copy true b (on b 1) (k 8), .load 8 b, k 1], none),
  (then1 (call "id" [call "own" []]), none), (then1 (call "id" [call "scoped" []]), none), (seqs [.set 2 (call "own" []), .alloca (k 8), .get 2, k 1], none), (seqs [.scope 2 (k 8) 8 (.set 3 (.get 2)), .get 3, k 1], none), (seqs [.scope 2 (k 8) 8 (.set 3 b), .load 1 (.get 3)], some 1),
  (seqs [.set 3 (.scope 2 (k 8) 8 (.get 2)), .get 3, k 1], none), (call "keep" [b], none), (call "keep'" [b], none), (seqs [.scope 2 (k 8) 8 .unset, .load 1 b], some 1), (.scope 2 (k 8) 4 (then1 (.store 8 (.get 2) (k 1))), none), (.scope 2 (k 8) 8 (.load 8 (.get 2)), none),
  (.scope 2 (k 8) 8 (then1 (on (.get 2) 9)), none), (then1 (.store 16 (.alloca (k 16)) (k 1)), some 1), (then1 (.store 32 (.alloca (k 32)) (k 1)), none), (then1 (.store 1 (on (.alloca (k 3)) 3) (k 1)), none),
  -- variables, calls, jumps
  (.get 2, none), (.get 5, none), (then1 (.set 5 (k 1)), none), (.set 4 (k 6), some 6), (call "far" [k 1], none), (call "few" [k 1, k 2], none), (call "id" [], none), (call "id" [k 1, k 2], none), (call "no" [.unset], none), (call "no" [call "void" []], none), (then1 (call "out" []), none), (call "deep" [], none),
  (call "x" [], some 9), (then1 (call "y" []), none), (then1 (.call (k 1) .nil), none), (then1 (.call (.fn "void") (k 1)), none), (then1 (.loop .unset .unset), none), (.ite .unset (k 1) (k 2), none), (.ite a (k 1) (k 2), some 1), (.ite (.fn "x") (k 1) (k 2), some 1), (then1 .stop, none), (then1 .nil, none), (then1 (.arg (k 1) .nil), none),
  (seqs [.set 2 (k 0), .loop (.seq (.ite (.bin .lt u (.get 2) (k 3)) .cont .brk) .stop) (.set 2 (.bin .add u (.get 2) (k 1))), .get 2], some 3), (seqs [.set 2 (k 5), call "id" [k 1], .get 2], some 5), (.bin .add u a (k 1), none), (.cast u u a, none), (.load 1 (k 4096), none),
  -- numbers
  (.bin .mod s8 (k 128) (k 255), none), (.bin .div s8 (k 128) (k 255), none), (.bin .mod s8 (k 249) (k 2), some 255), (.bin .mod s8 (k 200) (k 1), some 0), (.bin .div s8 (k 249) (k 2), some 253), (.bin .mod u (k 1) (k 0), none), (.bin .shl s8 (k 255) (k 1), none), (.bin .shl s8 (k 64) (k 1), none), (.bin .shl s8 (k 32) (k 1), some 64),
  (.bin .shl ⟨8, true, true⟩ (k 255) (k 1), some 254), (.bin .shr s8 (k 128) (k 7), some 255), (.bin .shr s8 (k 1) (k 8), none), (.bin .gt s8 (k 255) (k 1), some 0), (.bin .gt s8 (k 1) (k 255), some 1), (.bin .ge s8 (k 255) (k 1), some 0), (.bin .ge s8 (k 1) (k 255), some 1), (.bin .ge s8 (k 1) (k 1), some 1), (.bin .gt s8 (k 1) (k 1), some 0),
  (.bin .le s8 (k 255) (k 1), some 1), (.bin .le s8 (k 1) (k 255), some 0), (.bin .clz u (k 1) (k 0), some 63), (.bin .clz u (k (2 ^ 63)) (k 0), some 0), (.bin .clz s8 (k 16) (k 0), some 3), (.bin .clz u (k 0) (k 0), none), (.bin .ctz u (k 0) (k 0), none), (.bin .ctz u (k 8) (k 0), some 3)]
/-- Pointers that claim more than their block has, or a block that is not there. -/
def forged : List Ptr := [⟨1, 0, 33, 0⟩, ⟨7, 0, 32, 0⟩, ⟨1, 1, 32, 0⟩]
def differ : List (Code × Code) := [.div, .mod].flatMap (fun o => [(.bin o u (k 4) (k 3), .bin o u (k 5) (k 3)), (.bin o u (k 4) (k 3), .bin o u (k 4) (k 4))]) ++ [.shl, .shr].map (fun o => (.bin o u (k 0) (k 1), .bin o u (k 0) (k 2))) ++
  [.lt, .le, .gt, .ge].map (fun o => (.bin o u (k 0) (k 1), .bin o u (k 1) (k 0))) ++ [.eq, .ne].map (fun o => (.bin o u (k 0) (k 1), .bin o u (k 1) (k 1))) ++ [.ctz, .clz].map (fun o => (.bin o u (k 5) (k 0), .bin o u (k 7) (k 0))) ++
  [(.ite (k 0) (k 1) (k 1), .ite (k 1) (k 1) (k 1)), (.load 1 a, .load 1 b), (.load 1 a, .load 1 (on a 1)), (.load 1 a, .load 2 a), (.store 1 a (k 1), .store 1 b (k 1)), (.store 1 a (k 1), .store 1 (on a 1) (k 1)), (.store 1 a (k 1), .store 2 a (k 1)),
   (.probe 1 a, .probe 1 (on a 1)), (.copy true a b (k 1), .copy true a (on b 1) (k 1)), (.copy true a b (k 1), .copy true (on a 1) b (k 1)), (.fill a (k 0) (k 1), .fill a (k 0) (k 2)), (.alloca (k 1), .alloca (k 2)), (.scope 2 (k 1) 1 (k 1), .scope 2 (k 2) 1 (k 1)),
   (call "id" [k 3], call "no" [k 3]), (call "x" [k 1], call "x" [k 2]), (.seq (.load 1 a) (.load 1 b), .seq (.load 1 b) (.load 1 a))]

#eval show IO Unit from do
  let v (c : Code) := (go c).map (·.1)
  let wrong := cases.zipIdx.filter (fun c => (v c.1.1).isSome && v c.1.1 != c.1.2.map .int) |>.map (·.2)
  let loose := forged.filter fun p => (go (then1 (.probe 1 a)) 50 p).isSome || (go (then1 (.fill a (k 0) (k 1))) 50 p).isSome || p.lo == 1 && (go (then1 (.narrow a (k 1))) 50 p).isSome
  let alike := differ.zipIdx.filter (fun c => (go c.1.1).isSome && (go c.1.1).map (·.2) == (go c.1.2).map (·.2)) |>.map (·.2)
  let shy := cases.zipIdx.filter (fun c => (v c.1.1).isNone && c.1.2.isSome) |>.map (·.2)
  IO.println (if !wrong.isEmpty then s!"wrong core {wrong}" else if !loose.isEmpty then "wrong core forged" else if !alike.isEmpty then s!"wrong core alike {alike}" else if !shy.isEmpty || differ.any (fun c => (go c.1).isNone || (go c.2).isNone) then s!"stuck core {shy}" else "ok")
