import Rust.Gen.Funs
/-!
`cosim VECTORS SET FORM` runs the translation, compiled, on the known answers of one parameter set under one
selection of routines. The routines are written here on arrays. They refuse calls outside their contracts' lengths
and fill what the contracts leave open with the byte 0xA5.
-/
open Aeneas Aeneas.Std fastfrodo fastfrodo.frodo fastfrodo.kernels.frodo
abbrev Arr := _root_.Array

/-! ## Keccak and AES -/

def roundConstants : Arr UInt64 := Id.run do
  let mut r : UInt8 := 1
  let mut out := #[]
  for _ in [0:24] do
    let mut c : UInt64 := 0
    for j in [0:7] do
      if r &&& 1 == 1 then c := c ||| (1 : UInt64) <<< (2 ^ j - 1).toUInt64
      r := r <<< 1 ^^^ (if r >>> 7 == 1 then 0x71 else 0)
    out := out.push c
  return out

def rotl (x : UInt64) (n : Nat) : UInt64 := if n == 0 then x else x <<< n.toUInt64 ||| x >>> (64 - n).toUInt64

def permute (s : Arr UInt64) : Arr UInt64 := Id.run do
  let mut a := s
  for rc in roundConstants do
    let c := #[0, 1, 2, 3, 4].map fun x : Nat => a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!
    for i in [0:25] do a := a.set! i (a[i]! ^^^ c[(i + 4) % 5]! ^^^ rotl c[(i + 1) % 5]! 1)
    let mut (i, v) := (1, a[1]!)
    for t in [0:24] do
      let j := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
      let w := a[j]!
      a := a.set! j (rotl v ((t + 1) * (t + 2) / 2 % 64))
      (i, v) := (j, w)
    let b := a
    for l in [0:25] do a := a.set! l (b[l]! ^^^ ~~~b[l / 5 * 5 + (l + 1) % 5]! &&& b[l / 5 * 5 + (l + 2) % 5]!)
    a := a.set! 0 (a[0]! ^^^ rc)
  return a

def lane (b : ByteArray) (i : Nat) : UInt64 := (List.range 8).foldr (fun k x => x <<< 8 ||| b[i + k]!.toUInt64) 0

def absorb (s : Arr UInt64) (m : ByteArray) (rate : Nat) : Arr UInt64 :=
  (List.range (m.size / rate)).foldl (init := s) fun s k =>
    permute (s.mapIdx fun l x => if 8 * l < rate then x ^^^ lane m (k * rate + 8 * l) else x)

/-- Permutes, then gives `rate` bytes, `blocks` times. -/
def squeeze (s : Arr UInt64) (rate blocks : Nat) : Arr UInt64 × ByteArray := Id.run do
  let mut (s, out) := (s, ByteArray.empty)
  for _ in [0:blocks] do
    s := permute s
    for j in [0:rate] do out := out.push (s[j / 8]! >>> (8 * (j % 8)).toUInt64).toUInt8
  return (s, out)

def fill (n : Nat) (x : UInt8 := 0xA5) : ByteArray := ⟨.replicate n x⟩

def shake (rate : Nat) (m : ByteArray) (len : Nat) : ByteArray :=
  let p := m.push 0x1f ++ fill (rate - 1 - m.size % rate) 0
  let p := p.set! (p.size - 1) (p[p.size - 1]! ||| 0x80)
  let s := absorb (.replicate 25 0) (p.extract 0 (p.size - rate)) rate
  let s := s.mapIdx fun l x => if 8 * l < rate then x ^^^ lane p (p.size - rate + 8 * l) else x
  (squeeze s rate (len / rate + 1)).2.extract 0 len

def xtime (b : UInt8) : UInt8 := b <<< 1 ^^^ (if b >>> 7 == 1 then 0x1b else 0)

def sbox : ByteArray := Id.run do
  let powers := (List.range 254).foldl (fun (p : Arr UInt8) _ => p.push (p.back! ^^^ xtime p.back!)) #[1]
  let mut t := fill 256 0x63
  for i in [0:255] do
    let x := powers[(255 - i) % 255]!
    let r (k : UInt8) := x <<< k ||| x >>> (8 - k)
    t := t.set! powers[i]!.toNat (x ^^^ r 1 ^^^ r 2 ^^^ r 3 ^^^ r 4 ^^^ 0x63)
  return t

def cipher (w block : ByteArray) : ByteArray := Id.run do
  let mut s := block
  for i in [0:16] do s := s.set! i (s[i]! ^^^ w[i]!)
  for round in [1:w.size / 16] do
    let b := s
    for c in [0:4] do
      let x (r : Nat) := sbox[b[r + 4 * ((c + r) % 4)]!.toNat]!
      let (x0, x1, x2, x3) := (x 0, x 1, x 2, x 3)
      let mix (p q : UInt8) := if round + 1 == w.size / 16 then p else p ^^^ x0 ^^^ x1 ^^^ x2 ^^^ x3 ^^^ xtime (p ^^^ q)
      let k := 16 * round + 4 * c
      s := (((s.set! (4 * c) (mix x0 x1 ^^^ w[k]!)).set! (4 * c + 1) (mix x1 x2 ^^^ w[k + 1]!)).set!
        (4 * c + 2) (mix x2 x3 ^^^ w[k + 2]!)).set! (4 * c + 3) (mix x3 x0 ^^^ w[k + 3]!)
  return s

/-- NIST's AES-256 CTR_DRBG: the state is the key and the counter, and a call returns `n` bytes. -/
def drbgStream (state : ByteArray) (n : Nat) : ByteArray × ByteArray := Id.run do
  let mut (w, rcon) := (state.extract 0 32, (1 : UInt8))
  for i in [8:60] do
    let t (k : Nat) := w[4 * i - 4 + k]!
    let sub (k : Nat) := sbox[(t k).toNat]!
    let t := if i % 8 == 0 then [sub 1 ^^^ rcon, sub 2, sub 3, sub 0] else (List.range 4).map (if i % 4 == 0 then sub else t)
    if i % 8 == 0 then rcon := xtime rcon
    for x in t do w := w.push (w[w.size - 32]! ^^^ x)
  let mut (v, out) := ((state.extract 32 48).foldl (fun v b => 256 * v + b.toNat) 0, ByteArray.empty)
  let block (v : Nat) := cipher w ⟨.ofFn (n := 16) fun i => (v >>> (8 * (15 - i.val))).toUInt8⟩
  for _ in [0:(n + 15) / 16] do
    v := v + 1; out := out ++ block v
  return (out.extract 0 n, block (v + 1) ++ block (v + 2) ++ block (v + 3))

/-! ## The routines -/

def word (b : ByteArray) (i : Nat) : UInt16 := b[2 * i]!.toUInt16 ||| b[2 * i + 1]!.toUInt16 <<< 8
def unwords (w : Arr UInt16) : ByteArray := w.foldl (fun b (x : UInt16) => (b.push x.toUInt8).push (x >>> 8).toUInt8) .empty
def aesBlock (rk : ByteArray) (i j : Nat) : ByteArray :=
  cipher rk (⟨#[i.toUInt8, (i / 256).toUInt8, j.toUInt8, (j / 256).toUInt8]⟩ ++ fill 12 0)
def aesRow (rk : ByteArray) (n i : Nat) : ByteArray :=
  (List.range (n / 8)).foldl (fun b j => b ++ aesBlock rk i (8 * j)) .empty
def stored (rows : ByteArray) (stride r : Nat) : ByteArray := rows.extract (r * stride) (r * stride + stride)

def rowsTimes (n count : Nat) (row : Nat → ByteArray) (st : ByteArray) : ByteArray := Id.run do
  let mut out := #[]
  for r in [0:count] do
    let a := row r
    for k in [0:8] do
      let mut x : UInt16 := 0
      for j in [0:n] do x := x + word a j * word st (k * n + j)
      out := out.push x
  return unwords out

def addRows (tiled : Bool) (n cols first count : Nat) (row : Nat → ByteArray) (s out : ByteArray) : ByteArray := Id.run do
  let mut w := (List.range (8 * cols)).toArray.map (word out)
  for r in [0:count] do
    let a := row r
    for k in [0:8] do
      let x := word s (k * n + first + r)
      for j in [0:cols] do
        w := w.modify (if tiled then 64 * (j / 8) + 8 * k + j % 8 else k * cols + j) (· + x * word a j)
  return unwords w

def bytes (s : List U8) : ByteArray := ⟨s.toArray.map (·.val.toUInt8)⟩
def lanes (s : List U64) : Arr UInt64 := s.toArray.map (·.val.toUInt64)
def slice {α} (l : List α) : Slice α := if h : l.length ≤ Usize.max then .from l h else .new _
def ofBytes (b : ByteArray) : Slice U8 := slice (b.toList.map fun x => ⟨x.toBitVec⟩)
def ofLanes (a : Arr UInt64) : Slice U64 := slice (a.toList.map fun x => ⟨x.toBitVec⟩)
def group (a : Arr UInt64) (k : Nat) := a.extract (25 * k) (25 * k + 25)
def permuteAll (a : Arr UInt64) := (List.range (a.size / 25)).foldl (fun b k => b ++ permute (group a k)) #[]
def given {α} (c : Bool) (x : Unit → α) : Result α := if c then .ok (x ()) else .fail .panic
def dimension (n : Usize) : Bool := [640, 976, 1344].contains n.val

/-- The table of the aarch64 products holds `s`, the layout, the round keys and `by_column`. -/
def tableTail (l : Layout) (rk : List U8) (byColumn : Bool) : ByteArray :=
  (bytes rk).push (if l matches .Mla then 1 else 2) |>.push byColumn.toUInt8
def tableHas (t : ByteArray) (n : Usize) (tail : ByteArray) : Bool :=
  dimension n && t.size == 32 * n.val + 256 && t.extract (16 * n.val) (16 * n.val + tail.size) == tail
def tableFor (t : ByteArray) (n : Usize) (l : Layout) : Bool :=
  dimension n && t.size == 32 * n.val + 256 && t[16 * n.val + 176]! == if l matches .Mla then 1 else 2

def riding (out s stream scratch : Slice U8) (n blocks rate : Usize) (product : ByteArray → ByteArray) :=
  given (dimension n && out.length == 16 * n.val && s.length == 16 * n.val && scratch.length == 30976 + 16 * n.val &&
      stream.length == blocks.val * rate.val && blocks.val ≤ if n.val == 640 then 46 else if n.val == 976 then 116 else 159) fun _ =>
    let state := (List.range 25).toArray.map fun l => lane (bytes (scratch.val.take 200)) (8 * l)
    (ofBytes (product (bytes s.val)), ofBytes (squeeze state rate.val blocks.val).2, ofBytes (fill scratch.length))

def rowsOut (out : Slice U8) (count stride blocks : Nat) (row : Nat → ByteArray) :=
  given (1 ≤ blocks && blocks ≤ 16 && 168 * blocks ≤ stride && stride ≤ 4096 && out.length == count * stride) fun _ =>
    ofBytes ((List.range count).foldl (fun b r => b ++ row r ++ fill (stride - 168 * blocks)) .empty)

@[reducible] def outside (form : Form) (drawn : ByteArray) (read := true) : Outside where
  form; read _ := read
  permutation := 0
  address s := .ofNatCore (s.length % 61) (by scalar_tac)
  drawn n i := ⟨(if n = 0 ∧ i < drawn.size then drawn[i]! else 1).toBitVec⟩
  sample x table := given (0 < x.length && x.length % 128 == 0 && x.length ≤ 65536) fun _ =>
    let (x, t) := (bytes x.val, bytes table.val)
    ofBytes <| unwords <| (List.range (x.size / 2)).toArray.map fun i =>
      let e := ((List.range 12).countP fun k => word x i >>> 1 > word t k).toUInt16
      if word x i &&& 1 == 0 then e else 0 - e
  aes_as _ out st rk stream scratch n blocks rate := riding out st stream scratch n blocks rate
    (rowsTimes n.val n.val (aesRow (bytes rk.val) n.val))
  aes_sa _ out s rk stream scratch n blocks rate := riding out s stream scratch n blocks rate fun s =>
    addRows false n.val n.val 0 n.val (aesRow (bytes rk.val) n.val) s (fill (16 * n.val) 0)
  sponge2 _ states input out blocks rateIn rateOut :=
    given (1 ≤ blocks.val && blocks.val ≤ 1024 && input.length == blocks.val * rateIn.val && out.length == blocks.val * rateOut.val) fun _ =>
      let a := lanes states.val
      let (b, o) := squeeze (group a 1) rateOut.val blocks.val
      let a := if rateIn.val == 0 then .replicate 25 0xA5 else absorb (group a 0) (bytes input.val) rateIn.val
      (states.from_slice (ofLanes (a ++ b)), ofBytes o)
  shake_rows form out seed first blocks stride :=
    rowsOut out (if form matches .Zmm then 8 else 4) stride.val blocks.val fun r =>
      shake 168 (⟨#[(first.val + r).toUInt8, ((first.val + r) / 256).toUInt8]⟩ ++ bytes seed.val) (168 * blocks.val)
  rows_as _ out st rows n stride count :=
    given (dimension n && [4, 8].contains count.val && out.length == 16 * count.val && st.length == 16 * n.val &&
        2 * n.val ≤ stride.val && rows.length == count.val * stride.val) fun _ =>
      ofBytes (rowsTimes n.val count.val (stored (bytes rows.val) stride.val) (bytes st.val))
  rows_sa form out s first rows n stride :=
    let count := if form matches .Avx2 then 4 else 8
    given (dimension n && out.length == 16 * n.val && s.length == 16 * n.val && first.val + count ≤ n.val &&
        2 * n.val ≤ stride.val && rows.length == count * stride.val) fun _ =>
      ofBytes (addRows false n.val n.val first.val count (stored (bytes rows.val) stride.val) (bytes s.val) (bytes out.val))
  prepare l table s rk n byColumn :=
    let s := bytes s.val
    given (dimension n && table.length == 32 * n.val + 256 && s.size == 16 * n.val &&
        (List.range (8 * n.val)).all fun i => word s i + 12 ≤ 24) fun _ =>
      ofBytes (s ++ tableTail l rk.val byColumn ++ fill (16 * n.val + 78))
  sa_tile l out table rk n first states :=
    let t := bytes table.val
    given (tableHas t n (tableTail l rk.val false) && out.length == 128 && first.val % 8 == 0 && first.val < n.val &&
        [0, 25, 50].contains states.length) fun _ =>
      (ofBytes (addRows false n.val 8 0 n.val (aesBlock (bytes rk.val) · first.val) t (fill 128 0)), table,
        ofLanes (permuteAll (lanes states.val)))
  as_tile l out table rk n first states :=
    let (t, count) := (bytes table.val, if l matches .Mla then 8 else 4)
    given (tableHas t n (tableTail l rk.val true) && out.length == 16 * count && first.val + count ≤ n.val &&
        [0, 25, 25 * count / 4].contains states.length) fun _ =>
      (ofBytes (rowsTimes n.val count (fun r => aesRow (bytes rk.val) n.val (first.val + r)) t),
        ofLanes (permuteAll (lanes states.val)))
  table_rows_as l out rows stride table n :=
    let t := bytes table.val
    given (tableFor t n l && out.length == 64 && 2 * n.val ≤ stride.val && rows.length == 4 * stride.val) fun _ =>
      ofBytes (rowsTimes n.val 4 (stored (bytes rows.val) stride.val) t)
  table_rows_sa l out rows stride table first n count :=
    let t := bytes table.val
    given (tableFor t n l && out.length == 16 * n.val && first.val % 4 == 0 && count.val % 4 == 0 && 4 ≤ count.val &&
        count.val ≤ 24 && first.val + count.val ≤ n.val && 2 * n.val ≤ stride.val && rows.length == count.val * stride.val) fun _ =>
      ofBytes (addRows true n.val n.val first.val count.val (stored (bytes rows.val) stride.val) t (bytes out.val))
  squeeze_rows form out stride states blocks :=
    let count := match form with | .Two => 2 | .Three => 3 | .Four => 4
    if states.length != 25 * count then .fail .panic else
    rowsOut out count stride.val blocks.val fun r => (squeeze (group (lanes states.val) r) 168 blocks.val).2
  kernel_permute _ a := .ok (a.from_slice (ofLanes (permute (lanes a.val))))
  kernel_permute_pair _ a := .ok (a.from_slice (ofLanes (permuteAll (lanes a.val))))

/-! ## The cases -/

instance : Inhabited Form := ⟨.Arm .Mla .Four⟩
def forms : Arr Form := #[.X86 .Vnni .Vnni .Zmm (some ()) true, .X86 .Vnni .Vnni .Zmm (some ()) false,
  .X86 .Wino .Vnni .Vl none true, .X86 .VnniYmm .VnniYmm .Vl (some ()) true, .X86 .Vaes .Avx2 .Zmm (some ()) true,
  .X86 .Aesni .Avx2 .Avx2 none true, .X86 .Aesni .Avx2 .Vl none false,
  .Arm .Mla .Four, .Arm .Dot .Four, .Arm .Mla .Two, .Arm .Mla .Three, .Arm .Dot .Two, .Arm .Dot .Three]

/-- The methods of one of the two modules, on bytes. `none` is a refusal. -/
structure Api where
  title : Str
  generate : Outside → Result (Option (Slice U8 × Slice U8 × Option (Slice U8)))
  encapsulate : Outside → Slice U8 → Result (Option (Slice U8 × Slice U8))
  encapsulateWith : Outside → Slice U8 → Result (Option (Slice U8 × Slice U8))
  decapsulate : Outside → Slice U8 → Slice U8 → Result (Option (Slice U8))
  decapsulateWith : Outside → Slice U8 → Slice U8 → Result (Option (Slice U8))
  expand : Outside → Slice U8 → Result (Option (Slice U8))

def orNone {α β ε} (x : Result (core.result.Result α ε)) (k : α → Result (Option β)) : Result (Option β) := do
  let r ← x
  match r with | .Ok a => k a | .Err _ => .ok none
/-- The call, which has to read the random source once. -/
def once {α} (x : Drawing α) : Result α := do
  let r ← x.run 0
  if r.2 = 1 then .ok r.1 else .fail .panic
def same : core.ops.function.FnOnce Unit (Slice U8) (Slice U8) := ⟨fun _ k => .ok k⟩

def salted (alg : Algorithm) : Api where
  title := alg.«name»
  generate _ := orNone (once (DecapsulationKey.generate alg)) fun k => do
    let pk ← k.encapsulation_key >>= EncapsulationKey.Insts.CoreCloneClone.clone
    let a ← pk.algorithm
    let b ← k.algorithm
    massert (a.«name» == alg.«name» && b.«name» == alg.«name»)
    pk.bytes >>= fun pk => k.expose_bytes >>= fun sk => k.expose_seed >>= fun s => .ok (some (pk, sk, s))
  encapsulate _ pk := orNone (EncapsulationKey.from_bytes alg pk) fun k => orNone (once k.encapsulate) fun (c, s) => do
    let c ← Ciphertext.Insts.CoreCloneClone.clone c >>= Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref
    SharedSecret.expose s >>= fun s => .ok (some (c, s))
  encapsulateWith _ pk := orNone (EncapsulationKey.from_bytes alg pk) fun k =>
    orNone (once (k.encapsulate_with same ())) fun (c, s) => .ok (some (c.slice, s))
  decapsulate _ sk c := orNone (DecapsulationKey.from_bytes alg sk) fun k => orNone (k.decapsulate c) (some <$> SharedSecret.expose ·)
  decapsulateWith _ sk c := orNone (DecapsulationKey.from_bytes alg sk) fun k => orNone (k.decapsulate_with same c ()) (.ok <| some ·)
  expand _ seed := orNone (DecapsulationKey.from_seed alg seed) fun k => some <$> k.expose_bytes

def unsalted (alg : ephemeral.Algorithm) : Api where
  title := alg.«name»
  generate _ := orNone (once (ephemeral.DecapsulationKey.generate alg)) fun k =>
    k.encapsulation_key_bytes >>= fun pk => k.expose_bytes >>= fun sk => .ok (some (pk, sk, none))
  encapsulate _ pk := orNone (ephemeral.EncapsulationKey.from_bytes alg pk) fun k => orNone (once k.encapsulate) fun (c, s) =>
    SharedSecret.expose s >>= fun s => .ok (some (c.slice, s))
  encapsulateWith _ pk := orNone (ephemeral.EncapsulationKey.from_bytes alg pk) fun k =>
    orNone (once (k.encapsulate_with same ())) fun (c, s) => .ok (some (c.slice, s))
  decapsulate _ sk c := orNone (ephemeral.DecapsulationKey.from_bytes alg sk) fun k => orNone (k.decapsulate c) (some <$> SharedSecret.expose ·)
  decapsulateWith _ sk c := orNone (ephemeral.DecapsulationKey.from_bytes alg sk) fun k =>
    orNone (k.decapsulate_with same c ()) (.ok <| some ·)
  expand _ _ := .ok none

open ephemeral in
def apis : List Api :=
  [FRODO_640_AES, FRODO_640_SHAKE, FRODO_976_AES, FRODO_976_SHAKE, FRODO_1344_AES, FRODO_1344_SHAKE].map salted ++
  [EFRODO_640_AES, EFRODO_640_SHAKE, EFRODO_976_AES, EFRODO_976_SHAKE, EFRODO_1344_AES, EFRODO_1344_SHAKE].map unsalted

def hex (b : ByteArray) : String := b.foldl (fun s x => s ++ String.ofList (Nat.toDigits 16 (256 + x.toNat)).tail) ""
def unhex (s : String) : ByteArray :=
  let digit (c : Char) : UInt8 := (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt8
  ⟨(List.range (s.length / 2)).toArray.map fun i => (16 : UInt8) * digit s.toList[2 * i]! + digit s.toList[2 * i + 1]!⟩
def changed (s : Slice U8) (i : Nat) (x : UInt8) : Slice U8 := let b := bytes s.val; ofBytes (b.set! i (b[i]! ^^^ x))
def run {α} (x : Result α) : IO α := match x.match with | .ok a => pure a | _ => throw (.userError "panic")

def cases (vectors set : String) (form : Nat) (check : String → Bool → IO Unit) : IO Unit := do
  let blocks := (vectors.splitOn "\n\n").map fun b (key : String) =>
    ((b.splitOn "\n").findSome? fun l => (l.dropPrefix? (key ++ " = ")).map (·.toString)).getD ""
  let ours (kind : String) := blocks.filter fun b => b "kind" == kind && b "alg" == set
  let some api := apis.find? (bytes ·.title.val == set.toUTF8) | check "name" false
  let o := outside forms[form]!
  -- All cases under the first selection, and the first case under the others. The other methods and the refusals once.
  for (case, i) in (ours "kat").zipIdx do
    if i > 0 && form > 0 then break
    let sec := (case "ss").length / 2
    let (salt, se) := if set.startsWith "e" then (0, sec) else (2 * sec, 2 * sec)
    let start := (drbgStream (fill 48 0) 0).2
    let (seed, state) := drbgStream ⟨start.data.zipWith (· ^^^ ·) (unhex (case "seed")).data⟩ (sec + se + 16)
    let coins := (drbgStream state (sec + salt)).1
    let hash (s : Slice U8) := hex (shake 136 (bytes s.val) 16)
    let some (pk, sk, seedForm) ← run (api.generate (o seed)) | check "generate" false
    check "keys" (hash pk == case "pk_shake" && hash sk == case "sk_shake")
    let some (ct, ss) ← run (api.encapsulate (o coins) pk) | check "encapsulate" false
    check "encapsulate" (hash ct == case "ct_shake" && hex (bytes ss.val) == case "ss")
    check "decapsulate" ((← run (api.decapsulate (o .empty) sk ct)) == some ss)
    if i > 0 then continue
    for (c, j) in (ours "changed").zipIdx do
      if form == 0 || j == form % 3 then
        let s := ofBytes (unhex (c "ss"))
        check "changed" ((← run (api.decapsulate (o .empty) sk (changed ct (c "at").toNat! (unhex (c "xor"))[0]!))) == some s)
    if form > 0 then continue
    check "with" ((← run (api.encapsulateWith (o coins) pk)) == some (ct, ss) && (← run (api.decapsulateWith (o .empty) sk ct)) == some ss)
    if let some s := seedForm then
      check "seed form" (bytes s.val == seed ++ bytes (sk.val.drop (sk.length - sec)) && (← run (api.expand (o .empty) s)) == some sk)
    for at_ in [sec, sk.length - sec - 1, sk.length - 1] do
      check "damaged key" (← run (api.decapsulate (o .empty) (changed sk at_ 0x10) ct)).isNone
    if let some s := seedForm then check "damaged seed form" (← run (api.expand (o .empty) (changed s (s.length - 1) 1))).isNone
    for cut in [fun (s : Slice U8) => slice s.val.tail, fun s => slice (0#u8 :: s.val), fun _ => slice []] do
      check "length" ((← run (api.decapsulate (o .empty) (cut sk) ct)).isNone && (← run (api.decapsulate (o .empty) sk (cut ct))).isNone &&
        (← run (api.encapsulate (o coins) (cut pk))).isNone && (← run (api.expand (o .empty) (cut (seedForm.getD sk)))).isNone)
    for bad in (List.range 7).map (fun p => o (fill (16 * p) ++ fill 16 0)) ++ [outside forms[0]! seed false] do
      check "draw" ((← run (api.generate bad)).isNone && (← run (api.encapsulate bad pk)).isNone)

/-- The status 255 after a difference stops xargs. -/
def main (args : List String) : IO UInt32 := do
  let [vectors, set, form] := args | throw (.userError "cosim VECTORS SET FORM")
  let check (what : String) (ok : Bool) : IO Unit := if ok then IO.println s!"equal {set} {form} {what}" else throw (.userError what)
  try cases (← IO.FS.readFile vectors) set form.toNat! check; return 0
  catch e => IO.println s!"differs {set} {form} {e}"; return 255
