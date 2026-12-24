import Rust.Nunatak.Funs.Engine
/-! # Signer::read and Signer::write in parts

The translation repeats the rest of a function in each branch. Here each rest is one definition. -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result ControlFlow Error nunatak
variable [nunatak.Ext]

/-- The test of the body's length. -/
def readLast (self : engine.Signer) (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (a : Std.Usize) : Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :=
  let i := Slice.len body
  if a != i then ok (core.result.Result.Err Abort.Malformed, self, mine)
  else if a = 5#usize then ok (core.result.Result.Err Abort.Malformed, self, mine)
  else ok (core.result.Result.Ok (), self, mine)
/-- From the flag of the end. -/
def fromEnd (self : engine.Signer) (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (a : Std.Usize) : Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let (r, a1) ← engine.read_flag body a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val then
      let (r1, self1) ← engine.Signer.read_end self body a1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a2 ← a1 + 32#usize
        readLast self1 body mine a2
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
        ok (r2, self1, mine)
    else readLast self body mine a1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
    ok (r1, self, mine)
/-- From the flag of the level. -/
def fromLevel (self : engine.Signer) (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (a : Std.Usize) : Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let (r, a1) ← engine.read_flag body a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val then
      let (r1, self1, a2) ← engine.Signer.read_level self body a1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        fromEnd self1 body mine a2
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
        ok (r2, self1, mine)
    else fromEnd self body mine a1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
    ok (r1, self, mine)
/-- From the flag of the coin. -/
def fromCoin (self : engine.Signer) (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (a : Std.Usize) : Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let (r, a1) ← engine.read_flag body a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val then
      let (r1, self1, a2) ← engine.Signer.read_coin self body a1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        fromLevel self1 body mine a2
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
        ok (r2, self1, mine)
    else fromLevel self body mine a1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
    ok (r1, self, mine)
/-- After the halves. -/
def fromProofs (self : engine.Signer) (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (a : Std.Usize) : Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let i ← engine.total self.plan
  if self.done = i then
    let b := core.option.Option.is_none self.prover
    if b then
      let (r, self1) ← engine.Signer.start_proofs self
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => fromCoin self1 body mine a
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
        ok (r1, self1, mine)
    else fromCoin self body mine a
  else fromCoin self body mine a
/-- From the count of halves. -/
def fromCount (self : engine.Signer) (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (a : Std.Usize) : Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let (r, a1) ← engine.take body a 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize val 0#usize
    let i1 ← ct.open core.marker.CopyU8 i
    let count ← lift (UScalar.cast .Usize i1)
    let (self1, mine1, a2, ok1, why) ←
      engine.Signer.read_loop0 { start := 0#usize, «end» := count } self body mine a1 true Abort.Malformed
    if ok1 then fromProofs self1 body mine1 a2 else ok (core.result.Result.Err why, self1, mine1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
    ok (r1, self, mine)
theorem read_loop1_eq : engine.Signer.read_loop1 = engine.Signer.read_loop0 := rfl
theorem read_eq (self body mine) : engine.Signer.read self body mine = (do
    let (r, a) ← engine.take body 0#usize 1#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← Slice.index_usize val 0#usize
      let flag ← ct.open core.marker.CopyU8 i
      let i1 ← lift (UScalar.cast_fromBool .U8 (¬ self.swapped))
      if flag != i1 then ok (core.result.Result.Err Abort.Malformed, self, mine)
      else if flag = 1#u8 then
        let (r1, self1, a1) ← engine.Signer.read_swap self body a
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ => fromCount self1 body mine a1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
          ok (r2, self1, mine)
      else fromCount self body mine a
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
      ok (r1, self, mine)) := by
  unfold engine.Signer.read; rw [read_loop1_eq]; rfl

/-- The MAC and the pad of a body. -/
def sealBody (self1 : engine.Signer) (b b2 : Bool) (body8 : alloc.vec.Vec Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
    Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let s1 := alloc.vec.Vec.deref self1.transcript
  let «name» ← hash.pad_name self1.sid s1
  let s2 := alloc.vec.Vec.deref body8
  let v ← engine.append self1.transcript s2
  let z ← engine.exchange_key self1.common self1.sid
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let v1 ← engine.label (Rust.toStr "body") self1.first
  let s3 := alloc.vec.Vec.deref v1
  let s4 := alloc.vec.Vec.deref v
  let a1 ← hash.mac a s3 s4
  let s5 ← lift (Array.to_slice a1)
  let body9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body8 s5
  let v2 ← engine.label (Rust.toStr "pad") self1.first
  let s6 := alloc.vec.Vec.deref v2
  let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body9)
  let s8 ← engine.pad self1.common «name» s6 self1.count_sent s7
  let i8 ← self1.count_sent + 1#u32
  let body10 := deref_mut_back s8
  ok (core.result.Result.Ok body10,
    {
      self1
        with
        peer_ok := b, transcript := v, count_sent := i8, ended := b2
    }, mine)
/-- The end of a body, after its coin and level. -/
def afterProofs (self1 : engine.Signer) (first_message : Bool) (body5 : alloc.vec.Vec Std.U8)
    (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) : Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let (b, b1, body6, «end») ←
    if self1.ended
    then ok (self1.peer_ok, true, body5, false)
    else
      do
      let (b2, v, b3) ←
        if self1.levels_sent = params.LEVELS
        then
          if self1.peer_levels = params.LEVELS
          then
            do
            let (b4, b5) ←
              if self1.peer_ok
              then ok (true, self1.swapped)
              else ok (false, false)
            ok (b4, body5, b5)
          else ok (self1.peer_ok, body5, false)
        else ok (self1.peer_ok, body5, false)
      ok (b2, false, v, b3)
  let i6 ← lift (UScalar.cast_fromBool .U8 «end»)
  let body7 ← alloc.vec.Vec.push body6 i6
  let (b2, body8) ←
    if «end»
    then
      do
      let s1 := alloc.vec.Vec.deref self1.transcript
      let s2 := alloc.vec.Vec.deref body7
      let v ← engine.joined s1 s2
      let data ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let z ← engine.exchange_key self1.common self1.sid
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let v1 ← engine.label (Rust.toStr "end") self1.first
      let s3 := alloc.vec.Vec.deref v1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) data
      let s4 := alloc.vec.Vec.deref v2
      let a1 ← hash.mac a s3 s4
      let s5 ← lift (Array.to_slice a1)
      let body9 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body7 s5
      ok (true, body9)
    else ok (b1, body7)
  let i7 := alloc.vec.Vec.len body8
  if i7 = 5#usize then
    if first_message then sealBody self1 b b2 body8 mine
    else ok (core.result.Result.Ok body8, { self1 with peer_ok := b, ended := b2 }, mine)
  else sealBody self1 b b2 body8 mine
/-- The body after the signer's last half is formed. -/
def writeRest (self : engine.Signer) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
    Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) := do
  let s := alloc.vec.Vec.deref mine
  let i1 ← engine.Signer.room self s
  let body := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← lift (UScalar.cast_fromBool .U8 (self.count_sent = 0#u32))
  let body1 ← alloc.vec.Vec.push body i2
  let (p, first_message, body2) ←
    if self.count_sent = 0#u32
    then
      do
      let s1 ← lift (Array.to_slice self.last)
      let body3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s1
      let (g, g1) := self.swap
      let body4 ← engine.put body3 g
      let body5 ← engine.put body4 g1
      ok (self.swap, true, body5)
    else ok (self.swap, false, body1)
  let i3 := alloc.vec.Vec.len mine
  let i4 ← lift (UScalar.cast .U8 i3)
  let body3 ← alloc.vec.Vec.push body2 i4
  let i5 := alloc.vec.Vec.len mine
  let body4 ←
    engine.Signer.write_loop2 { start := 0#usize, «end» := i5 } mine body3
  let (r, self1, body5) ←
    engine.Signer.write_proofs { self with swap := p } body4
  match r with
  | core.result.Result.Ok _ =>
    afterProofs self1 first_message body5 mine
  | core.result.Result.Err e =>
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) body5
    ok (core.result.Result.Err e, self1, mine)
theorem write_loop0_eq : engine.Signer.write_loop0 = engine.Signer.write_loop2 := rfl
theorem write_loop1_eq : engine.Signer.write_loop1 = engine.Signer.write_loop2 := rfl
theorem write_eq (self mine) : engine.Signer.write self mine = (do
    let i ← engine.total self.plan
    if self.done < i then
      if self.sent = self.done then
        let (r, self1) ← engine.Signer.half self
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let mine1 ← alloc.vec.Vec.push mine val
          let i1 ← self1.sent + 1#usize
          writeRest { self1 with sent := i1 } mine1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r1, self1, mine)
      else writeRest self mine
    else writeRest self mine) := by
  unfold engine.Signer.write; rw [write_loop0_eq, write_loop1_eq]; rfl

end Refine.Nunatak.Engine.Exchange
