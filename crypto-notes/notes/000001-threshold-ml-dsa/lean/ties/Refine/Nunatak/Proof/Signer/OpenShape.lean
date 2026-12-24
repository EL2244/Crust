import Rust.Nunatak.Funs.Engine
/-! # open_second in parts -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result ControlFlow Error nunatak
variable [nunatak.Ext]

/-- From the verifier of the dealer's proof to the answer. -/
def secondProof (keys : engine.Keys) (plan : engine.Plan) (old_rounding1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (sid : Array Std.U8 64#usize) (kb : Array Std.U8 32#usize)
    (val2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (sizes : alloc.vec.Vec Std.Usize)
    (transcript : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (val4 val5 : field.Gf256)
    (val6 : zeroize.Zeroizing (alloc.vec.Vec field.Gf256)) (at23 : Std.Usize) (val7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    (nonce : Option adder.Shares) (commit : adder.Shares) (next : Std.Usize) (val10 : proof.Second field.Gf256 Std.U8) :
    Result (core.result.Result (engine.Signer × (alloc.vec.Vec Std.U8)) Abort) := do
  let s15 ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8,
        97#u8, 107#u8, 47#u8, 112#u8, 114#u8,
        111#u8, 111#u8, 102#u8, 45#u8, 100#u8,
        101#u8, 97#u8, 108#u8, 101#u8, 114#u8
        ]))
  let s16 ← hash.stream kb sid s15 0#u32
  let v12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) val2
  let s17 := alloc.vec.Vec.deref v12
  let s18 := alloc.vec.Vec.deref sizes
  let t19 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) transcript
  let s19 := alloc.vec.Vec.deref t19
  let r12 ←
    engine.check_levels
      { v2 := val10, with_p := s16, «at» := next }
      s17 s18 sid s19
  let cf12 ←
    core.result.Result.Insts.CoreOpsTry.branch r12
  match cf12 with
  | core.ops.control_flow.ControlFlow.Continue val11 =>
    let t20 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) transcript
    let s20 := alloc.vec.Vec.deref t20
    let r13 ← engine.last_point sid s20
    let cf13 ←
      core.result.Result.Insts.CoreOpsTry.branch
        r13
    match cf13 with
    | core.ops.control_flow.ControlFlow.Continue val12 =>
      let r14 ←
        proof.Second.finish
          field.Gf256.Insts.NunatakFieldFieldU8
          val11.v2 val12
      let cf14 ←
        core.result.Result.Insts.CoreOpsTry.branch
          r14
      match cf14 with
      | core.ops.control_flow.ControlFlow.Continue val13 =>
        let v13 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)))
            old_rounding1
        let s21 := alloc.vec.Vec.deref v13
        let v14 ←
          alloc.slice.Slice.to_vec
            (core.clone.CloneallocvecVec
            core.clone.CloneU8) s21
        let signer ←
          engine.Signer.new false keys plan sid v14
            nonce commit
        let t21 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) transcript
        let s21' := alloc.vec.Vec.deref t21
        let copy ←
          alloc.slice.Slice.to_vec
            core.clone.CloneU8 s21'
        let r15 ←
          engine.coin_bytes (proof.Coin.Point
            val12)
        let cf15 ←
          core.result.Result.Insts.CoreOpsTry.branch
            r15
        match cf15 with
        | core.ops.control_flow.ControlFlow.Continue val14 =>
          let v15 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket
              field.Gf256.Insts.ZeroizeDefaultIsZeroes))
              val6
          let s22 := alloc.vec.Vec.deref v15
          let v16 ←
            alloc.slice.Slice.to_vec
              field.Gf256.Insts.CoreCloneClone s22
          let v17 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))
              val2
          let s23 ←
            alloc.vec.Vec.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) v17 { start := at23 }
          let v18 ←
            alloc.slice.Slice.to_vec
              core.clone.CloneU8 s23
          let v19 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))
              val7
          let s24 := alloc.vec.Vec.deref v19
          let (r16, signer1) ←
            engine.Signer.answer
              {
                signer
                  with
                  swap := val13,
                  last := val14,
                  peer_final := (val4, val5),
                  shown_tags := v16,
                  tags := v18,
                  transcript := copy
              } s24
          let cf16 ←
            core.result.Result.Insts.CoreOpsTry.branch
              r16
          match cf16 with
          | core.ops.control_flow.ControlFlow.Continue val15 =>
            let r17 ←
              core.option.Option.ok_or val15
                Abort.Order
            let cf17 ←
              core.result.Result.Insts.CoreOpsTry.branch
                r17
            match cf17 with
            | core.ops.control_flow.ControlFlow.Continue val16 =>
              ok (core.result.Result.Ok (signer1,
                val16))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (engine.Signer × (alloc.vec.Vec
                Std.U8)) (core.convert.FromSame
                Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (engine.Signer × (alloc.vec.Vec
              Std.U8)) (core.convert.FromSame
              Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (engine.Signer × (alloc.vec.Vec
            Std.U8)) (core.convert.FromSame Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (engine.Signer × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (engine.Signer × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (engine.Signer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual
/-- From the halves of the adder. -/
def secondBody (keys : engine.Keys) (plan : engine.Plan) (old_rounding1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (sid : Array Std.U8 64#usize) (kb : Array Std.U8 32#usize)
    (val2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (sizes : alloc.vec.Vec Std.Usize)
    (transcript : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (val4 val5 : field.Gf256)
    (val6 : zeroize.Zeroizing (alloc.vec.Vec field.Gf256)) (at23 : Std.Usize) (val7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    (shape : proof.Shape) : Result (core.result.Result (engine.Signer × (alloc.vec.Vec Std.U8)) Abort) := do
  let count := alloc.vec.Vec.len plan.attempts
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) val2
  let s10 := alloc.vec.Vec.deref v7
  let r9 ← engine.second_nonce kb sid plan s10
  let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
  match cf9 with
  | core.ops.control_flow.ControlFlow.Continue val8 =>
    let (place, v8, nonce) := val8
    let i9 ← engine.COMMIT_WORDS
    let i10 ← count * i9
    let v9 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) val2
    let s11 := alloc.vec.Vec.deref v9
    let o ←
      adder.Dealt.decode adder.Side.Commit i10 s11 place
    let r10 ← core.option.Option.ok_or o Abort.Malformed
    let cf10 ←
      core.result.Result.Insts.CoreOpsTry.branch r10
    match cf10 with
    | core.ops.control_flow.ControlFlow.Continue val9 =>
      let (dealt, next) := val9
      let ib ←
        engine.commit_indices kb sid keys.a plan none
      let p ←
        engine.second_masks kb sid adder.Side.Commit
          count
      let commit ←
        adder.Shares.second adder.Side.Commit ib dealt p
      let c_part ←
        adder.dealer_part adder.Side.Commit ib
          dealt.carry commit true
      let s12 := alloc.vec.Vec.deref v8
      let o1 ← core.slice.Slice.first s12
      let (vv, l2) ← engine.tables o1 c_part
      let v10 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) vv
      let s13 := alloc.vec.Vec.deref v10
      let v11 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) l2
      let s14 := alloc.vec.Vec.deref v11
      let r11 ←
        proof.Second.new
          field.Gf256.Insts.NunatakFieldFieldU8 shape s13
          s14
      let cf11 ←
        core.result.Result.Insts.CoreOpsTry.branch r11
      match cf11 with
      | core.ops.control_flow.ControlFlow.Continue val10 =>
        secondProof keys plan old_rounding1 sid kb val2 sizes transcript val4 val5 val6 at23 val7 nonce commit next val10
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (engine.Signer × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (engine.Signer × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (engine.Signer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual
/-- From the dealer's part. -/
def secondPart (keys : engine.Keys) (plan : engine.Plan) (old_rounding1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (sid : Array Std.U8 64#usize) (kb : Array Std.U8 32#usize)
    (message : Slice Std.U8) (at1 : Std.Usize) (val1 : Slice Std.U8) : Result (core.result.Result (engine.Signer × (alloc.vec.Vec Std.U8)) Abort) := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8,
        100#u8, 101#u8, 97#u8, 108#u8, 101#u8, 114#u8
        ]))
  let r2 ← engine.unseal kb sid s1 0#u32 val1
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let count := alloc.vec.Vec.len plan.attempts
    let shape ← engine.lane_shape adder.Proof.Dealer plan.fresh count
    let sizes ← engine.level_bytes shape
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) val2
    let s2 := alloc.vec.Vec.deref v2
    let s3 := alloc.vec.Vec.deref sizes
    let r3 ← engine.chain_of kb sid plan s2 s3
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let (transcript, at2) := val3
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val2
      let s4 := alloc.vec.Vec.deref v3
      let (r4, at21) ← engine.get s4 at2
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf4 with
      | core.ops.control_flow.ControlFlow.Continue val4 =>
        let v4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            val2
        let s5 := alloc.vec.Vec.deref v4
        let (r5, at22) ← engine.get s5 at21
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf5 with
        | core.ops.control_flow.ControlFlow.Continue val5 =>
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) val2
          let s6 := alloc.vec.Vec.deref v5
          let (r6, at23) ← engine.gets s6 at22 params.LEVELS
          let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf6 with
          | core.ops.control_flow.ControlFlow.Continue val6 =>
            let v6 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) val2
            let s7 ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                v6 { start := at23 }
            let r7 ← engine.check_tags s7 count
            let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf7 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i8 ← Roles.c plan.roles
              let a ← Array.index_usize keys.pair i8
              let t8 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) transcript
              let s8 := alloc.vec.Vec.deref t8
              let s9 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice
                  Std.U8) message { start := at1 }
              let r8 ← engine.unframe a sid true 0#u32 s8 s9
              let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf8 with
              | core.ops.control_flow.ControlFlow.Continue val7 =>
                secondBody keys plan old_rounding1 sid kb val2 sizes transcript val4 val5 val6 at23 val7 shape
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (engine.Signer × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (engine.Signer × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (engine.Signer × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (engine.Signer × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (engine.Signer × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual
theorem open_second_eq (keys : engine.Keys) (plan : engine.Plan) (n1 n2 : Array Std.U8 32#usize)
    (old_rounding : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (message : Slice Std.U8) :
    engine.open_second keys plan n1 n2 old_rounding message = (do
  let old_rounding1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) old_rounding
  if plan.roles.second != keys.party
  then ok (core.result.Result.Err Abort.Order)
  else
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        old_rounding1
    let i := alloc.vec.Vec.len v
    let i1 := alloc.vec.Vec.len plan.old
    if i != i1
    then ok (core.result.Result.Err Abort.Order)
    else
      let v1 ← engine.request keys.tr plan n1 n2
      let s := alloc.vec.Vec.deref v1
      let sid ← hash.sid s
      let i2 ← Roles.b plan.roles
      let kb ← Array.index_usize keys.pair i2
      let (r, «at») ← engine.take message 0#usize 4#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i3 ← Slice.index_usize val 0#usize
        let i4 ← Slice.index_usize val 1#usize
        let i5 ← Slice.index_usize val 2#usize
        let i6 ← Slice.index_usize val 3#usize
        let i7 ←
          lift (core.num.U32.from_le_bytes
            (Array.make 4#usize [ i3, i4, i5, i6 ]))
        let length ← lift (UScalar.cast .Usize i7)
        let (r1, at1) ← engine.take message «at» length
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          secondPart keys plan old_rounding1 sid kb message at1 val1
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual) := rfl

end Refine.Nunatak.Engine.Exchange
