-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Deal
import Rust.RangeKeys.Funs.Keygen
import Rust.RangeKeys.Funs.Shape
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::judge::{range_keys::judge::Complaint}::sized]:
    Source: 'range-keys/src/judge.rs' -/
def _root_.range_keys.judge.Complaint.sized
  (self : judge.Complaint) (group : shape.Group) : Result Bool := do
  if self.dealer < 1#usize
  then ok false
  else
    if self.dealer > group.n
    then ok false
    else
      if self.sender < 1#usize
      then ok false
      else
        if self.sender > group.n
        then ok false
        else
          if self.dealer = self.sender
          then ok false
          else
            let b ← shape.Shape.fits self.shape group
            if b
            then
              let i := alloc.vec.Vec.len self.terms.note
              if i > 255#usize
              then ok false
              else
                let i1 := alloc.vec.Vec.len self.lives
                let i2 ← 64#usize * group.n
                if i1 = i2
                then
                  let i3 := alloc.vec.Vec.len self.keys
                  let i4 ← 64#usize * group.n
                  if i3 = i4
                  then
                    let i5 := alloc.vec.Vec.len self.signature
                    let i6 ← mldsa.params.Set.sig_len group.list.set
                    if i5 = i6
                    then
                      let i7 := alloc.vec.Vec.len self.header
                      let i8 ← shape.Group.header_len group
                      if i7 = i8
                      then
                        let i9 := alloc.vec.Vec.len self.seal
                        let i10 ← shape.SEAL_LEN
                        if i9 = i10
                        then
                          let i11 := alloc.vec.Vec.len self.parcel
                          let i12 ←
                            deal.parcel_len group self.shape self.dealer
                              self.sender
                          ok (i11 = i12)
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
            else ok false

/-- [range_keys::judge::{range_keys::judge::Complaint}::convicts]:
    Source: 'range-keys/src/judge.rs' -/
def _root_.range_keys.judge.Complaint.convicts
  (self : judge.Complaint) (group : shape.Group) : Result Bool := do
  let b ← judge.Complaint.sized self group
  if b
  then
    let shape1 ← shape.Shape.encode self.shape
    let a ← shape.Group.name group
    let v ← shape.Group.rule group
    let s := alloc.vec.Vec.deref v
    let s1 ← lift (Array.to_slice shape1)
    let s2 := alloc.vec.Vec.deref self.lives
    let v1 ← nilas.certificate.Terms.encode self.terms
    let s3 := alloc.vec.Vec.deref v1
    let sid ← label.session a s s1 s2 s3
    let i ← lift (UScalar.cast .U8 self.dealer)
    let s4 := alloc.vec.Vec.deref self.keys
    let joined ← label.join sid i s4
    let i1 ← lift (UScalar.cast .U8 self.dealer)
    let s5 ← nilas.list.List.key group.list i1
    let s6 ← lift (Array.to_slice keygen.JOIN)
    let s7 ← lift (Array.to_slice joined)
    let s8 := alloc.vec.Vec.deref self.signature
    let b1 ← nilas.ext.verify group.list.set s5 s6 s7 s8
    if b1
    then
      let i2 ← self.dealer - 1#usize
      let i3 ← 64#usize * i2
      let i4 ← 64#usize * self.dealer
      let s9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          self.lives { start := i3, «end» := i4 }
      let s10 := alloc.vec.Vec.deref self.header
      let s11 := alloc.vec.Vec.deref self.seal
      let b2 ← deal.sealed sid self.dealer s9 s10 s11
      if b2
      then
        let v2 ← ext.kem_key self.seed
        let s12 := alloc.vec.Vec.deref v2
        let a1 ← label.key s12
        let s13 ← lift (Array.to_slice a1)
        let s14 := alloc.vec.Vec.deref self.parcel
        let leaf ← label.leaf s13 s14
        let i5 ← 64#usize * self.sender
        let i6 ← 64#usize + i5
        let i7 ← 64#usize * self.sender
        let i8 ← 128#usize + i7
        let s15 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) self.header { start := i6, «end» := i8 }
        let s16 ← lift (Array.to_slice leaf)
        let b3 ← wire.equal s15 s16
        if b3
        then
          let s17 := alloc.vec.Vec.deref self.parcel
          let secret ← deal.secret_of self.seed s17
          let s18 := alloc.vec.Vec.deref self.header
          let s19 := alloc.vec.Vec.deref self.parcel
          let r ←
            deal.receive group self.shape sid self.dealer self.sender s18 s19
              secret
          core.result.Result.is_err r
        else ok false
      else ok false
    else ok false
  else ok false

end range_keys
