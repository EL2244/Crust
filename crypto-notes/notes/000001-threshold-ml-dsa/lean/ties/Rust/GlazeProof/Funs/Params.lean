-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.Lppc
import Rust.GlazeProof.Funs.Relation
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::params::{impl core::cmp::PartialEq<glaze_proof::params::Params> for glaze_proof::params::Params}::eq]:
    Source: 'glaze/proof/src/params.rs' -/
def _root_.glaze_proof.params.Params.Insts.CoreCmpPartialEqParams.eq
  (self : params.Params) (other : params.Params) : Result Bool := do
  if self.lambda = other.lambda
  then
    if self.log_n = other.log_n
    then
      if self.grind = other.grind
      then
        if self.hash_bytes = other.hash_bytes
        then
          if self.salt_bytes = other.salt_bytes
          then
            if self.s = other.s
            then
              if self.lp = other.lp
              then
                if self.rho = other.rho
                then
                  if self.mu = other.mu
                  then
                    if self.beta = other.beta
                    then
                      if self.queries = other.queries
                      then
                        if self.eta = other.eta
                        then ok (self.kappa_digits = other.kappa_digits)
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [glaze_proof::params::degrees]: loop body 0:
    Source: 'glaze/proof/src/params.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.params.degrees_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (d : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some _ => let d1 ← alloc.vec.Vec.push d i
              ok (cont (iter1, d1))

/-- [glaze_proof::params::degrees]: loop 0:
    Source: 'glaze/proof/src/params.rs' -/
@[rust_loop]
def _root_.glaze_proof.params.degrees_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (d : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, d1) => params.degrees_loop0.body i iter1 d1)
    (iter, d)

/-- [glaze_proof::params::degrees]: loop body 1:
    Source: 'glaze/proof/src/params.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.params.degrees_loop1.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (d : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some _ => let d1 ← alloc.vec.Vec.push d i
              ok (cont (iter1, d1))

/-- [glaze_proof::params::degrees]: loop 1:
    Source: 'glaze/proof/src/params.rs' -/
@[rust_loop]
def _root_.glaze_proof.params.degrees_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (d : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, d1) => params.degrees_loop1.body i iter1 d1)
    (iter, d)

/-- [glaze_proof::params::degrees]:
    Source: 'glaze/proof/src/params.rs' -/
def _root_.glaze_proof.params.degrees (p : params.Params) : Result (alloc.vec.Vec Std.Usize) := do
  let l ← relation.Layout.new p.s p.kappa_digits
  let fr ← lppc.Frame.new p.s p.lp
  let d ← alloc.vec.from_elem core.clone.CloneUsize fr.dw l.rows
  let d1 ← params.degrees_loop0 { start := 0#usize, «end» := p.rho } fr.d1 d
  params.degrees_loop1 { start := 0#usize, «end» := p.rho } fr.dgl d1

/-- [glaze_proof::params::columns]: loop body 0:
    Source: 'glaze/proof/src/params.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.params.columns_loop.body
  (p : params.Params) (iter : alloc.vec.into_iter.IntoIter Std.Usize)
  (nu : Std.Usize) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter Std.Usize) × Std.Usize)
    (params.Params × Std.Usize))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done (p, nu))
  | some d =>
    let i ← d + 1#usize
    let i1 ← lift (core.num.Usize.saturating_sub i p.lp)
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i1 1#usize
    let i3 ← core.num.Usize.div_ceil i2 p.mu
    let nu1 ← nu + i3
    ok (cont (iter1, nu1))

/-- [glaze_proof::params::columns]: loop 0:
    Source: 'glaze/proof/src/params.rs' -/
@[rust_loop]
def _root_.glaze_proof.params.columns_loop
  (iter : alloc.vec.into_iter.IntoIter Std.Usize) (p : params.Params)
  (nu : Std.Usize) :
  Result (params.Params × Std.Usize)
  := do
  loop
    (fun (iter1, nu1) => params.columns_loop.body p iter1 nu1)
    (iter, nu)

/-- [glaze_proof::params::columns]:
    Source: 'glaze/proof/src/params.rs' -/
def _root_.glaze_proof.params.columns (p : params.Params) : Result Std.Usize := do
  let v ← params.degrees p
  let iter ← alloc.vec.IntoIteratorVec.into_iter v
  let (p1, nu) ← params.columns_loop iter p 0#usize
  core.num.Usize.div_ceil nu p1.beta

/-- [glaze_proof::params::{glaze_proof::params::Params}::level192]:
    Source: 'glaze/proof/src/params.rs' -/
def _root_.glaze_proof.params.Params.level192 : Result params.Params := do
  ok
    {
      lambda := 192#u32,
      hash_bytes := 48#usize,
      salt_bytes := 24#usize,
      s := 16#usize,
      lp := 6#usize,
      rho := 5#usize,
      mu := 16#usize,
      beta := 4#usize,
      log_n := 13#u32,
      queries := 27#usize,
      eta := 20#usize,
      grind := 12#u32,
      kappa_digits := 3#usize
    }

/-- [glaze_proof::params::{glaze_proof::params::Params}::level228]:
    Source: 'glaze/proof/src/params.rs' -/
def _root_.glaze_proof.params.Params.level228 : Result params.Params := do
  let p ← params.Params.level192
  ok
    {
      p
        with
        lambda := 228#u32,
        hash_bytes := 64#usize,
        salt_bytes := 32#usize,
        lp := 7#usize,
        rho := 6#usize,
        queries := 32#usize,
        eta := 22#usize
    }

/-- [glaze_proof::params::{glaze_proof::params::Params}::known]:
    Source: 'glaze/proof/src/params.rs' -/
def _root_.glaze_proof.params.Params.known (self : params.Params) : Result Bool := do
  let p ← params.Params.level192
  let b ← params.Params.Insts.CoreCmpPartialEqParams.eq self p
  if b
  then ok true
  else
    let p1 ← params.Params.level228
    params.Params.Insts.CoreCmpPartialEqParams.eq self p1

end glaze_proof
