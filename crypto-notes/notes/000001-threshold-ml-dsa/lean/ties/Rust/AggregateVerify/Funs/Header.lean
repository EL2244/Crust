-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Domains
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OraclePlain
import Rust.AggregateVerify.Funs.PinsFields
import Rust.AggregateVerify.Funs.RegisterMatrix
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiOpenError
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.PinsPin
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::header::{aggregate_verify::header::Version}::byte]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Version.byte (self : header.Version) : Result Std.U8 := do
  match self with
  | header.Version.Tree => ok 111#u8
  | header.Version.Level3 => ok 107#u8
  | header.Version.Ring => ok 119#u8
  | header.Version.Module => ok 125#u8

/-- [aggregate_verify::header::salt_of]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.salt_of
  (sigma : Array Std.U64 7#usize) : Result (Array Std.U64 7#usize) := do
  let i ← Array.index_usize sigma 0#usize
  let i1 ← Array.index_usize sigma 1#usize
  let i2 ← Array.index_usize sigma 2#usize
  let i3 ← Array.index_usize sigma 3#usize
  let i4 ← Array.index_usize sigma 4#usize
  let i5 ← Array.index_usize sigma 5#usize
  let i6 ← lift (~~~ 31#u64)
  let i7 ← lift (i5 &&& i6)
  let i8 ← Array.index_usize sigma 6#usize
  ok (Array.make 7#usize [ i, i1, i2, i3, i4, i7, i8 ])

/-- [aggregate_verify::header::{impl core::cmp::PartialEq<aggregate_verify::header::Version> for aggregate_verify::header::Version}::eq]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Version.Insts.CoreCmpPartialEqVersion.eq
  (self : header.Version) (other : header.Version) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [aggregate_verify::header::{aggregate_verify::header::Version}::serves]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Version.serves
  (self : header.Version) (s : header.Version) : Result Bool := do
  header.Version.Insts.CoreCmpPartialEqVersion.eq self s

/-- Trait implementation: [aggregate_verify::header::{impl core::cmp::PartialEq<aggregate_verify::header::Version> for aggregate_verify::header::Version}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
impl_def header.Version.Insts.CoreCmpPartialEqVersion : core.cmp.PartialEq
  header.Version header.Version := {
  eq := header.Version.Insts.CoreCmpPartialEqVersion.eq
  ne := core.cmp.PartialEq.ne.trait_default
    header.Version.Insts.CoreCmpPartialEqVersion
}

/-- [aggregate_verify::header::LARGE_LN]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.header.LARGE_LN : Std.U8 := 12#u8

/-- [aggregate_verify::header::class_of]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.class_of
  (s : header.Version) (n : Std.U64) : Result (Option (Std.U8 × Std.U8)) := do
  if 1#u64 <= n
  then
    if n <= 256#u64
    then ok (some (8#u8, 8#u8))
    else
      if 257#u64 <= n
      then
        if n <= 1024#u64
        then ok (some (10#u8, 10#u8))
        else
          if 1025#u64 <= n
          then
            if n <= 16384#u64
            then
              match s with
              | header.Version.Tree => ok (some (14#u8, 10#u8))
              | header.Version.Level3 =>
                if 1025#u64 <= n
                then
                  if n <= 16320#u64
                  then
                    if 1025#u64 <= n
                    then if n <= 16128#u64
                         then ok none
                         else ok none
                    else ok none
                  else
                    if 1025#u64 <= n
                    then if n <= 16128#u64
                         then ok none
                         else ok none
                    else ok none
                else
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
              | header.Version.Ring =>
                if 1025#u64 <= n
                then
                  if n <= 16320#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else
                    if 1025#u64 <= n
                    then if n <= 16128#u64
                         then ok none
                         else ok none
                    else ok none
                else
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
              | header.Version.Module =>
                if 1025#u64 <= n
                then
                  if n <= 16320#u64
                  then
                    if 1025#u64 <= n
                    then
                      if n <= 16128#u64
                      then ok (some (14#u8, header.LARGE_LN))
                      else ok none
                    else ok none
                  else
                    if 1025#u64 <= n
                    then
                      if n <= 16128#u64
                      then ok (some (14#u8, header.LARGE_LN))
                      else ok none
                    else ok none
                else
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16320#u64
                then
                  match s with
                  | header.Version.Tree =>
                    if 1025#u64 <= n
                    then if n <= 16128#u64
                         then ok none
                         else ok none
                    else ok none
                  | header.Version.Level3 =>
                    if 1025#u64 <= n
                    then if n <= 16128#u64
                         then ok none
                         else ok none
                    else ok none
                  | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
                  | header.Version.Module =>
                    if 1025#u64 <= n
                    then
                      if n <= 16128#u64
                      then ok (some (14#u8, header.LARGE_LN))
                      else ok none
                    else ok none
                else
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then
                      match s with
                      | header.Version.Tree => ok none
                      | header.Version.Level3 => ok none
                      | header.Version.Ring => ok none
                      | header.Version.Module =>
                        ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then
                    match s with
                    | header.Version.Tree => ok none
                    | header.Version.Level3 => ok none
                    | header.Version.Ring => ok none
                    | header.Version.Module =>
                      ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
          else
            if 1025#u64 <= n
            then
              if n <= 16320#u64
              then
                match s with
                | header.Version.Tree =>
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                | header.Version.Level3 =>
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
                | header.Version.Module =>
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then
                    match s with
                    | header.Version.Tree => ok none
                    | header.Version.Level3 => ok none
                    | header.Version.Ring => ok none
                    | header.Version.Module =>
                      ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then
                  match s with
                  | header.Version.Tree => ok none
                  | header.Version.Level3 => ok none
                  | header.Version.Ring => ok none
                  | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
      else
        if 1025#u64 <= n
        then
          if n <= 16384#u64
          then
            match s with
            | header.Version.Tree => ok (some (14#u8, 10#u8))
            | header.Version.Level3 =>
              if 1025#u64 <= n
              then
                if n <= 16320#u64
                then
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                else
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
            | header.Version.Ring =>
              if 1025#u64 <= n
              then
                if n <= 16320#u64
                then ok (some (14#u8, header.LARGE_LN))
                else
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
            | header.Version.Module =>
              if 1025#u64 <= n
              then
                if n <= 16320#u64
                then
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
                else
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
          else
            if 1025#u64 <= n
            then
              if n <= 16320#u64
              then
                match s with
                | header.Version.Tree =>
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                | header.Version.Level3 =>
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
                | header.Version.Module =>
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then
                    match s with
                    | header.Version.Tree => ok none
                    | header.Version.Level3 => ok none
                    | header.Version.Ring => ok none
                    | header.Version.Module =>
                      ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then
                  match s with
                  | header.Version.Tree => ok none
                  | header.Version.Level3 => ok none
                  | header.Version.Ring => ok none
                  | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
        else
          if 1025#u64 <= n
          then
            if n <= 16320#u64
            then
              match s with
              | header.Version.Tree =>
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
              | header.Version.Level3 =>
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
              | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
              | header.Version.Module =>
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then
                  match s with
                  | header.Version.Tree => ok none
                  | header.Version.Level3 => ok none
                  | header.Version.Ring => ok none
                  | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
          else
            if 1025#u64 <= n
            then
              if n <= 16128#u64
              then
                match s with
                | header.Version.Tree => ok none
                | header.Version.Level3 => ok none
                | header.Version.Ring => ok none
                | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
              else ok none
            else ok none
  else
    if 257#u64 <= n
    then
      if n <= 1024#u64
      then ok (some (10#u8, 10#u8))
      else
        if 1025#u64 <= n
        then
          if n <= 16384#u64
          then
            match s with
            | header.Version.Tree => ok (some (14#u8, 10#u8))
            | header.Version.Level3 =>
              if 1025#u64 <= n
              then
                if n <= 16320#u64
                then
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                else
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
            | header.Version.Ring =>
              if 1025#u64 <= n
              then
                if n <= 16320#u64
                then ok (some (14#u8, header.LARGE_LN))
                else
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
            | header.Version.Module =>
              if 1025#u64 <= n
              then
                if n <= 16320#u64
                then
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
                else
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
          else
            if 1025#u64 <= n
            then
              if n <= 16320#u64
              then
                match s with
                | header.Version.Tree =>
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                | header.Version.Level3 =>
                  if 1025#u64 <= n
                  then if n <= 16128#u64
                       then ok none
                       else ok none
                  else ok none
                | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
                | header.Version.Module =>
                  if 1025#u64 <= n
                  then
                    if n <= 16128#u64
                    then ok (some (14#u8, header.LARGE_LN))
                    else ok none
                  else ok none
              else
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then
                    match s with
                    | header.Version.Tree => ok none
                    | header.Version.Level3 => ok none
                    | header.Version.Ring => ok none
                    | header.Version.Module =>
                      ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then
                  match s with
                  | header.Version.Tree => ok none
                  | header.Version.Level3 => ok none
                  | header.Version.Ring => ok none
                  | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
        else
          if 1025#u64 <= n
          then
            if n <= 16320#u64
            then
              match s with
              | header.Version.Tree =>
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
              | header.Version.Level3 =>
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
              | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
              | header.Version.Module =>
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then
                  match s with
                  | header.Version.Tree => ok none
                  | header.Version.Level3 => ok none
                  | header.Version.Ring => ok none
                  | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
          else
            if 1025#u64 <= n
            then
              if n <= 16128#u64
              then
                match s with
                | header.Version.Tree => ok none
                | header.Version.Level3 => ok none
                | header.Version.Ring => ok none
                | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
              else ok none
            else ok none
    else
      if 1025#u64 <= n
      then
        if n <= 16384#u64
        then
          match s with
          | header.Version.Tree => ok (some (14#u8, 10#u8))
          | header.Version.Level3 =>
            if 1025#u64 <= n
            then
              if n <= 16320#u64
              then
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
              else
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
            else
              if 1025#u64 <= n
              then if n <= 16128#u64
                   then ok none
                   else ok none
              else ok none
          | header.Version.Ring =>
            if 1025#u64 <= n
            then
              if n <= 16320#u64
              then ok (some (14#u8, header.LARGE_LN))
              else
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
            else
              if 1025#u64 <= n
              then if n <= 16128#u64
                   then ok none
                   else ok none
              else ok none
          | header.Version.Module =>
            if 1025#u64 <= n
            then
              if n <= 16320#u64
              then
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
              else
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
        else
          if 1025#u64 <= n
          then
            if n <= 16320#u64
            then
              match s with
              | header.Version.Tree =>
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
              | header.Version.Level3 =>
                if 1025#u64 <= n
                then if n <= 16128#u64
                     then ok none
                     else ok none
                else ok none
              | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
              | header.Version.Module =>
                if 1025#u64 <= n
                then
                  if n <= 16128#u64
                  then ok (some (14#u8, header.LARGE_LN))
                  else ok none
                else ok none
            else
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then
                  match s with
                  | header.Version.Tree => ok none
                  | header.Version.Level3 => ok none
                  | header.Version.Ring => ok none
                  | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
          else
            if 1025#u64 <= n
            then
              if n <= 16128#u64
              then
                match s with
                | header.Version.Tree => ok none
                | header.Version.Level3 => ok none
                | header.Version.Ring => ok none
                | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
              else ok none
            else ok none
      else
        if 1025#u64 <= n
        then
          if n <= 16320#u64
          then
            match s with
            | header.Version.Tree =>
              if 1025#u64 <= n
              then if n <= 16128#u64
                   then ok none
                   else ok none
              else ok none
            | header.Version.Level3 =>
              if 1025#u64 <= n
              then if n <= 16128#u64
                   then ok none
                   else ok none
              else ok none
            | header.Version.Ring => ok (some (14#u8, header.LARGE_LN))
            | header.Version.Module =>
              if 1025#u64 <= n
              then
                if n <= 16128#u64
                then ok (some (14#u8, header.LARGE_LN))
                else ok none
              else ok none
          else
            if 1025#u64 <= n
            then
              if n <= 16128#u64
              then
                match s with
                | header.Version.Tree => ok none
                | header.Version.Level3 => ok none
                | header.Version.Ring => ok none
                | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
              else ok none
            else ok none
        else
          if 1025#u64 <= n
          then
            if n <= 16128#u64
            then
              match s with
              | header.Version.Tree => ok none
              | header.Version.Level3 => ok none
              | header.Version.Ring => ok none
              | header.Version.Module => ok (some (14#u8, header.LARGE_LN))
            else ok none
          else ok none

/-- [aggregate_verify::header::total_of]: loop body 0:
    Source: 'aggregate/verify/src/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.header.total_of_loop.body
  (weights : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (total : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) (Option
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some total))
  | some i =>
    let i1 ← Slice.index_usize weights i
    let o1 ← lift (U64.checked_add total i1)
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (cont (iter1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Std.U64 residual
      ok (done o2)

/-- [aggregate_verify::header::total_of]: loop 0:
    Source: 'aggregate/verify/src/header.rs' -/
@[rust_loop]
def _root_.aggregate_verify.header.total_of_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U64)
  (total : Std.U64) :
  Result (Option Std.U64)
  := do
  loop
    (fun (iter1, total1) => header.total_of_loop.body weights iter1 total1)
    (iter, total)

/-- [aggregate_verify::header::total_of]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.total_of (weights : Slice Std.U64) : Result (Option Std.U64) := do
  let i := Slice.len weights
  header.total_of_loop { start := 0#usize, «end» := i } weights 0#u64

/-- [aggregate_verify::header::{aggregate_verify::header::Id}::of]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.of (words : Slice Std.U64) : Result header.Id := do
  let a ← oracle.plain.list_id words
  ok a

/-- [aggregate_verify::header::all_one]: loop body 0:
    Source: 'aggregate/verify/src/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.header.all_one_loop.body
  (weights : Slice Std.U64) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let i1 ← Slice.index_usize weights i
    if i1 != 1#u64
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::header::all_one]: loop 0:
    Source: 'aggregate/verify/src/header.rs' -/
@[rust_loop]
def _root_.aggregate_verify.header.all_one_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U64) :
  Result Bool
  := do
  loop
    (fun iter1 => header.all_one_loop.body weights iter1)
    iter

/-- [aggregate_verify::header::all_one]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.all_one (weights : Slice Std.U64) : Result Bool := do
  let i := Slice.len weights
  header.all_one_loop { start := 0#usize, «end» := i } weights

/-- [aggregate_verify::header::ROOT_WORDS]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.header.ROOT_WORDS : Result Std.Usize := shake.hw 4#usize

/-- [aggregate_verify::header::SALT_BYTES]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.header.SALT_BYTES : Std.Usize := 56#usize

/-- [aggregate_verify::header::DRAWN_WORDS]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.header.DRAWN_WORDS : Result Std.Usize := header.SALT_BYTES / 8#usize

/-- [aggregate_verify::header::HEAD]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.header.HEAD : Result Std.Usize := do
  let i ← header.ROOT_WORDS
  let i1 ← 1#usize + i
  let i2 ← header.DRAWN_WORDS
  i1 + i2

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::from_parts]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.from_parts
  (version : header.Version) (root : Slice Std.U64)
  (sigma : Array Std.U64 7#usize) (weights : Slice Std.U64) :
  Result (Option header.Header)
  := do
  let i := Slice.len weights
  let n ← lift (UScalar.cast .U64 i)
  let o ← header.class_of version n
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (lc, ln) := val
    let unit ← header.all_one weights
    let i1 ← header.Version.byte version
    let i2 ← lift (core.convert.num.FromU64U8.from i1)
    let i3 ← lift (core.convert.num.FromU64Bool.from unit)
    let i4 ← i3 <<< 8#i32
    let i5 ← lift (i2 ||| i4)
    let i6 ← n <<< 32#i32
    let i7 ← lift (i5 ||| i6)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i7 ] : Array Std.U64
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret root
    let s ← lift (Array.to_slice sigma)
    let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret1 s
    let i8 := alloc.vec.Vec.len ret2
    let i9 ← header.HEAD
    if i8 != i9
    then ok none
    else
      let words ←
        if unit
        then ok ret2
        else alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret2 weights
      let i10 ← lift (UScalar.cast .U32 n)
      let o1 ← header.total_of weights
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 := alloc.vec.Vec.deref words
        let i11 ← header.Id.of s1
        ok (some
          { version, n := i10, lc, ln, words, total := val1, id := i11 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          header.Header residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      header.Header residual

/-- [aggregate_verify::header::DIGITS]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.header.DIGITS : Std.Usize := 11#usize

/-- [aggregate_verify::header::MODULE_SPARE]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.header.MODULE_SPARE : Result Std.Usize := do
  let i ← core.num.Usize.div_ceil header.DIGITS register.matrix.WIDTH
  let i1 ← i * register.matrix.RANK
  let i2 ← i1 + header.DIGITS
  let i3 ← core.num.Usize.div_ceil i2 2#usize
  core.num.Usize.next_power_of_two i3

/-- [aggregate_verify::header::RING_SPARE]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.header.RING_SPARE : Std.Usize := 16#usize

/-- [aggregate_verify::header::{aggregate_verify::header::Version}::spare]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Version.spare (self : header.Version) : Result Std.Usize := do
  let b : Bool ←
    match self with
    | header.Version.Tree => ok false
    | header.Version.Level3 => ok false
    | header.Version.Ring => ok false
    | header.Version.Module => ok true
  if b
  then header.MODULE_SPARE
  else ok header.RING_SPARE

/-- [aggregate_verify::header::{aggregate_verify::header::Version}::wide]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Version.wide (self : header.Version) : Result Bool := do
  match self with
  | header.Version.Tree => ok false
  | header.Version.Level3 => ok false
  | header.Version.Ring => ok true
  | header.Version.Module => ok true

/-- [aggregate_verify::header::keys_a_shard]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.keys_a_shard
  (s : header.Version) (lc : Std.U8) (ln : Std.U8) : Result Std.U32 := do
  let b ← header.Version.wide s
  if b
  then
    if lc > ln
    then
      let i ← 1#u32 <<< ln
      let i1 ← header.Version.spare s
      let i2 ← lift (UScalar.cast .U32 i1)
      i - i2
    else 1#u32 <<< ln
  else 1#u32 <<< ln

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{impl core::ops::function::FnMut<(usize,), u64> for aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{closure}<'_0>}::call_mut]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.sigma.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  (c : header.Header.sigma.closure) (tupled_args : Std.Usize) :
  Result (Std.U64 × header.Header.sigma.closure)
  := do
  let i ← header.ROOT_WORDS
  let i1 ← 1#usize + i
  let i2 ← i1 + tupled_args
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
      c.words i2
  ok (i3, c)

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{impl core::ops::function::FnOnce<(usize,), u64> for aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{closure}<'_0>}::call_once]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.sigma.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
  (c : header.Header.sigma.closure) (i : Std.Usize) : Result Std.U64 := do
  let (i1, _) ←
    header.Header.sigma.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      c i
  ok i1

/-- Trait implementation: [aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{impl core::ops::function::FnOnce<(usize,), u64> for aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{closure}<'_0>}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Header.sigma.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 :
  core.ops.function.FnOnce header.Header.sigma.closure Std.Usize Std.U64 := {
  call_once :=
    header.Header.sigma.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
}

/-- Trait implementation: [aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{impl core::ops::function::FnMut<(usize,), u64> for aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{closure}<'_0>}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Header.sigma.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 :
  core.ops.function.FnMut header.Header.sigma.closure Std.Usize Std.U64 := {
  FnOnceInst :=
    header.Header.sigma.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
  call_mut :=
    header.Header.sigma.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
}

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::sigma]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.sigma
  (self : header.Header) : Result (Array Std.U64 7#usize) := do
  core.array.from_fn 7#usize
    header.Header.sigma.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 self

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::n]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.impl.n (self : header.Header) : Result Std.U32 := do
  ok self.n

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::version]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.impl.version
  (self : header.Header) : Result header.Version := do
  ok self.version

/-- [aggregate_verify::header::{impl core::cmp::PartialEq<aggregate_verify::header::Id> for aggregate_verify::header::Id}::eq]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.Insts.CoreCmpPartialEqId.eq
  (self : header.Id) (other : header.Id) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- [aggregate_verify::header::{impl core::cmp::PartialEq<aggregate_verify::header::Header> for aggregate_verify::header::Header}::eq]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.Insts.CoreCmpPartialEqHeader.eq
  (self : header.Header) (other : header.Header) : Result Bool := do
  if self.n = other.n
  then
    if self.lc = other.lc
    then
      if self.ln = other.ln
      then
        if self.total = other.total
        then
          let b ←
            header.Version.Insts.CoreCmpPartialEqVersion.eq self.version
              other.version
          if b
          then
            let b1 ←
              alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64
                self.words other.words
            if b1
            then header.Id.Insts.CoreCmpPartialEqId.eq self.id other.id
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [aggregate_verify::header::{impl core::cmp::PartialEq<aggregate_verify::header::Header> for aggregate_verify::header::Header}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
impl_def header.Header.Insts.CoreCmpPartialEqHeader : core.cmp.PartialEq
  header.Header header.Header := {
  eq := header.Header.Insts.CoreCmpPartialEqHeader.eq
  ne := core.cmp.PartialEq.ne.trait_default
    header.Header.Insts.CoreCmpPartialEqHeader
}

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::open::{impl core::ops::function::FnOnce<(aggregate_verify::base::Error,), aggregate_verify::api::open_error::OpenError> for aggregate_verify::header::{aggregate_verify::header::Header}::open::{closure}}::call_once]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.open.closure.Insts.CoreOpsFunctionFnOnceTupleErrorOpenError.call_once
  (c : header.Header.open.closure) (tupled_args : base.Error) :
  Result api.open_error.OpenError
  := do
  ok api.open_error.OpenError.Malformed

/-- Trait implementation: [aggregate_verify::header::{aggregate_verify::header::Header}::open::{impl core::ops::function::FnOnce<(aggregate_verify::base::Error,), aggregate_verify::api::open_error::OpenError> for aggregate_verify::header::{aggregate_verify::header::Header}::open::{closure}}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Header.open.closure.Insts.CoreOpsFunctionFnOnceTupleErrorOpenError :
  core.ops.function.FnOnce header.Header.open.closure base.Error
  api.open_error.OpenError := {
  call_once :=
    header.Header.open.closure.Insts.CoreOpsFunctionFnOnceTupleErrorOpenError.call_once
}

/-- [aggregate_verify::header::{aggregate_verify::header::Version}::from_byte]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Version.from_byte
  (b : Std.U8) : Result (Option header.Version) := do
  match b with
  | 111#uscalar => ok (some header.Version.Tree)
  | 107#uscalar => ok (some header.Version.Level3)
  | 119#uscalar => ok (some header.Version.Ring)
  | 125#uscalar => ok (some header.Version.Module)
  | _ => ok none

/-- [aggregate_verify::header::MAX_BYTES]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.header.MAX_BYTES : Result Std.Usize := do
  let i ← domains.MAX_KEYS
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← header.HEAD
  let i3 ← i2 + i1
  8#usize * i3

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::open]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.open
  (entry : header.Version) (bytes1 : Slice Std.U8) (trusted : header.Id) :
  Result (core.result.Result header.Header api.open_error.OpenError)
  := do
  let b ← core.slice.Slice.is_empty bytes1
  if b
  then ok (core.result.Result.Err api.open_error.OpenError.Malformed)
  else
    let i := Slice.len bytes1
    let i1 ← header.MAX_BYTES
    if i > i1
    then ok (core.result.Result.Err api.open_error.OpenError.Malformed)
    else
      let r ← base.words bytes1
      let r1 ←
        core.result.Result.map_err
          header.Header.open.closure.Insts.CoreOpsFunctionFnOnceTupleErrorOpenError
          r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let w0 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            val 0#usize
        let i2 ← lift (UScalar.cast .U8 w0)
        let i3 ← header.Version.byte entry
        let r2 ← base.demand (i2 = i3) api.open_error.OpenError.UnknownVersion
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i4 ← lift (UScalar.cast .U8 w0)
          let named ← header.Version.from_byte i4
          let version ← lift (core.option.Option.unwrap_or named entry)
          let s := alloc.vec.Vec.deref val
          let id ← header.Id.of s
          let b1 ← header.Id.Insts.CoreCmpPartialEqId.eq trusted id
          let r3 ← base.demand b1 api.open_error.OpenError.WrongId
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i5 ← w0 >>> 8#i32
            let i6 ← lift (i5 &&& 1#u64)
            let n ← w0 >>> 32#i32
            let i7 ← lift (w0 &&& 4294966784#u64)
            if i7 != 0#u64
            then ok (core.result.Result.Err api.open_error.OpenError.Malformed)
            else
              let o ← header.class_of version n
              let r4 ←
                core.option.Option.ok_or o api.open_error.OpenError.Malformed
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let (lc, ln) := val1
                let i8 := alloc.vec.Vec.len val
                let (unit, i9) ←
                  if i6 = 1#u64
                  then ok (true, 0#usize)
                  else
                    do
                    let i10 ← lift (UScalar.cast .Usize n)
                    ok (false, i10)
                let i10 ← header.HEAD
                let i11 ← i10 + i9
                if i8 != i11
                then
                  ok (core.result.Result.Err
                    api.open_error.OpenError.Malformed)
                else
                  let i12 ← header.HEAD
                  let weights ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)
                      val { start := i12 }
                  let b2 ←
                    core.slice.Slice.contains core.cmp.PartialEqU64 weights
                      0#u64
                  if b2
                  then
                    ok (core.result.Result.Err
                      api.open_error.OpenError.Malformed)
                  else
                    if unit
                    then
                      let i13 ← lift (UScalar.cast .U32 n)
                      ok (core.result.Result.Ok
                        {
                          version,
                          n := i13,
                          lc,
                          ln,
                          words := val,
                          total := n,
                          id
                        })
                    else
                      let b3 ← header.all_one weights
                      if b3
                      then
                        ok (core.result.Result.Err
                          api.open_error.OpenError.Malformed)
                      else
                        let o1 ← header.total_of weights
                        let r5 ←
                          core.option.Option.ok_or o1
                            api.open_error.OpenError.Malformed
                        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf4 with
                        | core.ops.control_flow.ControlFlow.Continue val2 =>
                          let i13 ← lift (UScalar.cast .U32 n)
                          ok (core.result.Result.Ok
                            {
                              version,
                              n := i13,
                              lc,
                              ln,
                              words := val,
                              total := val2,
                              id
                            })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            header.Header (core.convert.FromSame
                            api.open_error.OpenError) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  header.Header (core.convert.FromSame
                  api.open_error.OpenError) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              header.Header (core.convert.FromSame api.open_error.OpenError)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            header.Header (core.convert.FromSame api.open_error.OpenError)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          header.Header (core.convert.FromSame api.open_error.OpenError)
          residual

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::id]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.impl.id (self : header.Header) : Result header.Id := do
  ok self.id

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::lc]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.impl.lc (self : header.Header) : Result Std.U8 := do
  ok self.lc

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::ln]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.impl.ln (self : header.Header) : Result Std.U8 := do
  ok self.ln

/-- [aggregate_verify::systems::serves]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.serves (c : header.Header) (p : pins.pin.Pin) : Result Bool := do
  let i ← pins.fields.Pin.version p
  let v ← header.Header.impl.version c
  let i1 ← header.Version.byte v
  if i = i1
  then
    let i2 ← pins.fields.Pin.lc p
    let i3 ← header.Header.impl.lc c
    if i2 = i3
    then
      let i4 ← pins.fields.Pin.ln p
      let i5 ← header.Header.impl.ln c
      ok (i4 = i5)
    else ok false
  else ok false

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::keys_a_shard]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.keys_a_shard (self : header.Header) : Result Std.U32 := do
  header.keys_a_shard self.version self.lc self.ln

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::root]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.root (self : header.Header) : Result (Slice Std.U64) := do
  let i ← header.ROOT_WORDS
  let i1 ← 1#usize + i
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
    self.words { start := 1#usize, «end» := i1 }

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::id_ref]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.id_ref (self : header.Header) : Result header.Id := do
  ok self.id

/-- [aggregate_verify::header::{aggregate_verify::header::Id}::words]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.words (self : header.Id) : Result (Array Std.U64 8#usize) := do
  ok self

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::total]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.impl.total (self : header.Header) : Result Std.U64 := do
  ok self.total

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::weight]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.weight
  (self : header.Header) (i : Std.Usize) : Result Std.U64 := do
  let i1 ← header.HEAD
  let i2 ← i1 + i
  let i3 := alloc.vec.Vec.len self.words
  if i2 < i3
  then
    let i4 ← header.HEAD
    let i5 ← i4 + i
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.words i5
  else ok 1#u64

/-- [aggregate_verify::header::RING_KEYS]
    Source: 'aggregate/verify/src/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.header.RING_KEYS : Result Std.U64 := do
  let i ← header.keys_a_shard header.Version.Ring 14#u8 header.LARGE_LN
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← 14#u8 - header.LARGE_LN
  i1 <<< i2

/-- [aggregate_verify::header::{impl core::clone::Clone for aggregate_verify::header::Id}::clone]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.Insts.CoreCloneClone.clone
  (self : header.Id) : Result header.Id := do
  ok self

/-- [aggregate_verify::header::{aggregate_verify::header::Id}::trusted]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.trusted (bytes1 : Slice Std.U8) : Result (Option header.Id) := do
  let r ← core.array.TryFromSharedArraySlice.try_from 64#usize bytes1
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice val)
    let r1 ← base.words s
    let o1 ← core.result.Result.ok r1
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64)
          val1 ()
      let r2 ←
        core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU64
          s1
      let o2 ← core.result.Result.ok r2
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => ok (some val2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          header.Id residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        header.Id residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      header.Id residual

/-- [aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{impl core::ops::function::FnMut<(usize,), u8> for aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{closure}<'_0>}::call_mut]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
  (c : header.Id.to_bytes.closure) (tupled_args : Std.Usize) :
  Result (Std.U8 × header.Id.to_bytes.closure)
  := do
  let i ← tupled_args / 8#usize
  let i1 ← Array.index_usize c i
  let i2 ← tupled_args % 8#usize
  let i3 ← 8#usize * i2
  let i4 ← i1 >>> i3
  let i5 ← lift (UScalar.cast .U8 i4)
  ok (i5, c)

/-- [aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{impl core::ops::function::FnOnce<(usize,), u8> for aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{closure}<'_0>}::call_once]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8.call_once
  (c : header.Id.to_bytes.closure) (i : Std.Usize) : Result Std.U8 := do
  let (i1, _) ←
    header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
      c i
  ok i1

/-- Trait implementation: [aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{impl core::ops::function::FnOnce<(usize,), u8> for aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{closure}<'_0>}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8 :
  core.ops.function.FnOnce header.Id.to_bytes.closure Std.Usize Std.U8 := {
  call_once :=
    header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8.call_once
}

/-- Trait implementation: [aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{impl core::ops::function::FnMut<(usize,), u8> for aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{closure}<'_0>}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 :
  core.ops.function.FnMut header.Id.to_bytes.closure Std.Usize Std.U8 := {
  FnOnceInst :=
    header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8
  call_mut :=
    header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
}

/-- [aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Id.to_bytes
  (self : header.Id) : Result (Array Std.U8 64#usize) := do
  core.array.from_fn 64#usize
    header.Id.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 self

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::to_bytes]: loop body 0:
    Source: 'aggregate/verify/src/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.header.Header.to_bytes_loop.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (bytes1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s
    ok (cont (iter1, bytes2))

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::to_bytes]: loop 0:
    Source: 'aggregate/verify/src/header.rs' -/
@[rust_loop]
def _root_.aggregate_verify.header.Header.to_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (bytes1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes2) => header.Header.to_bytes_loop.body v iter1 bytes2)
    (iter, bytes1)

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::to_bytes]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.to_bytes
  (self : header.Header) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.words
  let i1 ← 8#usize * i
  let bytes1 := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len self.words
  header.Header.to_bytes_loop { start := 0#usize, «end» := i2 } self.words
    bytes1

end aggregate_verify
