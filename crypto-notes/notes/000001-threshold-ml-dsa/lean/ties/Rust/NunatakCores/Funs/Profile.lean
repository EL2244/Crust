-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.CoreSrcOption
import Rust.NunatakCores.Funs.CoreSrcTuple
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.Euclid
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::profile::CORE]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.profile.CORE : Std.Usize := 1536#usize

/-- [nunatak_cores::profile::NONCE]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.profile.NONCE : Std.Usize := 1280#usize

/-- [nunatak_cores::profile::NONE]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.NONE : (Std.Usize × Std.I32) := (0#usize, 0#i32)

/-- [nunatak_cores::profile::WIDE_EIGHT]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.WIDE_EIGHT
  : Array (Array (Std.Usize × Std.I32) 4#usize) 16#usize :=
  Array.make 16#usize [
    Array.make 4#usize [
      (2#usize, 1#i32), (3#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (4#usize, 1#i32), (5#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (6#usize, 1#i32), (7#usize, 1#i32), (8#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (9#usize, 1#i32), (10#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (11#usize, 1#i32), (12#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (13#usize, 1#i32), (14#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (17#usize, 1#i32), (18#usize, 1#i32), (19#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (21#usize, 1#i32), (24#usize, (-1)#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (16#usize, 1#i32), (26#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (25#usize, 1#i32), (15#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (0#usize, 1#i32), (27#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (24#usize, 1#i32), (28#usize, 1#i32), (29#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (22#usize, 1#i32), (23#usize, 1#i32), (27#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (20#usize, 1#i32), (21#usize, (-1)#i32), (25#usize, (-1)#i32), (28#usize,
      1#i32)
      ],
    Array.make 4#usize [
      (1#usize, 1#i32), (26#usize, 1#i32), (30#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (23#usize, 1#i32), (29#usize, (-1)#i32), (30#usize, (-1)#i32),
      profile.NONE
      ]
    ]

/-- [nunatak_cores::profile::SPARE_EIGHT]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.SPARE_EIGHT
  : Array (Array (Std.Usize × Std.I32) 4#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 4#usize [
      (1#usize, 1#i32), (2#usize, 1#i32), (3#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (5#usize, 1#i32), (6#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (7#usize, 1#i32), (8#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (9#usize, 1#i32), (10#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (11#usize, 1#i32), (12#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (18#usize, 1#i32), (13#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (15#usize, 1#i32), (16#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (17#usize, 1#i32), (19#usize, 1#i32), (20#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (14#usize, 1#i32), (4#usize, 1#i32), (13#usize, 1#i32), (20#usize,
      (-1)#i32)
      ],
    Array.make 4#usize [
      (0#usize, 1#i32), (14#usize, (-1)#i32), (15#usize, (-1)#i32), (19#usize,
      1#i32)
      ]
    ]

/-- [nunatak_cores::profile::SPARE_FOUR]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.SPARE_FOUR : Array (Array (Std.Usize × Std.I32) 4#usize) 5#usize :=
  Array.make 5#usize [
    Array.make 4#usize [
      (0#usize, 1#i32), (1#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (2#usize, 1#i32), (3#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (4#usize, 1#i32), (5#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (8#usize, 1#i32), (9#usize, 1#i32), (6#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (7#usize, 1#i32), (8#usize, (-1)#i32), (6#usize, 1#i32), profile.NONE
      ]
    ]

/-- [nunatak_cores::profile::SPARE_THREE]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.SPARE_THREE
  : Array (Array (Std.Usize × Std.I32) 4#usize) 5#usize :=
  Array.make 5#usize [
    Array.make 4#usize [
      (0#usize, 1#i32), (1#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (2#usize, 1#i32), (3#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (4#usize, 1#i32), (5#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (7#usize, 1#i32), (8#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (6#usize, 1#i32), (7#usize, (-1)#i32), profile.NONE, profile.NONE
      ]
    ]

/-- [nunatak_cores::profile::SPARE_TWO]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.SPARE_TWO : Array (Array (Std.Usize × Std.I32) 4#usize) 2#usize :=
  Array.make 2#usize [
    Array.make 4#usize [
      (1#usize, 1#i32), (2#usize, 1#i32), (3#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (0#usize, 1#i32), (1#usize, (-1)#i32), (3#usize, 1#i32), profile.NONE
      ]
    ]

/-- [nunatak_cores::profile::EIGHT]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.EIGHT : Array (Array (Std.Usize × Std.I32) 4#usize) 12#usize :=
  Array.make 12#usize [
    Array.make 4#usize [
      (0#usize, 1#i32), (1#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (2#usize, 1#i32), (3#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (5#usize, 1#i32), (6#usize, 1#i32), (7#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (8#usize, 1#i32), (9#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (14#usize, 1#i32), (15#usize, 1#i32), (16#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (20#usize, 1#i32), (13#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (12#usize, 1#i32), (22#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (17#usize, 1#i32), (10#usize, (-1)#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (10#usize, 1#i32), (11#usize, 1#i32), (21#usize, 1#i32), (23#usize,
      1#i32)
      ],
    Array.make 4#usize [
      (4#usize, 1#i32), (19#usize, 1#i32), (20#usize, (-1)#i32), (21#usize,
      1#i32)
      ],
    Array.make 4#usize [
      (18#usize, 1#i32), (23#usize, 1#i32), (24#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (19#usize, 1#i32), (22#usize, 1#i32), (24#usize, (-1)#i32), profile.NONE
      ]
    ]

/-- [nunatak_cores::profile::SIX]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.SIX : Array (Array (Std.Usize × Std.I32) 4#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 4#usize [
      (4#usize, 1#i32), (5#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (6#usize, 1#i32), (7#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (8#usize, 1#i32), (9#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (10#usize, 1#i32), (11#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (12#usize, 1#i32), (16#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (3#usize, 1#i32), (13#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (14#usize, 1#i32), (15#usize, 1#i32), (17#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (2#usize, 1#i32), (17#usize, 1#i32), (18#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (1#usize, 1#i32), (13#usize, 1#i32), (15#usize, 1#i32), (16#usize,
      (-1)#i32)
      ],
    Array.make 4#usize [
      (0#usize, 1#i32), (14#usize, 1#i32), (10#usize, (-1)#i32), (18#usize,
      1#i32)
      ]
    ]

/-- [nunatak_cores::profile::FOUR]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile.FOUR : Array (Array (Std.Usize × Std.I32) 4#usize) 6#usize :=
  Array.make 6#usize [
    Array.make 4#usize [
      (1#usize, 1#i32), (2#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (4#usize, 1#i32), (5#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (7#usize, 1#i32), (8#usize, 1#i32), profile.NONE, profile.NONE
      ],
    Array.make 4#usize [
      (10#usize, 1#i32), (6#usize, 1#i32), (11#usize, 1#i32), profile.NONE
      ],
    Array.make 4#usize [
      (9#usize, 1#i32), (3#usize, 1#i32), (10#usize, (-1)#i32), profile.NONE
      ],
    Array.make 4#usize [
      (0#usize, 1#i32), (9#usize, (-1)#i32), (11#usize, 1#i32), profile.NONE
      ]
    ]

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::table]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.table
  (self : profile.Profile) :
  Result ((alloc.vec.Vec (Array (Std.Usize × Std.I32) 4#usize)) × Std.Usize ×
    Std.Usize)
  := do
  if self.slots <= 1#usize
  then
    match self.f.val with
    | 4 =>
      let s ← lift (Array.to_slice profile.FOUR)
      let v ←
        alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize (BuiltinClone
          (Std.Usize × Std.I32))) s
      ok (v, 3#usize, 9#usize)
    | 6 =>
      let s ← lift (Array.to_slice profile.SIX)
      let v ←
        alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize (BuiltinClone
          (Std.Usize × Std.I32))) s
      ok (v, 4#usize, 13#usize)
    | 8 =>
      let s ← lift (Array.to_slice profile.EIGHT)
      let v ←
        alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize (BuiltinClone
          (Std.Usize × Std.I32))) s
      ok (v, 4#usize, 17#usize)
    | _ =>
      ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize), 1#usize,
        0#usize)
  else
    if self.f = 8#usize
    then
      if self.nonce_digits = 0#usize
      then
        let s ← lift (Array.to_slice profile.WIDE_EIGHT)
        let v ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize (BuiltinClone
            (Std.Usize × Std.I32))) s
        ok (v, 5#usize, 20#usize)
      else
        let s ← lift (Array.to_slice profile.SPARE_EIGHT)
        let v ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize (BuiltinClone
            (Std.Usize × Std.I32))) s
        ok (v, 3#usize, 14#usize)
    else
      if self.f = 4#usize
      then
        if self.nonce_digits = 0#usize
        then
          let s ← lift (Array.to_slice profile.FOUR)
          let v ←
            alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
              (BuiltinClone (Std.Usize × Std.I32))) s
          ok (v, 3#usize, 9#usize)
        else
          if self.f = 2#usize
          then
            if self.approvers > 0#usize
            then
              ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
                1#usize, 0#usize)
            else
              match self.f.val with
              | 2 =>
                let s ← lift (Array.to_slice profile.SPARE_TWO)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 4#usize)
              | 3 =>
                let s ← lift (Array.to_slice profile.SPARE_THREE)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 6#usize)
              | 4 =>
                let s ← lift (Array.to_slice profile.SPARE_FOUR)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 7#usize)
              | _ =>
                ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
                  1#usize, 0#usize)
          else
            if self.approvers > 0#usize
            then
              ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
                1#usize, 0#usize)
            else
              match self.f.val with
              | 2 =>
                let s ← lift (Array.to_slice profile.SPARE_TWO)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 4#usize)
              | 3 =>
                let s ← lift (Array.to_slice profile.SPARE_THREE)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 6#usize)
              | 4 =>
                let s ← lift (Array.to_slice profile.SPARE_FOUR)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 7#usize)
              | _ =>
                ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
                  1#usize, 0#usize)
      else
        if self.f = 2#usize
        then
          if self.nonce_digits = 0#usize
          then
            ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
              1#usize, 0#usize)
          else
            if self.approvers > 0#usize
            then
              ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
                1#usize, 0#usize)
            else
              match self.f.val with
              | 2 =>
                let s ← lift (Array.to_slice profile.SPARE_TWO)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 4#usize)
              | 3 =>
                let s ← lift (Array.to_slice profile.SPARE_THREE)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 6#usize)
              | 4 =>
                let s ← lift (Array.to_slice profile.SPARE_FOUR)
                let v ←
                  alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                    (BuiltinClone (Std.Usize × Std.I32))) s
                ok (v, 2#usize, 7#usize)
              | _ =>
                ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
                  1#usize, 0#usize)
        else
          if self.approvers > 0#usize
          then
            ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
              1#usize, 0#usize)
          else
            match self.f.val with
            | 2 =>
              let s ← lift (Array.to_slice profile.SPARE_TWO)
              let v ←
                alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                  (BuiltinClone (Std.Usize × Std.I32))) s
              ok (v, 2#usize, 4#usize)
            | 3 =>
              let s ← lift (Array.to_slice profile.SPARE_THREE)
              let v ←
                alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                  (BuiltinClone (Std.Usize × Std.I32))) s
              ok (v, 2#usize, 6#usize)
            | 4 =>
              let s ← lift (Array.to_slice profile.SPARE_FOUR)
              let v ←
                alloc.slice.Slice.to_vec (core.clone.CloneArray 4#usize
                  (BuiltinClone (Std.Usize × Std.I32))) s
              ok (v, 2#usize, 7#usize)
            | _ =>
              ok (alloc.vec.Vec.new (Array (Std.Usize × Std.I32) 4#usize),
                1#usize, 0#usize)

/-- [nunatak_cores::profile::terms]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.terms_loop.body
  (row : Array (Std.Usize × Std.I32) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.I32))) (alloc.vec.Vec (Std.Usize × Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1) ← Array.index_usize row i
    if i1 != 0#i32
    then
      let p ← Array.index_usize row i
      let out1 ← alloc.vec.Vec.push out p
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_cores::profile::terms]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.terms_loop
  (iter : core.ops.range.Range Std.Usize)
  (row : Array (Std.Usize × Std.I32) 4#usize)
  (out : alloc.vec.Vec (Std.Usize × Std.I32)) :
  Result (alloc.vec.Vec (Std.Usize × Std.I32))
  := do
  loop
    (fun (iter1, out1) => profile.terms_loop.body row iter1 out1)
    (iter, out)

/-- [nunatak_cores::profile::terms]:
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.terms
  (row : Array (Std.Usize × Std.I32) 4#usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.I32))
  := do
  profile.terms_loop { start := 0#usize, «end» := 4#usize } row
    (alloc.vec.Vec.new (Std.Usize × Std.I32))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::chain]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.chain_loop0.body
  (all : alloc.vec.Vec (Array (Std.Usize × Std.I32) 4#usize))
  (lines : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × Std.I32))) × (alloc.vec.Vec (alloc.vec.Vec
    (Std.Usize × Std.I32)))) ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    Std.I32))) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let i1 ← i + lines
    let i2 := alloc.vec.Vec.len all
    if i1 < i2
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Std.Usize × Std.I32) 4#usize)) all i
      let v2 ← profile.terms a
      let v3 ← alloc.vec.Vec.push v v2
      ok (cont (iter1, v3, v1))
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Std.Usize × Std.I32) 4#usize)) all i
      let v2 ← profile.terms a
      let v3 ← alloc.vec.Vec.push v1 v2
      ok (cont (iter1, v, v3))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::chain]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.chain_loop0
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array (Std.Usize × Std.I32) 4#usize))
  (lines : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32))) ×
    (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32))))
  := do
  loop
    (fun (iter1, v2, v3) => profile.Profile.chain_loop0.body all lines iter1 v2
      v3)
    (iter, v, v1)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::chain]: loop body 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.chain_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (line : alloc.vec.Vec (Std.Usize × Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.I32))) (alloc.vec.Vec (Std.Usize × Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done line)
  | some i =>
    let line1 ← alloc.vec.Vec.push line (i, 1#i32)
    ok (cont (iter1, line1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::chain]: loop 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.chain_loop1
  (iter : core.ops.range.Range Std.Usize)
  (line : alloc.vec.Vec (Std.Usize × Std.I32)) :
  Result (alloc.vec.Vec (Std.Usize × Std.I32))
  := do
  loop
    (fun (iter1, line1) => profile.Profile.chain_loop1.body iter1 line1)
    (iter, line)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::chain]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.chain (self : profile.Profile) : Result profile.Chain := do
  let (all, lines, summands) ← profile.Profile.table self
  let i := alloc.vec.Vec.len all
  let (v, v1) ←
    profile.Profile.chain_loop0 { start := 0#usize, «end» := i } all lines
      (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × Std.I32)))
      (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × Std.I32)))
  if lines = 1#usize
  then
    let i1 ← self.f + 1#usize
    let line ←
      profile.Profile.chain_loop1 { start := 0#usize, «end» := i1 }
        (alloc.vec.Vec.new (Std.Usize × Std.I32))
    let i2 ← self.f + 1#usize
    let v2 ← alloc.vec.Vec.push v1 line
    ok { summands := i2, inner := v, lines := v2 }
  else ok { summands, inner := v, lines := v1 }

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::groups]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.groups
  (self : profile.Profile) (places : Std.Usize) : Result Std.Usize := do
  let c ← profile.Profile.chain self
  let i := alloc.vec.Vec.len c.lines
  core.num.Usize.div_ceil places i

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Chain.matrix_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.I32))) (alloc.vec.Vec (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i1 =>
    let row ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        row i1
    let row1 := index_mut_back 1#i32
    let rows1 ← alloc.vec.Vec.push rows row1
    ok (cont (iter1, rows1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Chain.matrix_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, rows1) => profile.Chain.matrix_loop0.body i iter1 rows1)
    (iter, rows)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop body 3:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Chain.matrix_loop1_loop0_loop0.body
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (word : Std.Usize)
  (factor : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some s =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I32)) rows word
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v s
    let i1 ← factor * i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        row s
    let i3 ← i2 + i1
    let row1 := index_mut_back i3
    ok (cont (iter1, row1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop 3:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Chain.matrix_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (row : alloc.vec.Vec Std.I32)
  (word : Std.Usize) (factor : Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, row1) => profile.Chain.matrix_loop1_loop0_loop0.body rows word
      factor iter1 row1)
    (iter, row)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop body 2:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Chain.matrix_loop1_loop0.body
  (i : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32))
  (zeros : alloc.vec.Vec Std.I64) (terms : alloc.vec.Vec (Std.Usize × Std.I32))
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.I32)
  (zero : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32) × Std.I64) ((alloc.vec.Vec Std.I32) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, zero))
  | some i1 =>
    let (word, factor) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.I32)) terms i1
    let row1 ←
      profile.Chain.matrix_loop1_loop0_loop0 { start := 0#usize, «end» := i }
        rows row word factor
    let i2 ← lift (IScalar.cast .I64 factor)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) zeros
        word
    let i4 ← i2 * i3
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdI32 factor 0#i32
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← i4 + i6
    let zero1 ← zero + i7
    ok (cont (iter1, row1, zero1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop 2:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Chain.matrix_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32))
  (zeros : alloc.vec.Vec Std.I64) (terms : alloc.vec.Vec (Std.Usize × Std.I32))
  (row : alloc.vec.Vec Std.I32) (zero : Std.I64) :
  Result ((alloc.vec.Vec Std.I32) × Std.I64)
  := do
  loop
    (fun (iter1, row1, zero1) => profile.Chain.matrix_loop1_loop0.body i rows
      zeros terms iter1 row1 zero1)
    (iter, row, zero)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop body 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Chain.matrix_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32))
  (zeros : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.I32)) × (alloc.vec.Vec Std.I64)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.I32)) × (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, zeros))
  | some a =>
    let i1 := alloc.vec.Vec.len v
    let terms ←
      if a < i1
      then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Std.Usize × Std.I32))) v a
      else
        do
        let i2 := alloc.vec.Vec.len v
        let i3 ← a - i2
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Std.Usize × Std.I32))) v1 i3
    let row ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i
    let i2 := alloc.vec.Vec.len terms
    let (row1, zero) ←
      profile.Chain.matrix_loop1_loop0 { start := 0#usize, «end» := i2 } i rows
        zeros terms row 0#i64
    let rows1 ← alloc.vec.Vec.push rows row1
    let zeros1 ← alloc.vec.Vec.push zeros zero
    ok (cont (iter1, rows1, zeros1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Chain.matrix_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.I32))
  (zeros : alloc.vec.Vec Std.I64) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.I32)) × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, rows1, zeros1) => profile.Chain.matrix_loop1.body i v v1 iter1
      rows1 zeros1)
    (iter, rows, zeros)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop body 4:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Chain.matrix_loop2.body
  (zeros : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (complements : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done complements)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) zeros
        r
    let i1 ← -. i
    let complements1 ← alloc.vec.Vec.push complements i1
    ok (cont (iter1, complements1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]: loop 4:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Chain.matrix_loop2
  (iter : core.ops.range.Range Std.Usize) (zeros : alloc.vec.Vec Std.I64)
  (complements : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, complements1) => profile.Chain.matrix_loop2.body zeros iter1
      complements1)
    (iter, complements)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Chain}::matrix]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Chain.matrix
  (self : profile.Chain) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.I32)) × (alloc.vec.Vec Std.I64))
  := do
  let zeros ← alloc.vec.from_elem core.clone.CloneI64 0#i64 self.summands
  let rows ←
    profile.Chain.matrix_loop0 { start := 0#usize, «end» := self.summands }
      self.summands (alloc.vec.Vec.new (alloc.vec.Vec Std.I32))
  let i := alloc.vec.Vec.len self.inner
  let i1 := alloc.vec.Vec.len self.lines
  let i2 ← i + i1
  let (rows1, zeros1) ←
    profile.Chain.matrix_loop1 { start := 0#usize, «end» := i2 } self.summands
      self.inner self.lines rows zeros
  let i3 := alloc.vec.Vec.len self.inner
  let «from» ← self.summands + i3
  let i4 := alloc.vec.Vec.len zeros1
  let complements ←
    profile.Chain.matrix_loop2 { start := «from», «end» := i4 } zeros1
      (alloc.vec.Vec.new Std.I64)
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (alloc.vec.Vec Std.I32)) rows1 { start := «from» }
  let v ←
    alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneI32)
      s
  ok (v, complements)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::t]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.t (self : profile.Profile) : Result Std.Usize := do
  self.f + 1#usize

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::mask_sums]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.mask_sums
  (self : profile.Profile) : Result (Std.I64 × Std.I64) := do
  let t ← profile.Profile.t self
  let w ← Array.index_usize self.masks 0#usize
  let i ← Array.index_usize self.masks 1#usize
  let w2 ← Array.index_usize self.masks 2#usize
  let i2 ← Array.index_usize self.masks 3#usize
  let i1 ← w - 1#usize
  let i3 ← t * i1
  let i4 ← i - 1#usize
  let i5 ← w * i4
  let i6 ← i3 + i5
  let i7 ← lift (UScalar.hcast .I64 i6)
  let i8 ← w2 - 1#usize
  let i9 ← t * i8
  let i10 ← i2 - 1#usize
  let i11 ← w2 * i10
  let i12 ← i9 + i11
  let i13 ← lift (UScalar.hcast .I64 i12)
  ok (i7, i13)

/-- [nunatak_cores::profile::ceiling]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.ceiling (a : Std.I64) (b : Std.I64) : Result Std.I64 := do
  let i ← -. a
  let i1 ← core.num.I64.div_euclid i b
  -. i1

/-- [nunatak_cores::profile::kappas]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.kappas
  (plus : Std.I64) (minus : Std.I64) (c : Std.I64) (b : Std.Usize) :
  Result (Std.I64 × Std.I64)
  := do
  let i ← 23#usize - b
  let i1 ← 1#u32 <<< i
  let cell ← lift (UScalar.hcast .I64 i1)
  let i2 ← 1#u32 <<< b
  let whole ← lift (UScalar.hcast .I64 i2)
  let q ← lift (UScalar.hcast .I64 mldsa.ring.Q)
  let i3 ← minus * cell
  let i4 ← plus + i3
  let i5 ← i4 * whole
  let i6 ← c * q
  let i7 ← i5 - i6
  let below ← profile.ceiling i7 whole
  let i8 ← plus * cell
  let i9 ← i8 + minus
  let i10 ← i9 * whole
  let i11 ← c - 1#i64
  let i12 ← i11 * q
  let i13 ← i10 + i12
  let i14 ← profile.ceiling i13 whole
  ok (below, i14)

/-- [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Form> for nunatak_cores::profile::Form}::eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Form.Insts.CoreCmpPartialEqForm.eq
  (self : profile.Form) (other : profile.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::ranges]: loop body 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.ranges_loop0_loop0.body
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (plus : Std.I64) (minus : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.I64)
    (Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plus, minus))
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I32)) matrix r
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v i
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdI32 i1 0#i32
    let i3 ← lift (IScalar.cast .I64 i2)
    let plus1 ← plus + i3
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I32)) matrix r
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v1 i
    let i5 ← -. i4
    let i6 ← core.cmp.Ord.max.trait_default core.cmp.OrdI32 i5 0#i32
    let i7 ← lift (IScalar.cast .I64 i6)
    let minus1 ← minus + i7
    ok (cont (iter1, plus1, minus1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::ranges]: loop 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.ranges_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (r : Std.Usize)
  (plus : Std.I64) (minus : Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, plus1, minus1) => profile.Profile.ranges_loop0_loop0.body
      matrix r iter1 plus1 minus1)
    (iter, plus, minus)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::ranges]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.ranges_loop0.body
  (self : profile.Profile) (chain : profile.Chain) (t : Std.I64)
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32))
  (complements : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec profile.Range) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    profile.Range)) (alloc.vec.Vec profile.Range))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        complements r
    let (plus, minus) ←
      profile.Profile.ranges_loop0_loop0
        { start := 0#usize, «end» := chain.summands } matrix r 0#i64 0#i64
    let nonce ← profile.kappas plus minus c self.nonce_digits
    let block ← profile.kappas plus minus c self.block_digits
    let b ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq self.form profile.Form.Coarse
    let (nonce1, i, i1, i2, i3) ←
      if b
      then
        do
        let (i4, i5) := block
        let i6 ← i4 + 16#i64
        ok (nonce, i6, i5, 0#i64, 0#i64)
      else
        do
        let (sum, sum2) ← profile.Profile.mask_sums self
        let i4 ← 8#i64 * sum
        let i5 ← 7#i64 * t
        let i6 ← i4 + i5
        let (i7, i8) := nonce
        let i9 ← i6 - i8
        let i10 ← i9 + i7
        let i11 ← core.num.I64.div_euclid i10 16#i64
        let i12 ← 16#i64 * sum2
        let i13 ← 15#i64 * t
        let i14 ← i12 + i13
        let (i15, i16) := block
        let i17 ← i14 - i16
        let i18 ← i17 + i15
        let i19 ← core.num.I64.div_euclid i18 32#i64
        ok (nonce, i15, i16, i11, i19)
    let out1 ←
      alloc.vec.Vec.push out
        ({ nonce := nonce1, block := (i, i1), centres := (i2, i3) } :
        profile.Range)
    ok (cont (iter1, out1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::ranges]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.ranges_loop0
  (iter : core.ops.range.Range Std.Usize) (self : profile.Profile)
  (chain : profile.Chain) (out : alloc.vec.Vec profile.Range) (t : Std.I64)
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32))
  (complements : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec profile.Range)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.ranges_loop0.body self chain t matrix
      complements iter1 out1)
    (iter, out)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::ranges]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.ranges
  (self : profile.Profile) : Result (alloc.vec.Vec profile.Range) := do
  let chain ← profile.Profile.chain self
  let i ← profile.Profile.t self
  let t ← lift (UScalar.hcast .I64 i)
  let (matrix, complements) ← profile.Chain.matrix chain
  let i1 := alloc.vec.Vec.len matrix
  profile.Profile.ranges_loop0 { start := 0#usize, «end» := i1 } self chain
    (alloc.vec.Vec.new profile.Range) t matrix complements

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::block]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.block (self : profile.Profile) : Result Std.Usize := do
  profile.CORE / self.stages

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::places]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.places_loop0.body
  (ranges : alloc.vec.Vec profile.Range) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (nonce : alloc.vec.Vec profile.Range)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    profile.Range)) (alloc.vec.Vec profile.Range))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonce)
  | some l =>
    let i ← l / first
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice profile.Range)
        ranges i
    let nonce1 ← alloc.vec.Vec.push nonce r
    ok (cont (iter1, nonce1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::places]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.places_loop0
  (iter : core.ops.range.Range Std.Usize)
  (ranges : alloc.vec.Vec profile.Range) (nonce : alloc.vec.Vec profile.Range)
  (first : Std.Usize) :
  Result (alloc.vec.Vec profile.Range)
  := do
  loop
    (fun (iter1, nonce1) => profile.Profile.places_loop0.body ranges first
      iter1 nonce1)
    (iter, nonce)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::places]: loop body 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.places_loop1.body
  (self : profile.Profile) (ranges : alloc.vec.Vec profile.Range)
  (second : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (core1 : alloc.vec.Vec profile.Range) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    profile.Range)) (alloc.vec.Vec profile.Range))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done core1)
  | some l =>
    let i ← profile.Profile.block self
    let i1 ← l % i
    let i2 ← i1 / second
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice profile.Range)
        ranges i2
    let core2 ← alloc.vec.Vec.push core1 r
    ok (cont (iter1, core2))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::places]: loop 1:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.places_loop1
  (iter : core.ops.range.Range Std.Usize) (self : profile.Profile)
  (ranges : alloc.vec.Vec profile.Range) (core1 : alloc.vec.Vec profile.Range)
  (second : Std.Usize) :
  Result (alloc.vec.Vec profile.Range)
  := do
  loop
    (fun (iter1, core2) => profile.Profile.places_loop1.body self ranges second
      iter1 core2)
    (iter, core1)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::places]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.places
  (self : profile.Profile) :
  Result ((alloc.vec.Vec profile.Range) × (alloc.vec.Vec profile.Range))
  := do
  let ranges ← profile.Profile.ranges self
  let first ← profile.Profile.groups self profile.NONCE
  let i ← profile.Profile.block self
  let second ← profile.Profile.groups self i
  let nonce ←
    profile.Profile.places_loop0 { start := 0#usize, «end» := profile.NONCE }
      ranges (alloc.vec.Vec.new profile.Range) first
  let core1 ←
    profile.Profile.places_loop1 { start := 0#usize, «end» := profile.CORE }
      self ranges (alloc.vec.Vec.new profile.Range) second
  ok (nonce, core1)

/-- [nunatak_cores::profile::G]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.profile.G : Std.I64 := 523776#i64

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::sized]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.sized
  (self : profile.Profile) (terms : seed_engine.keys.Terms) : Result Bool := do
  if terms.n = self.n
  then if terms.f = self.f
       then ok (terms.slots = self.slots)
       else ok false
  else ok false

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::fits]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.fits
  (self : profile.Profile) (terms : seed_engine.keys.Terms) : Result Bool := do
  let b ← profile.Profile.sized self terms
  if b
  then
    let b1 ←
      seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq terms.long
        seed_engine.keys.Long.Aes
    if b1
    then ok true
    else
      seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq terms.long
        seed_engine.keys.Long.Keccak
  else ok false

/-- [nunatak_cores::profile::cuts]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.cuts (stages : Std.Usize) : Result Bool := do
  if stages = 1#usize
  then ok true
  else if stages = 3#usize
       then ok true
       else ok (stages = 6#usize)

/-- [nunatak_cores::profile::plain]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.plain
  (form : profile.Form) (f : Std.Usize) :
  Result (Option ((Array Std.Usize 4#usize) × (Array Std.Usize 4#usize)))
  := do
  match form with
  | profile.Form.Exact =>
    match f.val with
    | 1 =>
      ok (some (Array.make 4#usize [ 18#usize, 15#usize, 14#usize, 0#usize ],
        Array.make 4#usize [ 288#usize, 1#usize, 18#usize, 1#usize ]))
    | 2 =>
      ok (some (Array.make 4#usize [ 19#usize, 15#usize, 14#usize, 0#usize ],
        Array.make 4#usize [ 288#usize, 1#usize, 18#usize, 1#usize ]))
    | 3 =>
      ok (some (Array.make 4#usize [ 19#usize, 14#usize, 14#usize, 0#usize ],
        Array.make 4#usize [ 180#usize, 1#usize, 27#usize, 1#usize ]))
    | 4 =>
      ok (some (Array.make 4#usize [ 20#usize, 15#usize, 13#usize, 0#usize ],
        Array.make 4#usize [ 180#usize, 1#usize, 27#usize, 1#usize ]))
    | 6 =>
      ok (some (Array.make 4#usize [ 20#usize, 15#usize, 13#usize, 0#usize ],
        Array.make 4#usize [ 126#usize, 1#usize, 18#usize, 2#usize ]))
    | 8 =>
      ok (some (Array.make 4#usize [ 20#usize, 16#usize, 14#usize, 0#usize ],
        Array.make 4#usize [ 72#usize, 4#usize, 9#usize, 2#usize ]))
    | _ => ok none
  | profile.Form.Coarse =>
    match f.val with
    | 1 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 18#usize, 16#usize, 5#usize, 10#usize ],
        a))
    | 2 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 18#usize, 16#usize, 5#usize, 10#usize ],
        a))
    | 3 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 19#usize, 17#usize, 5#usize, 10#usize ],
        a))
    | 4 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 19#usize, 17#usize, 5#usize, 10#usize ],
        a))
    | 6 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 20#usize, 18#usize, 6#usize, 10#usize ],
        a))
    | 8 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 20#usize, 18#usize, 5#usize, 11#usize ],
        a))
    | _ => ok none

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::row]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.row
  (form : profile.Form) (f : Std.Usize) (n : Std.Usize) (stages : Std.Usize) :
  Result (Option profile.Profile)
  := do
  let o ← profile.plain form f
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (digits, masks) := val
    let a := Array.repeat 64#usize 0#u8
    let b ←
      seed_engine.keys.Terms.valid
        {
          n,
          f,
          holders := a,
          long := seed_engine.keys.Long.Aes,
          slots := 1#usize
        }
    if b
    then
      let b1 ← profile.cuts stages
      if b1
      then
        let nonce_digits ← Array.index_usize digits 0#usize
        let block_digits ← Array.index_usize digits 1#usize
        let middle ← Array.index_usize digits 2#usize
        let cell_bits ← Array.index_usize digits 3#usize
        ok (some
          {
            form,
            n,
            f,
            stages,
            nonce_digits,
            block_digits,
            middle,
            cell_bits,
            masks,
            slots := 1#usize,
            approvers := 0#usize,
            sealed := false
          })
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      profile.Profile residual

/-- [nunatak_cores::profile::on_slots]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.on_slots
  (form : profile.Form) (f : Std.Usize) :
  Result (Option ((Array Std.Usize 4#usize) × (Array Std.Usize 4#usize)))
  := do
  match form with
  | profile.Form.Exact =>
    match f.val with
    | 2 =>
      ok (some (Array.make 4#usize [ 20#usize, 15#usize, 14#usize, 0#usize ],
        Array.make 4#usize [ 288#usize, 1#usize, 18#usize, 1#usize ]))
    | 3 =>
      ok (some (Array.make 4#usize [ 20#usize, 15#usize, 14#usize, 0#usize ],
        Array.make 4#usize [ 144#usize, 2#usize, 18#usize, 1#usize ]))
    | 4 =>
      ok (some (Array.make 4#usize [ 20#usize, 16#usize, 14#usize, 0#usize ],
        Array.make 4#usize [ 144#usize, 2#usize, 9#usize, 2#usize ]))
    | 8 =>
      ok (some (Array.make 4#usize [ 20#usize, 17#usize, 16#usize, 0#usize ],
        Array.make 4#usize [ 72#usize, 4#usize, 9#usize, 2#usize ]))
    | _ => ok none
  | profile.Form.Coarse =>
    match f.val with
    | 2 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 19#usize, 17#usize, 5#usize, 10#usize ],
        a))
    | 3 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 20#usize, 18#usize, 6#usize, 10#usize ],
        a))
    | 4 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 20#usize, 18#usize, 6#usize, 10#usize ],
        a))
    | 8 =>
      let a := Array.repeat 4#usize 0#usize
      ok (some (Array.make 4#usize [ 20#usize, 19#usize, 6#usize, 11#usize ],
        a))
    | _ => ok none

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::packed]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.packed
  (form : profile.Form) (f : Std.Usize) (stages : Std.Usize) :
  Result (Option profile.Profile)
  := do
  let o ← profile.on_slots form f
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (digits, masks) := val
    let nonce_digits ← Array.index_usize digits 0#usize
    let block_digits ← Array.index_usize digits 1#usize
    let middle ← Array.index_usize digits 2#usize
    let cell_bits ← Array.index_usize digits 3#usize
    let i ← 3#usize * f
    let i1 ← i + 1#usize
    let o1 ← profile.Profile.row form f i1 stages
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i2 ← f + 1#usize
      ok (some
        {
          val1
            with
            nonce_digits, block_digits, middle, cell_bits, masks, slots := i2
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        profile.Profile residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      profile.Profile residual

/-- [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Profile> for nunatak_cores::profile::Profile}::eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  (self : profile.Profile) (other : profile.Profile) : Result Bool := do
  if self.sealed = other.sealed
  then
    let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq self.form other.form
    if b
    then
      if self.n = other.n
      then
        if self.f = other.f
        then
          if self.stages = other.stages
          then
            if self.nonce_digits = other.nonce_digits
            then
              if self.block_digits = other.block_digits
              then
                if self.middle = other.middle
                then
                  if self.cell_bits = other.cell_bits
                  then
                    let b1 ←
                      core.array.equality.PartialEqArray.eq
                        core.cmp.PartialEqUsize self.masks other.masks
                    if b1
                    then
                      if self.slots = other.slots
                      then ok (self.approvers = other.approvers)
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

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Profile> for nunatak_cores::profile::Profile}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
impl_def profile.Profile.Insts.CoreCmpPartialEqProfile : core.cmp.PartialEq
  profile.Profile profile.Profile := {
  eq := profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Profile.Insts.CoreCmpPartialEqProfile
}

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::valid]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.valid (self : profile.Profile) : Result Bool := do
  if self.sealed
  then profile.Profile.valid { self with sealed := false }
  else
    let o ← profile.Profile.row self.form self.f self.n self.stages
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        profile.Profile.Insts.CoreCmpPartialEqProfile o (some
        { self with approvers := 0#usize })
    if b
    then let i ← self.n - self.f
         ok (self.approvers < i)
    else
      let o1 ← profile.Profile.packed self.form self.f self.stages
      let b1 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          profile.Profile.Insts.CoreCmpPartialEqProfile o1 (some
          { self with approvers := 0#usize })
      if b1
      then let i ← self.n - self.f
           ok (self.approvers < i)
      else ok false
partial_fixpoint

/-- [nunatak_cores::profile::{nunatak_cores::profile::Roles}::panel]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Roles.panel_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (t : Std.Usize)
  (helpers : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let k1 ←
      if k < helpers
      then ok k
      else do
           let i1 ← k - helpers
           let i2 ← i1 + i
           let i3 ← i2 % t
           helpers + i3
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        k1
    let i2 ← 1#u32 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Roles}::panel]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Roles.panel_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (t : Std.Usize) (out : Std.U32) (helpers : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => profile.Roles.panel_loop.body v i t helpers iter1
      out1)
    (iter, out)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Roles}::panel]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Roles.panel
  (self : profile.Roles) (size : Std.Usize) (i : Std.Usize) :
  Result Std.U32
  := do
  let i1 ← core.num.U32.count_ones self.signers
  let t ← lift (UScalar.cast .Usize i1)
  let i2 := alloc.vec.Vec.len self.order
  let helpers ← i2 - t
  profile.Roles.panel_loop { start := 0#usize, «end» := size } self.order i t
    0#u32 helpers

/-- [nunatak_cores::profile::{nunatak_cores::profile::Roles}::narrow]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Roles.narrow
  (self : profile.Roles) (i : Std.Usize) : Result Std.U32 := do
  let signers ← seed_engine.program.members self.signers
  let i1 ← lift (~~~ self.signers)
  let i2 ← lift (self.preparers &&& i1)
  let i3 := alloc.vec.Vec.len signers
  let i4 ← i % i3
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      signers i4
  let i6 ← 1#u32 <<< i5
  ok (i2 ||| i6)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::preparers]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.preparers (self : profile.Profile) : Result Std.Usize := do
  if self.slots = 1#usize
  then let i ← 2#usize * self.f
       i + 1#usize
  else ok self.n

/-- [nunatak_cores::profile::{nunatak_cores::profile::Roles}::new]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Roles.new
  (p : profile.Profile) (signers : Std.U32) (preparers : Std.U32) :
  Result (Option profile.Roles)
  := do
  let i ← core.num.U32.count_ones signers
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← p.f + 1#usize
  let sizes : Bool ←
    if i1 = i2
    then
      do
      let i3 ← core.num.U32.count_ones preparers
      let i4 ← lift (UScalar.cast .Usize i3)
      let i5 ← profile.Profile.preparers p
      ok (i4 = i5)
    else ok false
  if sizes
  then
    let i3 ← lift (~~~ preparers)
    let i4 ← lift (signers &&& i3)
    if i4 != 0#u32
    then ok none
    else
      let i5 ← preparers >>> p.n
      if i5 != 0#u32
      then ok none
      else
        let i6 ← lift (~~~ signers)
        let i7 ← lift (preparers &&& i6)
        let order ← seed_engine.program.members i7
        let v ← seed_engine.program.members signers
        let s := alloc.vec.Vec.deref v
        let order1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order s
        ok (some { signers, preparers, order := order1 })
  else ok none

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::joint_bits]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.joint_bits
  (self : profile.Profile) (nonces : Std.Usize) (cores : Std.Usize) :
  Result Std.Usize
  := do
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self.form profile.Form.Coarse
  if b
  then ok 0#usize
  else
    let i ← Array.index_usize self.masks 1#usize
    let i1 ← core.num.Usize.trailing_zeros i
    let first ← lift (UScalar.cast .Usize i1)
    let i2 ← Array.index_usize self.masks 3#usize
    let i3 ← core.num.Usize.trailing_zeros i2
    let second ← lift (UScalar.cast .Usize i3)
    let i4 ← first * nonces
    let i5 ← second * cores
    i4 + i5

/-- [nunatak_cores::values::count]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.count_loop.body
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let out1 ← out + i
    ok (cont (iter1, out1))

/-- [nunatak_cores::values::count]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.count_loop
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => values.count_loop.body runs iter1 out1)
    (iter, out)

/-- [nunatak_cores::values::count]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.count
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) : Result Std.Usize := do
  let i := alloc.vec.Vec.len runs
  values.count_loop { start := 0#usize, «end» := i } runs 0#usize

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::runs]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.runs_loop.body
  (places : Std.Usize) (s : Std.Usize) (groups : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← r * groups
    let i1 ← s * each
    let «from» ← i + i1
    let i2 ← r * groups
    let i3 ← s + 1#usize
    let i4 ← i3 * each
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i4 groups
    let «to» ← i2 + i5
    let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize «to» places
    let i7 ← i6 - «from»
    let out1 ← alloc.vec.Vec.push out («from», i7)
    ok (cont (iter1, out1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::runs]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.runs_loop
  (iter : core.ops.range.Range Std.Usize) (places : Std.Usize) (s : Std.Usize)
  (groups : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  (each : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => profile.Profile.runs_loop.body places s groups each
      iter1 out1)
    (iter, out)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::runs]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.runs
  (self : profile.Profile) (places : Std.Usize) (s : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let groups ← profile.Profile.groups self places
  let each ← core.num.Usize.div_ceil groups self.slots
  let c ← profile.Profile.chain self
  let i := alloc.vec.Vec.len c.lines
  profile.Profile.runs_loop { start := 0#usize, «end» := i } places s groups
    (alloc.vec.Vec.new (Std.Usize × Std.Usize)) each

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::first_dealer]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.first_dealer
  (self : profile.Profile) (s : Std.Usize) : Result Std.Usize := do
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self.form profile.Form.Coarse
  let (i, shared) ←
    if b
    then
      if self.approvers > 0#usize
      then
        if self.slots > 1#usize
        then
          match self.f.val with
          | 3 => ok (3#usize, true)
          | 4 => ok (4#usize, true)
          | _ => ok (self.f, false)
        else ok (self.f, false)
      else ok (self.f, false)
    else ok (self.f, false)
  if shared
  then if s = 0#usize
       then ok i
       else ok 0#usize
  else ok 0#usize

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::words]: loop body 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.profile.Profile.words_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i9 ←
      profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let v ←
      profile.Profile.runs
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } i9 s
    let i10 ← values.count v
    let places ← i2 * i10
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) out
        s
    let i12 ← 4#usize * places
    let i13 ← core.num.Usize.div_ceil i12 256#usize
    let i14 ← i11 + i13
    let out1 ← alloc.vec.Vec.push out i14
    ok (cont (iter1, out1))

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::words]: loop 0:
    Source: 'nunatak-cores/src/profile.rs' -/
@[rust_loop]
def _root_.nunatak_cores.profile.Profile.words_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (out : alloc.vec.Vec Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.words_loop.body f i i1 i2 i3 i4 i5 i6
      a i7 i8 b iter1 out1)
    (iter, out)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::words]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.words
  (self : profile.Profile) : Result (alloc.vec.Vec Std.Usize) := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  profile.Profile.words_loop { start := 0#usize, «end» := self.slots }
    self.form self.n self.f self.stages self.nonce_digits self.block_digits
    self.middle self.cell_bits self.masks self.slots self.approvers self.sealed
    ret

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::small]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.small
  (self : profile.Profile) : Result seed_engine.small.Small := do
  let i ← self.n + self.slots
  let i1 ← i - 1#usize
  seed_engine.small.Small.of i1

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::centre]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.centre (self : profile.Profile) : Result Std.U32 := do
  let i ← profile.Profile.t self
  let i1 ← i % 2#usize
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← self.middle + 4#usize
  let i4 ← lift (IScalar.cast_fromBool .I64 (i3 < self.cell_bits))
  let lean ← i2 - i4
  let i5 ← lift (UScalar.hcast .I64 mldsa.ring.Q)
  let i6 ← i5 - 1#i64
  let i7 ← self.cell_bits + 1#usize
  let i8 ← i6 >>> i7
  let i9 ← lean * i8
  mldsa.ring.reduce_signed i9

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::admits]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.admits
  (self : profile.Profile) (signers : Std.U32) (approvers : Std.U32) :
  Result Bool
  := do
  let i ← core.num.U32.count_ones approvers
  let i1 ← lift (UScalar.cast .Usize i)
  if i1 = self.approvers
  then
    let i2 ← lift (approvers &&& signers)
    if i2 = 0#u32
    then let i3 ← approvers >>> self.n
         ok (i3 = 0#u32)
    else ok false
  else ok false

/-- [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Profile}::clone]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.Insts.CoreCloneClone.clone
  (self : profile.Profile) : Result profile.Profile := do
  ok self

/-- [nunatak_cores::profile::MOST_ATTEMPTS]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.profile.MOST_ATTEMPTS : Std.Usize := 64#usize

/-- [nunatak_cores::profile::BOUND]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.profile.BOUND : Std.I64 := 524091#i64

/-- [nunatak_cores::profile::BETA]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.profile.BETA : Std.I64 := 196#i64

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::release_bits]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.release_bits
  (self : profile.Profile) : Result (Option Std.Usize) := do
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self.form profile.Form.Coarse
  let values1 ←
    if b
    then do
         let i ← profile.Profile.t self
         72#usize * i
    else
      do
      let i ← profile.Profile.t self
      let i1 ← 8#usize * i
      let i2 ← Array.index_usize self.masks 0#usize
      i1 * i2
  let i ← Array.index_usize self.masks 1#usize
  if i > 1#usize
  then ok none
  else
    let i1 ← core.num.Usize.next_power_of_two values1
    let i2 ← core.num.Usize.trailing_zeros i1
    let i3 ← lift (UScalar.cast .Usize i2)
    ok (some i3)

/-- [nunatak_cores::profile::VERSION]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.profile.VERSION : Std.U8 := 1#u8

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::encode]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.encode
  (self : profile.Profile) : Result (Array Std.U8 4#usize) := do
  if self.sealed
  then
    let a ← profile.Profile.encode { self with sealed := false }
    let first ← Array.index_usize a 0#usize
    let f ← Array.index_usize a 1#usize
    let n ← Array.index_usize a 2#usize
    let last ← Array.index_usize a 3#usize
    let i ← lift (first ||| 128#u8)
    ok (Array.make 4#usize [ i, f, n, last ])
  else
    let i ← lift (UScalar.cast .U8 self.stages)
    let i1 ← lift (UScalar.cast .U8 self.slots)
    let i2 ← i1 - 1#u8
    let i3 ← i2 <<< 3#i32
    let last ← lift (i ||| i3)
    let b ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq self.form profile.Form.Coarse
    let i4 ← lift (UScalar.cast_fromBool .U8 b)
    let i5 ← lift (UScalar.cast .U8 self.approvers)
    let i6 ← i5 <<< 1#i32
    let i7 ← lift (i4 ||| i6)
    let i8 ← lift (UScalar.cast .U8 self.f)
    let i9 ← profile.VERSION <<< 5#i32
    let i10 ← lift (i8 ||| i9)
    let i11 ← lift (UScalar.cast .U8 self.n)
    ok (Array.make 4#usize [ i7, i10, i11, last ])
partial_fixpoint

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::slot]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.slot
  (self : profile.Profile) (s : Std.Usize) : Result Std.U8 := do
  if s = 0#usize
  then ok 0#u8
  else let i ← self.n + s
       ok (UScalar.cast .U8 i)

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::with_seals]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.with_seals
  (self : profile.Profile) : Result profile.Profile := do
  ok { self with sealed := true }

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::approved_by]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.approved_by
  (self : profile.Profile) (approvers : Std.Usize) :
  Result (Option profile.Profile)
  := do
  let b ← profile.Profile.valid { self with approvers }
  if b
  then ok (some { self with approvers })
  else ok none

/-- [nunatak_cores::profile::_]
    Source: 'nunatak-cores/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.profile._ : Result Unit := massert (profile.MOST_ATTEMPTS <= 255#usize)

/-- [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Form}::clone]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Form.Insts.CoreCloneClone.clone
  (self : profile.Form) : Result profile.Form := do
  ok self

/-- Trait implementation: [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Form}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Form.Insts.CoreCloneClone : core.clone.Clone profile.Form := {
  clone := profile.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::Copy for nunatak_cores::profile::Form}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Form.Insts.CoreMarkerCopy : core.marker.Copy profile.Form := {
  cloneInst := profile.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::StructuralPartialEq for nunatak_cores::profile::Form}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Form := {
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Form> for nunatak_cores::profile::Form}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
impl_def profile.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq
  profile.Form profile.Form := {
  eq := profile.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Form.Insts.CoreCmpPartialEqForm
}

/-- [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Form}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Form}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Form.Insts.CoreCmpEq : core.cmp.Eq profile.Form := {
  partialEqInst := profile.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := profile.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Profile}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Profile.Insts.CoreCloneClone : core.clone.Clone profile.Profile
  := {
  clone := profile.Profile.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::Copy for nunatak_cores::profile::Profile}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Profile.Insts.CoreMarkerCopy : core.marker.Copy profile.Profile
  := {
  cloneInst := profile.Profile.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::StructuralPartialEq for nunatak_cores::profile::Profile}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Profile.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Profile := {
}

/-- [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Profile}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Profile) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Profile}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Profile.Insts.CoreCmpEq : core.cmp.Eq profile.Profile := {
  partialEqInst := profile.Profile.Insts.CoreCmpPartialEqProfile
  assert_fields_are_eq := profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Chain}::clone]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Chain.Insts.CoreCloneClone.clone
  (self : profile.Chain) : Result profile.Chain := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.summands)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec (BuiltinClone
      (Std.Usize × Std.I32))) self.inner
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec (BuiltinClone
      (Std.Usize × Std.I32))) self.lines
  ok { summands := i, inner := v, lines := v1 }

/-- Trait implementation: [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Chain}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Chain.Insts.CoreCloneClone : core.clone.Clone profile.Chain := {
  clone := profile.Chain.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::StructuralPartialEq for nunatak_cores::profile::Chain}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Chain.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Chain := {
}

/-- [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Chain> for nunatak_cores::profile::Chain}::eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Chain.Insts.CoreCmpPartialEqChain.eq
  (self : profile.Chain) (other : profile.Chain) : Result Bool := do
  if self.summands = other.summands
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq (core.cmp.PartialEqVec
        (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize
        core.cmp.PartialEqI32)) self.inner other.inner
    if b
    then
      alloc.vec.partial_eq.PartialEqVec.eq (core.cmp.PartialEqVec
        (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize
        core.cmp.PartialEqI32)) self.lines other.lines
    else ok false
  else ok false

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Chain> for nunatak_cores::profile::Chain}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
impl_def profile.Chain.Insts.CoreCmpPartialEqChain : core.cmp.PartialEq
  profile.Chain profile.Chain := {
  eq := profile.Chain.Insts.CoreCmpPartialEqChain.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Chain.Insts.CoreCmpPartialEqChain
}

/-- [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Chain}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Chain.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Chain) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Chain}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Chain.Insts.CoreCmpEq : core.cmp.Eq profile.Chain := {
  partialEqInst := profile.Chain.Insts.CoreCmpPartialEqChain
  assert_fields_are_eq := profile.Chain.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Range}::clone]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Range.Insts.CoreCloneClone.clone
  (self : profile.Range) : Result profile.Range := do
  ok self

/-- Trait implementation: [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Range}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Range.Insts.CoreCloneClone : core.clone.Clone profile.Range := {
  clone := profile.Range.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::Copy for nunatak_cores::profile::Range}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Range.Insts.CoreMarkerCopy : core.marker.Copy profile.Range := {
  cloneInst := profile.Range.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::StructuralPartialEq for nunatak_cores::profile::Range}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Range.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Range := {
}

/-- [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Range> for nunatak_cores::profile::Range}::eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Range.Insts.CoreCmpPartialEqRange.eq
  (self : profile.Range) (other : profile.Range) : Result Bool := do
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
      core.cmp.PartialEqI64 self.nonce other.nonce
  if b
  then
    let b1 ←
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
        core.cmp.PartialEqI64 self.block other.block
    if b1
    then
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
        core.cmp.PartialEqI64 self.centres other.centres
    else ok false
  else ok false

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Range> for nunatak_cores::profile::Range}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
impl_def profile.Range.Insts.CoreCmpPartialEqRange : core.cmp.PartialEq
  profile.Range profile.Range := {
  eq := profile.Range.Insts.CoreCmpPartialEqRange.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Range.Insts.CoreCmpPartialEqRange
}

/-- [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Range}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Range.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Range) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Range}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Range.Insts.CoreCmpEq : core.cmp.Eq profile.Range := {
  partialEqInst := profile.Range.Insts.CoreCmpPartialEqRange
  assert_fields_are_eq := profile.Range.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Roles}::clone]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Roles.Insts.CoreCloneClone.clone
  (self : profile.Roles) : Result profile.Roles := do
  let i ← lift (core.clone.impls.CloneU32.clone self.signers)
  let i1 ← lift (core.clone.impls.CloneU32.clone self.preparers)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.order
  ok { signers := i, preparers := i1, order := v }

/-- Trait implementation: [nunatak_cores::profile::{impl core::clone::Clone for nunatak_cores::profile::Roles}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Roles.Insts.CoreCloneClone : core.clone.Clone profile.Roles := {
  clone := profile.Roles.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::profile::{impl core::marker::StructuralPartialEq for nunatak_cores::profile::Roles}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Roles.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Roles := {
}

/-- [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Roles> for nunatak_cores::profile::Roles}::eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Roles.Insts.CoreCmpPartialEqRoles.eq
  (self : profile.Roles) (other : profile.Roles) : Result Bool := do
  if self.signers = other.signers
  then
    if self.preparers = other.preparers
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.order
        other.order
    else ok false
  else ok false

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::PartialEq<nunatak_cores::profile::Roles> for nunatak_cores::profile::Roles}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
impl_def profile.Roles.Insts.CoreCmpPartialEqRoles : core.cmp.PartialEq
  profile.Roles profile.Roles := {
  eq := profile.Roles.Insts.CoreCmpPartialEqRoles.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Roles.Insts.CoreCmpPartialEqRoles
}

/-- [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Roles}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Roles.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Roles) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::profile::{impl core::cmp::Eq for nunatak_cores::profile::Roles}]
    Source: 'nunatak-cores/src/profile.rs' -/
@[reducible]
def _root_.nunatak_cores.profile.Roles.Insts.CoreCmpEq : core.cmp.Eq profile.Roles := {
  partialEqInst := profile.Roles.Insts.CoreCmpPartialEqRoles
  assert_fields_are_eq := profile.Roles.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_cores::profile::{nunatak_cores::profile::Profile}::cores]:
    Source: 'nunatak-cores/src/profile.rs' -/
def _root_.nunatak_cores.profile.Profile.cores
  (n : Std.Usize) (f : Std.Usize) (stages : Std.Usize)
  (sizes : Array Std.Usize 4#usize) :
  Result profile.Profile
  := do
  let block_digits ← Array.index_usize sizes 0#usize
  let middle ← Array.index_usize sizes 1#usize
  let cell_bits ← Array.index_usize sizes 2#usize
  let slots ← Array.index_usize sizes 3#usize
  let masks := Array.repeat 4#usize 0#usize
  ok
    {
      form := profile.Form.Coarse,
      n,
      f,
      stages,
      nonce_digits := 0#usize,
      block_digits,
      middle,
      cell_bits,
      masks,
      slots,
      approvers := 0#usize,
      sealed := false
    }

end nunatak_cores
