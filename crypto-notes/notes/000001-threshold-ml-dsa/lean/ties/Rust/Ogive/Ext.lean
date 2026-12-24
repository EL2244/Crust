-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

/-- The calls that leave the translated code. -/
class Ext where
  [toAllLive : all_live.Ext]
  [toNunatak : nunatak.Ext]
  [toRime : rime.Ext]
  /-- ogive::frame::{ogive::frame::Framed}::new -/
  frame_Framed_new : Slice Std.U8 → Slice Std.U8 → Result frame.Framed
  /-- ogive::frame::{ogive::frame::Framed}::open -/
  frame_Framed_open : frame.Framed → Result mldsa.keccak.Stream
  /-- ogive::frame::{ogive::frame::Framed}::part -/
  frame_Framed_part : frame.Framed → Slice Std.U8 → Result frame.Framed

attribute [instance_reducible, instance] Ext.toAllLive Ext.toNunatak Ext.toRime

variable [X : Ext]

def _root_.ogive.frame.Framed.new := @X.frame_Framed_new

def _root_.ogive.frame.Framed.open := @X.frame_Framed_open

def _root_.ogive.frame.Framed.part := @X.frame_Framed_part

end ogive
