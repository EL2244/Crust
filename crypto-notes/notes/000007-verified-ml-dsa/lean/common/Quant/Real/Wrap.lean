import Quant.Real.Near
/-! Wrappers around algorithms with real amplitudes, as in Quant/Model. -/
namespace Skel.QL.RP
open Skel Skel.Q
variable {X Y : Type} {R : Reg X Y} {Q A Q' A' α β τ : Type}

def bind : RP R Q A α → (α → RP R Q A β) → RP R Q A β
  | ret x, f => f x
  | ask q k, f => ask q fun a => (k a).bind f
  | coin d k, f => coin d fun b => (k b).bind f
  | meas I k, f => meas I fun o => (k o).bind f
  | qry ov k, f => qry ov (k.bind f)
def map (f : α → β) (T : RP R Q A α) : RP R Q A β := T.bind fun x => ret (f x)
def ofProg : Prog Q A α → RP R Q A α
  | .ret x => ret x
  | .ask q k => ask q fun a => ofProg (k a)
  | .coin d k => coin d fun b => ofProg (k b)
def via (impl : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Y) : RP R Q A α → τ → RP R Q' A' (α × τ)
  | ret x, t => ret (x, t)
  | ask q k, t => (ofProg (impl t q)).bind fun r => via impl ov (k r.1) r.2
  | coin d k, t => coin d fun b => via impl ov (k b) t
  | meas I k, t => meas I fun o => via impl ov (k o) t
  | qry u k, t => qry (u ++ ov t) (via impl ov k t)
end Skel.QL.RP
