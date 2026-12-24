import Sylvanite.Proof.Impl.BridgeOps
import Sylvanite.Spec.Ind.Bridge
import Sylvanite.Proof.Impl.Tokens.EngineRel
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Proof.Impl.BridgeSystem
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Machine
/-! Blind with a generator that holds one string. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Bridge
open Final hiding Bytes
open Impl Impl.Bridge Tok Tok.Engine Impl.Tok Impl.Tok.Engine
variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {coins : Usize}

theorem draw_len {m : Usize} {x : V} (h : x ∈ (draw m).support) : x.length = m.val := by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have : (List.ofFn y).length ≤ Usize.max := by simp; scalar_tac
  simp only [toVec, dif_pos this]; simp

theorem with_none {kk xs t} (ec : I.blind_coins kk = .ok coins) :
    sylvanite_core.scheme.blind_with I once kk xs t none = .ok (.Err .Rng, none) := by
  rw [(fresh I once).blind, ec, bind_ok]; exact bind_ok ..

theorem with_some {kk xs t w} {cs : V} (ec : I.blind_coins kk = .ok coins) (l : cs.length = coins.val)
    (ew : I.blind kk xs t cs.deref = .ok w) :
    sylvanite_core.scheme.blind_with I once kk xs t (some cs) = .ok (w, none) := by
  have : once.draw (some cs) coins = .ok (some cs, none) := by simp [once, l]
  rw [(fresh I once).blind, ec, bind_ok, drawn, this, bind_ok]
  simp only [ew, bind_ok]

end Sylvanite.Ind.Bridge
