import Gyre.Async.Witness.Control.BaseStage

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def s3 : Sd := sign false none

def onFive : List (St → List Ac) :=
  decides s3 (.msg 1) (fun _ => .msg s3 1 5) [6, 7, 8] ++ [fun _ => [ar 6 (.showPts s3 (.w 0))]]

def unapprovedB (τ : St) : Bool :=
  (usedAll τ).any (fun u => decide (u.1 = s3 ∧ u.2.1.needs = some .msg)) && allB τ fun y => match y with
    | .ok (.msg k _) => decide (s3.key ≠ some k)
    | _ => true

theorem not_echoedFirst (σ τ : St) (h1 : NoMsg σ) (h : unapprovedB τ = true) (hI : Idle σ.procs.length τ) :
    ¬ one3.EchoedFirst (graft σ τ) := fun hE => by
  rw [unapprovedB, Bool.and_eq_true] at h
  obtain ⟨u, hu, e⟩ := List.any_eq_true.1 h.1
  obtain ⟨e1, e2⟩ := of_decide_eq_true e
  obtain ⟨-, m, -, js, -, hl, hjs⟩ := hE _ _ _ _ (had_graft_right hI (had_of_usedAll hu)) e2
  rw [e1] at hl hjs
  have h2 : s3.t - s3.f = 2 := by decide +kernel
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := js) (by omega)
  obtain ⟨-, x, hx, -, -, key, hk, hok⟩ := hjs j hj
  rcases had_graft ⟨x, hx, hok⟩ with k | k
  · exact h1 _ _ k
  · exact of_decide_eq_true (allB_sound h.2 k) hk

theorem unapproved_keygen : keygenRun (Faults.only .echoUnapproved) = true := by decide +kernel

theorem unapproved_reshare : reshareRun (Faults.only .echoUnapproved) false = true := by decide +kernel

theorem unapproved_sign : signRun (Faults.only .echoUnapproved) false none [] onFive unapprovedB = true := by
  decide +kernel

theorem echoedFirst_needs_approval : one3.Fails (Faults.only .echoUnapproved) one3.EchoedFirst :=
  fails_of_sign unapproved_keygen unapproved_reshare unapproved_sign not_echoedFirst

theorem anyKey_keygen : keygenRun (Faults.only .echoAnyKey) = true := by decide +kernel

theorem anyKey_reshare : reshareRun (Faults.only .echoAnyKey) false = true := by decide +kernel

theorem anyKey_sign : signRun (Faults.only .echoAnyKey) false none []
    ([fun _ => [6, 7, 8].map fun a => .approve a (.msg ((keyOf false).1 + 1, (keyOf false).2) 5)] ++ onFive)
    unapprovedB = true := by
  decide +kernel

theorem echoedFirst_needs_key : one3.Fails (Faults.only .echoAnyKey) one3.EchoedFirst :=
  fails_of_sign anyKey_keygen anyKey_reshare anyKey_sign not_echoedFirst

end ControlBase

end Gyre.Async
