import FaestRefine.Proof.SignDefs
/-! The Spec's signer, run with SHAKE128. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem gives_grind (ch2 a mu left ctr) : Gives (E.C.grind ch2 a left ctr) (search E (lastHash E ch2 a mu .V3) left ctr) := by
  induction left generalizing ctr with
  | zero => exact .pure _
  | succ n ih =>
    refine (gives_hash E _ _ rfl).bind ?_
    rw [search]; unfold lastHash lastInput; split
    exacts [.pure _, ih _]
theorem gives_grind' (ch2 a mu left ctr) :
    Gives (E.C.grind' ch2 a mu left ctr) (search E (lastHash E ch2 a mu .Prime) left ctr) := by
  induction left generalizing ctr with
  | zero => exact .pure _
  | succ n ih =>
    refine (gives_hash E _ _ rfl).bind ?_
    rw [search]; unfold lastHash lastInput; split
    exacts [.pure _, ih _]

/-- The two hashes of each gate. -/
def pairs (iv : BitVec 128) (pre : Pre E.C) : List (BitVec 10 × BitVec 10) := (E.C.labels pre.Y).zipIdx.map fun le =>
  (xof .H5 (E.C.h5Input iv le.2 le.1) 10, xof .H5 (E.C.h5Input iv le.2 (le.1 ^^^ pre.u.setWidth 128)) 10)
theorem pairs_fst (iv pre) : (pairs E iv pre).map (·.1) = pads E iv pre := by simp [pairs, pads, gateHashes]
theorem pairs_snd (iv pre) : (pairs E iv pre).map (·.2) = otherPads E iv pre := by
  simp [pairs, otherPads, gateHashes, List.zipIdx_map]
theorem gives_gates (iv) (pre : Pre E.C) :
    Gives (Prog.mapList (fun (le : E.C.Key × Nat) => (E.C.h5 iv le.2 le.1).bind fun h0 =>
      (E.C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)).bind fun h1 => .pure (h0, h1)) (E.C.labels pre.Y).zipIdx) (pairs E iv pre) := by
  refine gives_mapList (fun _ => ?_) _
  exact (gives_hash E _ _ rfl).bind ((gives_hash E _ _ rfl).bind (.pure _))

theorem gives_hashComs (coms) : Gives (E.C.hashComs coms) (hashComs E coms) :=
  (gives_mapList (fun _ => gives_hash E _ _ rfl) _).bind (gives_hash E _ _ rfl)

theorem gives_preSign (k pk r ivpre) : Gives (E.C.preSign k pk r ivpre) (presig E k pk (labelFor E pk 0 .Prime) r ivpre) := by
  refine (gives_hash E _ _ rfl).bind ((gives_hash E _ _ rfl).bind ((gives_uhash E _).bind ((gives_hashComs E _).bind ?_)))
  refine (gives_gates E _ _).bind ?_
  simp only [pairs_fst, pairs_snd]
  exact (gives_hash E _ _ rfl).bind ((gives_hash E _ _ rfl).bind (.pure _))

theorem gives_finish (k pk r ivpre mu) :
    Gives ((E.C.preSign k pk r ivpre).bind (E.C.finish · mu)) (signedWith E k pk mu .Prime r ivpre) :=
  (gives_preSign E ..).bind ((gives_grind' E ..).bind (.pure _))

theorem gives_signer (h : E.skWithX = false) (k pk msg rho v) : Gives (signer E.C v k pk msg rho) (signed E k pk msg rho v) := by
  have e (mu) : E.C.zH3 pk.x k mu rho = toBits k ++ toBits mu ++ toBits rho := by simp [zH3, skPrefix, h]
  cases v
  · refine (gives_hash E _ _ rfl).bind ((gives_hash E _ _ rfl).bind ?_)
    rw [e]
    refine (gives_hash E _ _ rfl).bind ((gives_uhash E _).bind ((gives_hashComs E _).bind ((gives_gates E _ _).bind ?_)))
    simp only [pairs_fst, pairs_snd]
    refine (gives_hash E _ _ rfl).bind ((gives_hash E _ _ rfl).bind
      ((gives_grind E _ _ (xof .H20 (E.C.z0 pk msg) (2 * 128)) _ _).bind ?_))
    unfold signed signedWith coins labelFor assemble unmask presig leavesOf preOf leavesOf
    dsimp only
    generalize search .. = found
    obtain _ | ⟨ch3, ctr⟩ := found
    · exact .pure _
    refine congrArg (fun c => Prog.pure (some (Signature.mk _ _ _ _ _ c _ _ _ _))) (congrArg _ (funext fun i => ?_))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (E.C.leaves ..)[i.val]? with
    | none => rfl
    | some l => simp only [Option.map, Option.getD, List.getElem?_map]; cases l[(_ : Nat)]? <;> rfl
  · refine (gives_hash E _ _ rfl).bind ?_
    unfold signed
    generalize xof .H20 _ _ = μ
    refine (gives_hash E _ _ rfl).bind ((gives_hash E _ _ rfl).bind ?_)
    rw [e]
    have := gives_finish E k pk (coins E k μ rho .Prime).1 (coins E k μ rho .Prime).2 μ
    unfold coins at this ⊢
    dsimp only at this ⊢
    exact this

end FaestRefine
