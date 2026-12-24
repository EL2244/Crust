import Graupel.Adaptive.Whole.Proof.JoinRuns
import Graupel.Moves.Proof.NatCode
/-! # Across resharing: values of code with no draw, on fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (Plain hashV digestV streamsV steerV matricesV maskV forgesV run_hash run_digest run_streams run_steer run_matrices
  run_mask run_forges)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {Z : Type} {R : Z → Type} {E : Evaluator} {L : Line}

variable (t : (z : Top) → z.Ans engine) (c : (z : Place L) → z.Ans) (P : Setting E)
variable (v : RQ)
def At.nonceV (u : At E L) : Pair :=
  let x := Sums.nonceShare E P.T u.B.t.signers u.b u.a u.j v; let at' : Context := ⟨u.B.rid P, u.a, 0⟩
  (fun i => smudge E .wide q (x (i.castAdd _)) (c ⟨u.B.t.c, u.j, u.s, .wideNoise, at'⟩ i),
    fun i => smudge E .narrow q (x (i.natAdd _)) (c ⟨u.B.t.c, u.j, u.s, .narrowNoise, at'⟩ i))
def Live.valueV (y : Live E L) : ValueShare := smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare (Sums.holding P.T y.j v)
  y.B.t.signers (E.valueAt y.j P.T y.b y.a.position y.pick.2)) 0) (c ⟨y.B.t.c, y.j, y.s, .valueNoise, (y.onValue P).context P⟩ (0 : Fin 1))
def Live.lockV (y : Live E L) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : LockShare := fun π =>
  let S := y.B.t.signers; let x := (y.onLock P v' l').context P
  if π.val < lockPlaces #S then smudge E .lock (2 ^ 11) (lockValues (Sums.holding P.T y.j v) S
    (matricesV t (y.B.rid P, y.a) y.pick.1 l') (y.products P l') π) (c ⟨y.B.t.c, y.j, y.s, .lockNoise, x⟩ π) +
    encodeString S y.j (c ⟨y.B.t.c, y.j, y.s, .unlock, x⟩) π else 0
def Live.responseV (y : Live E L) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : ResponseShare :=
  raised (modq (y.toAt.nonceV c P v).1) + (fun i => (smudge E .flood (2 ^ 8 * q) (coefficients
    (phaseShare (Sums.holding P.T y.j v) y.B.t.signers (P.T.ctResponse y.pick.2)) (i.castLE (by decide)))
    (c ⟨y.B.t.c, y.j, y.s, .responseNoise, (y.onResponse P v').context P⟩ i) : ZMod _)) +
    maskV t (y.B.rid P, y.a) y.j (c ⟨y.B.t.c, y.j, y.s, .unlock, (y.onLock P v' l').context P⟩)
def Memory.worthV (m : Memory E L) (x : Input E L) (i : Party) : Pads := let y := m.live i x.batch x.attempt
  match x with
  | .w B a => (m.at' i B a).elim 0 fun u => (Common.image P.T.A (u.1.nonceV c P v), 0)
  | .value .. => y.elim 0 fun y => (0, y.valueV c P v, 0)
  | .lock _ _ v' a .. => y.elim 0 fun y => (0, 0, y.lockV t c P v v' ((v' a).getD 0), 0)
  | .response _ _ v' a _ => y.elim 0 fun y => (0, 0, 0, y.responseV t c P v v' ((v' a).getD 0))
variable {t c P v} {r : Runs R} {up : (z : Top) → Prog Z R (z.Ans engine)} (h : ∀ z, Plain z → r.run (up z) (t z))
variable {read : (z : Place L) → Prog Z R z.Ans} {i : Seat L}
  (h' : ∀ z : Place L, (z.c, z.j) = i → r.run (read z) (c z))
include h'
theorem run_nonce {u : At E L} (e : (u.B.t.c, u.j) = i) : r.run (u.nonce P read v) (u.nonceV c P v) := r.seq (h' _ e) (r.seq (h' _ e) (r.ret _))
theorem run_value {y : Live E L} (e : (y.B.t.c, y.j) = i) : r.run (y.value P read v) (y.valueV c P v) := r.map _ (h' _ e)
include h
theorem run_lock {y : Live E L} (e : (y.B.t.c, y.j) = i) (v' l') : r.run (y.lock P read up v v' l') (y.lockV t c P v v' l') :=
  r.seq (run_matrices h ..) (r.seq (h' _ e) (r.seq (h' _ e) (r.ret _)))
theorem run_response {y : Live E L} (e : (y.B.t.c, y.j) = i) (v' l') : r.run (y.response P read up v v' l') (y.responseV t c P v v' l') :=
  r.seq (run_nonce h' e) (r.seq (h' _ e) (r.seq (h' _ e) (r.seq (run_mask h ..) (r.ret _))))
theorem run_worth (m : Memory E L) (x : Input E L) (at' : ∀ u ∈ m.at' i.2 x.batch x.attempt, (u.1.B.t.c, u.1.j) = i)
    (live : ∀ y ∈ m.live i.2 x.batch x.attempt, (y.B.t.c, y.j) = i) : r.run (m.worth P read up v x i.2) (m.worthV t c P v x i.2) := by
  cases x <;> simp only [Memory.worth, Memory.worthV]
  · rename_i B a; cases e : m.at' i.2 B a; exacts [r.ret _, r.map _ (run_nonce h' (at' _ e))]
  all_goals
    generalize e : m.live i.2 _ _ = o
    cases o
    · exact r.ret _
  exacts [r.map _ (run_value h' (live _ e)), r.map _ (run_lock h h' (live _ e) ..), r.map _ (run_response h h' (live _ e) ..)]
end Graupel.Reshare.Moves.Wide
