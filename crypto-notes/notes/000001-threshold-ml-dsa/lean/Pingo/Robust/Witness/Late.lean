import Pingo.Robust.Proof.Attempts.Late
/-! # A run of the game with exponents drawn at the turn -/
noncomputable section
namespace Pingo.Robust.Witness
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
open Pingo.Robust.Proof
variable {T : Test} {a : Turn T} (P : Naming a) (μ : PMF (T.Member → ZMod 512)) {N : Test.Counts} (κ : T.Known) (k : Key)
/-- A move on the attempt 0. -/
def move (x : P.Move) : Prog P.Call P.Answer x.Reply := call (R := P.Answer) (.inr (0, x))
/-- Name, toss, ask for a steered opening, and turn twice. -/
def turning (A : P.Named) (e : T.Entries) (i : T.Member) (tw : T.Twist) (msg : Bytes) (shift : Pad 10) :
    Prog P.Call P.Answer (Option T.Toss × Option (Common.Vec 6 Fq) × Option (T.Member → ZMod 512) × Option (T.Member → ZMod 512)) := do
  move P (.name A)
  let ω ← move P (.other (.inl (.toss e)))
  let w ← move P (.other (.inl (.last i tw msg shift)))
  let t ← move P .turn
  let t' ← move P .turn
  pure (ω, w, t, t')
/-- Witness: after the toss a steered opening is refused, the turn draws the exponents and sets the team, and a second turn is refused. -/
theorem turn_answered (h : 0 < N.a) (A : P.Named) (e i tw msg shift) :
    (fun r => (r.1, (r.2.1.1 0).map (·.1.team))) <$> Prog.serve (P.step μ N κ k) (turning P A e i tw msg shift) ((fun _ => none, 0), fun _ => none) =
      sample (T.toss (P.team A 0)) >>= fun ω => sample μ >>= fun x => pure ((some ω, none, some x, none), some (P.team A x)) := by
  simp only [turning, move, Common.serve_seq, Common.serve_call, Naming.step, h, and_self, if_true, pure_bind, Starts, Waits, false_and, or_self, if_false]
  rw [Robust.Proof.route_some (F := id) (z := ({ team := P.team A 0 }, ∅)) (by simp), if_pos ⟨⟨rfl, rfl⟩, nofun⟩]
  simp [act, Test.act, refuse, Act.refuse]
  rfl
/-- The order of proofs/pingo-robust.md: name, toss, turn, steered opening. -/
def inOrder (A : P.Named) (e : T.Entries) (i : T.Member) (tw : T.Twist) (msg : Bytes) (shift : Pad 10) :
    Prog P.Call P.Answer (Option T.Toss × Option (T.Member → ZMod 512) × Option (Common.Vec 6 Fq)) := do
  move P (.name A)
  let ω ← move P (.other (.inl (.toss e)))
  let t ← move P .turn
  let w ← move P (.other (.inl (.last i tw msg shift)))
  pure (ω, t, w)
/-- Witness: after the turn the steered opening runs, on the team with the drawn exponents. -/
theorem last_after_turn (h : 0 < N.a) (A : P.Named) (e i tw msg shift) (hi : i ∈ T.crew (P.team A 0)) :
    Prod.fst <$> Prog.serve (P.step μ N κ k) (inOrder P A e i tw msg shift) ((fun _ => none, 0), fun _ => none) =
      sample (T.toss (P.team A 0)) >>= fun ω => sample μ >>= fun x =>
        (fun r => (some ω, some x, r.1)) <$> act a κ k (.inl (.last i tw msg shift)) { team := P.team A x, tossed := some (e, ω) } := by
  simp only [inOrder, move, Common.serve_seq, Common.serve_call, Naming.step, h, and_self, if_true, pure_bind, Starts, Waits, false_and, or_self, if_false]
  rw [Robust.Proof.route_some (F := id) (z := ({ team := P.team A 0 }, ∅)) (by simp), if_pos ⟨⟨rfl, rfl⟩, nofun⟩]
  simp only [act, Test.act, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure, update_self, Option.elim, ne_eq, not_true_eq_false,
    and_false, or_self, if_false, Common.serve_pure]
  refine congrArg _ (funext fun ω => congrArg _ (funext fun x => ?_))
  rw [Robust.Proof.route_some (F := id) (z := ({ team := P.team A x, tossed := some (e, ω) }, ∅)) (by simp [mark]),
    if_pos ⟨⟨⟨(P.blind A x 0).1 ▸ hi, rfl, by simp, rfl⟩, id⟩, nofun⟩]
  simp [act]
  rfl
/-- Control: under 256 each turned cell differs from that under 0, so the input of steering reads the exponent. That `Late` fails without the wait is not shown. -/
theorem steering_reads (x : Pad 10) (i) : turnCells 256 x i ≠ turnCells 0 x i := by
  have s (g : ZMod 512) (h : g.val % 256 = 0) : Negacyclic.shiftE g 6 i = i := by
    rw [Negacyclic.shiftE_apply, show (⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256) = 0 from Fin.ext h, sub_zero, Negacyclic.pair_div_mod]
  have odd : ∀ y : ZMod (2 ^ 10), 1023 - y ≠ y := by decide +kernel
  rw [turnCells_apply, turnCells_apply, s _ rfl, s _ rfl, if_pos (by simp [Negacyclic.flip, show ZMod.val (256 : ZMod 512) = 256 from rfl]), if_neg (by simp [Negacyclic.flip])]
  exact odd _
/-- In each state in which an audited signer has shown no image, a call for its image, its last image, its score or a second audit is refused. -/
theorem audited_stays {z : T.Seen} {out : Set T.Member} {i} (h : i ∈ out) (w : z.images i = none) (tw msg shift c) :
    ¬ Allows a z out (.inl (.draw i tw)) ∧ ¬ Allows a z out (.inl (.last i tw msg shift)) ∧ ¬ Allows a z out (.inl (.score i c)) ∧
      ¬ Allows a z out (.inr (i, tw)) := ⟨fun x => x.2 h, fun x => x.2 h, fun x => x.1 w, fun x => x.2.2 h⟩

end Pingo.Robust.Witness
