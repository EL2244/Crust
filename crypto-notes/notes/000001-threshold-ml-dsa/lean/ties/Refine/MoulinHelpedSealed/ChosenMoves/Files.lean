import Refine.MoulinHelpedSealed.ChosenMoves.Statement
/-! # The sealed game on the code with key generation and resharing: each start on a key file reads the sharing and the request

The caller of `ChosenMoves/Statement` gives the share of the batch and forms the request, so the bounds do not read the code's own tests of both. This claim does, for the three calls of a party, in four
rounds and in six, and for the role in six. It says that a call on a share or a request that does not fit, or in the other role, refuses if it returns, up to the chance on bytes in `OneSharing`. It does not say that a call returns (`ChosenMoves/Served` does), it does not read the tests of pair keys, index and wholeness, and no witness passes a call in six rounds. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables)
variable {G : Setup}

/-- The share x has the public key and the vector t of the batch b, and the name and the hash of the committee of the share on which b started, and y is the request for this kind on b and the key file of x. -/
def Suited (X : Tables) (b : moulin_helped.deposit.Ready) (share x : committee.Share) (y old : Slice U8) (kind : Fin 256) : Prop := letI := X.ext
  x.public.key.bytes = b.batch.key.bytes ∧ x.public.key.t.val = b.batch.key.t.val ∧ x.public.name = share.public.name ∧ x.public.committee.hash = share.public.committee.hash ∧
  ∃ numbers report m, key_file.report x.public old = .ok report ∧ key_file.message report.deref = .ok m ∧ bytes y.val = fileRequest b numbers (bytes m.val) kind
/-- The call returns, and does not refuse with the batch left as it is. -/
def Handles {σ : Type} (b : moulin_helped.deposit.Ready) (r : Result (core.result.Result σ Abort × moulin_helped.deposit.Ready)) : Prop :=
  ∃ z, r = .ok z ∧ z ≠ (.Err .Task, b)
/-- Some machine holds a ready batch on which a call for a key file acts on a share or a request that does not fit, or, while the batch lives, in the other role. -/
def Misfiled (X : Tables) (w : World X.K G) : Prop := letI := X.ext; ∃ i p s share b phases, ∃ (x : committee.Share) (y old : Slice U8),
  (w.bench i).procs p = some (.using s (some share)) ∧ s.stands = .ready b phases ∧ y.val.length < 2 ^ 60 ∧
  (Handles b (moulin_helped.deposit.Ready.sign_own_file b y x old) ∧ ¬ Suited X b share x y old 1 ∨
    (Handles b (moulin_helped.long_file.Ready.sign_own_file_long b y x old) ∨ Handles b (moulin_helped.long_file.Ready.help_own_file_long b y x old)) ∧
      ¬ Suited X b share x y old 2 ∨
    b.dropped = false ∧ Handles b ((if i ∈ s.t.signers then moulin_helped.long_file.Ready.help_own_file_long else moulin_helped.long_file.Ready.sign_own_file_long) b y x old))
/-- At all tables, spare tables, seeds, hedges and spare keys, an attacker reaches such a world with at most the chance on bytes that an honest machine makes one ciphertext to an honest party with two secrets or reads two values under one name. -/
def OneSharing : Prop := ∀ (G : Setup) (α : Type) (X : Tables) e e' (seed hedge : Party G → Dig) (spare : Party G × Party G → Dig) (A : Adversary G α),
  Suits G X.K → let pk := RealKem.publicKeys X.K seed
  let state (i : Party G) : (onBytes X.K G).State := ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seed i, pk := pk }), [], [])
  (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).toOuterMeasure {r | Misfiled X r.2} ≤
    (fixed (spared X e e') (((lift X.K G α).run A (([], ()), fun i => if i ∈ G.corrupt then some (state i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, state, pk⟩)).toOuterMeasure
      {r | RealKem.Twice X.K (wire X.K G) (asRead r.2) ∨ Split r.2}
end Refine.MoulinHelpedSealed.ChosenMoves
