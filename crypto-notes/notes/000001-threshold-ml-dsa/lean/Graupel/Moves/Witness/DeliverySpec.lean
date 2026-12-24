import Graupel.Moves.Witness.Spec
/-! # Graupel under adaptive corruption across resharing: the last committee signs

After a row of moves with falls, an honest coordinator runs members of the last committee through all steps of signing. The
first claim says that it gets a signature which the verifier of ML-DSA-65 accepts under the dealt key, with at least the chance
that the keys pass the test on errors and some attempt is lucky, less ε + 2 ^ (-193). It holds after an altered dealer and
after the ideal key generation. Luck is that of Statement/Liveness, on the changed keys, with the signers' noise read from
the random oracle that stands for the PRF.

The claims give no rate of signing. The first has content only if luck exceeds ε + 2 ^ (-193), and it asks that all builds form
the same ciphertexts. The example is the degenerate one of Statement/Liveness, whose blocks pass only if the seed of A is 0,
so the first claim promises nothing for it. No example is given after the ideal key generation. All signers are machines that never fall, and fallen machines follow the honest
code in the moves. -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Live (Record firstRounds lastRound lucky)
open Graupel.Reshare.AfterKeygen.Control (offsets)
open Graupel.Reshare.Control (Opened carried lowered)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (S : Source) {α : Type}

/-- Calls of the oracles of signing. -/
def hashes (p : Prog Oracle Oracle.Ans α) : Prog (Query kem.CT) Query.Ans α := p.via fun z => call (R := Query.Ans) (.inl (.inl z))
/-- The machines of committee r, as parties of the signing game. -/
def signers (G : Primitives E) (r : L.Place) (w : Config (scheme F)) : Config (Graupel.scheme G (L.t r) (L.n r)) :=
  ⟨⟨w.log.pub.1, []⟩, fun j => (w.state (r, j)).1.1.held.elim ⟨⟨j, 0, 0, w.log.pub.1, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩
    (lowered (w.state (r, j)).1.2.held), ()⟩
section
variable (κ : Keys) (x : Record) (a : Attempt)
/-- Where a signer reads its noise for each use, for the view of W2, the block b, the challenge c and the value v'. -/
def place (view : Digest) (b : E.Block) (c : Challenge) (v' : Fin P4) : Use → Context :=
  let H := F.base.hash; let view' := H (.values view x.values); let ctv := E.ctValue κ.table b a.position c
  let ct (j : Fin 5) := κ.table.timesLockSecret j <| if j = 4 then E.ctReject κ.table b a.position (rangeOf v') else minusValue ctv v'
  fun | .valueNoise => ⟨view, a, H (.ciphertext ctv)⟩
      | .lockNoise => ⟨view', a, H (.lock (H (.ciphertext ctv)) fun j => H (.half (ct j).2))⟩
      | .responseNoise => ⟨view', a, H (.ciphertext (κ.table.ctResponse c))⟩
      | _ => ⟨x.rid, a, 0⟩
/-- The noise of signer j for the use u, read from the PRF under its own key if the attempt is live in its state s. -/
def noise (s : State E) (j : Party) (u : Use) : Prog (Query kem.CT) Query.Ans u.Coins :=
  let none := pure (F.base.prf 0 (.coins j 0 u ⟨0, a, 0⟩))
  match s.run 1, x.values a with
  | .told _ _ view live, some v' => (live a).elim none fun k =>
      call (R := Query.Ans) (.inr (s.secrets.keys j, .base (.coins j k.1.string u (place F κ x a view k.1.block k.2.2 v' u))))
  | _, _ => none
/-- Attempt a is lucky at committee r, with this noise. -/
def luckyAt (t : Task) (r : L.Place) (w : Config (scheme F)) : Prog (Query kem.CT) Query.Ans Prop := do
  let read (u : Use) := each 128 fun j => noise F κ x a ((signers F F.base r w).state j) j u
  let n ← read .narrowNoise; let v ← read .valueNoise; let k ← read .lockNoise; let z ← read .responseNoise
  let G : Primitives E := ⟨F.base.hash, fun key => fun
    | .coins j _ .narrowNoise _ => n j | .coins j _ .valueNoise _ => v j | .coins j _ .lockNoise _ => k j
    | .coins j _ .responseNoise _ => z j | y => F.base.prf key y⟩
  hashes (lucky G _ _ κ t x (signers F G r w) a)
end
variable (C : Finset (Seat L)) (c : S.Choice) (d : Change) (l : List (Leg L)) (t : Task) (I : Finset Attempt) (msg : Bytes)
/-- The moves, and the first rounds of signing at the last committee. -/
def movedFirst (y : Given L kem) : Player F Record := do
  let _ ← toured F d l y; lifted F (carried F (stop l) (firstRounds F.base _ _ y.1.pk t I msg))
/-- The chance that the keys pass the test on errors and some attempt is lucky. -/
def luck : ℝ := (Env.random Query.law).Pr (played F S (fun _ _ _ _ _ => True) (around F S C c d (movedFirst F d l t I msg)) >>= fun r =>
  (fun ok => Short r.2.κ ∧ ∃ a, ok a) <$> each 56 fun a => luckyAt F r.2.κ r.1 a t (stop l) r.2.g)
/-- The chance that some candidate of the coordinator is a valid signature on the message under the dealt key. -/
def delivery : ℝ := (Env.random Query.law).Pr (played F S (fun _ _ _ _ _ => True) (around F S C c d fun y =>
    movedFirst F d l t I msg y >>= fun x => lifted F (carried F (stop l) (lastRound F.base _ _ y.1.pk t x))) >>= fun r =>
  hashes ((fun ok => ∃ a, ok a) <$> each 56 fun a => (r.1 a).elim (pure False) (accepts (fun x => call (Oracle.H x)) 55 r.2.κ.table.pk msg)))
variable {F S} in
/-- The signers are t or more members of the last committee that never fall, and the attempts lie in their batch. -/
def Signs : Prop := L.t (stop l) ≤ #t.signers ∧ (∀ i ∈ t.signers, i.val < L.n (stop l) ∧ (stop l, i) ∉ fallen C l) ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a
/-- A lucky run after the moves gives a valid signature, unless the evaluator is wrong for the changed keys. -/
def Delivers : Prop := Toured fun E _ _ F S C c d l => ∀ t I msg ε, Signs C l t I → 0 ≤ ε → E.Alike →
  (S = dealer ∧ Tamper.Correct E ε ∨ S = ideal ∧ IdealKeygen.Correct E ε) →
  luck F S C c d l t I msg - (ε + 2 ^ (-193 : ℝ)) ≤ delivery F S C c d l t I msg
/-- For some evaluator that meets the premise, a toy KEM and a constant hash, each such run after the dealer and a change that
keeps the keys is lucky with positive chance, and it gives a valid signature with positive chance. -/
def Delivered : Prop := ∃ (E : Evaluator) (kem : Kem), Tamper.Correct E (2 ^ (-256 : ℝ)) ∧ E.Alike ∧ Opened kem ∧
  ∀ L, ∃ F : Prims E L kem.CT, ∀ C (d : Change) b l t I msg, Sized L → (∀ κ, d.moved κ = κ) → d.shares = offsets L b → Path C 0 l →
    l.length ≤ 512 → (∀ r, Visits l r → #{j | (r, j) ∈ fallen C l} < L.t r) → Signs C l t I →
    0 < luck F dealer C () d l t I msg ∧ 0 < delivery F dealer C () d l t I msg
end Graupel.Reshare.Moves.Control
