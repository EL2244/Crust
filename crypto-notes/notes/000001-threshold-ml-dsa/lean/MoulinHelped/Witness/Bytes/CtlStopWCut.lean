import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Model.Bytes.Coordinator
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Runs.Pass
open MoulinMajority MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
variable {G : Setup}

def swBR (a : ByteBlame.CorruptReply G) (S : List (Party G)) (i : Party G) (K : Size) (n : ℕ)
    (e : Finding G ⊕ PrepResult G × Link G × ByteBlame.RoundLog G × (Party G → ℕ)) : ByteBlame.Coordinator G (Option (Finding G) × Bool × List Bytes) := do
  let t : Task G := .batch S.toFinset a.key K
  let .inr (κ, l, h, c) := e | pure (e.getLeft?, false, [])
  let v := h.getLast?.elim {} (·.2.2.1); let l := if t.slots = 0 then l else { l with task := t.afterCommit, n := 17 }
  (fun y => (y.1, y.2, [l.sid])) <$> do
    match ← ByteBlame.coordAfterCommit t.partyList (openMaskedKey t.afterCommit i a.key (h[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed) l v
        (fun j => .reply (c j) v.common (v.own j)) false false c none with
    | .inr (some p, l, c) => ByteBlame.signingSessions l t.partyList c n p false
    | y => pure (y.getLeft?, false)
theorem sw_batch (a : ByteBlame.CorruptReply G) (S : List (Party G)) (i : Party G) (K : Size) (n : ℕ) :
    ByteBlame.batch a S i K n = (do
      let A ← ByteBlame.oracles (call (Ora.a a.key.rho))
      let x ← hashAt "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (ofQ (nth a.key.t) n).2)))]
      let y ← hashAt "key" [List.ofFn a.key.rho, pack [(true, 1536)] (ofQ (nth a.key.t)), x]
      let p := [text "moulin-h-1", le 1 (if K.slots = 0 then 2 else 4), le 1 K.attempts, a.committee, counted (S.map G.point), a.name,
        counted (K.signers.sort (· ≤ ·))] ++ (if K.slots = 0 then [] else [le 1 K.slots ++ le 1 K.holderCount]) ++ [y]
      let e ← ByteBlame.coordBeforeCommit a.key (encode p) ((Task.batch S.toFinset a.key K).plan.party (.batch S.toFinset a.key K) i)
        { party := i, task := .batch S.toFinset a.key K, parts := p, runBelow := .inl 0, first := 0, keys := 0 } [] {} {} 0
      swBR a S i K n e) := by
  rw [ByteBlame.batch]
  rfl
theorem sw_br_found (a : ByteBlame.CorruptReply G) (S : List (Party G)) (i : Party G) (K n : ℕ) (y : Finding G) :
    swBR a S i K n (.inl y) = pure (some y, false, []) := rfl
end MoulinHelped.OnBytes.Witness

namespace MoulinHelped.ByteBlame
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
variable {G : Setup}
def swEA (key : KeyInfo) (task : Bytes) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G) (h : RoundLog G) (_v : View G)
    (r : Broadcast G) (c : Party G → ℕ) (wa : (Party G → Option Bytes) × (Party G → ℕ)) :
    Coordinator G (Finding G ⊕ PrepResult G × Link G × RoundLog G × (Party G → ℕ)) :=
  match wa with
  | (w, at') => do
    let t := l.task; let n := l.n
    let y := sortMessages l w fun j d => (parts l j d).isSome; let c := if n = 0 then at' else c
    if y.Nonempty then return .inl y
    let m (j : Party G) := ((w j).bind (parts l j)).getD []
    let typed (h : RoundLog G) : MoulinHelped.RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
    let b (j : Party G) := (m j).body t j
    let word ← if n = 1 ∨ n = 2 then drawn 64 else if n = (if t.slots = 0 then 3 else 6) then
        (fun A => pack [(true, 1536 * t.attempts)] (if t.slots ≠ 0 then (typed h).word t A else ofQ fun k =>
          nth (imageOf A (after (2816 * candidateOf t r (k / 1536)) ((typed h).roundingSum t))) (k % 1536))) <$> oracles (call (Ora.a key.rho))
      else pure (pack [(false, t.slots * Packed.openedIn t 11)] ((typed h).clear t b))
    let v' := formReply l m word ((typed h).gives t (n + 1) b); let (l', r', _) ← taking l v'; let h' : RoundLog G := h ++ [(l, m, v', r')]
    if n = 2 ∧ ¬ (typed h).SquaresOk t b then return .inl (← h'.discloseAndReplay l c)
    if n = 3 then
      let seeds (i : Party G) := (l.audited.sort (· ≤ ·)).zip (m i).octets; let R := t.rounders.sort (· ≤ ·)
      let names ← R.filterM fun i => h.fails l i (seeds i)
      if names ≠ [] then return .inl { blamed := names }
      let d ← R.mapM fun i => (i, ·) <$> (seeds i).mapM fun (c, x) => (c, ·) <$> dithers l i c x
      if ¬ ((typed h).audit t r fun i => { toCoordinator := (m i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2 then
        return .inl (← h'.discloseAndReplay l c)
    coordBeforeCommit key task (k r' r'.list) l' h' v' r' c
theorem sw_early (key : KeyInfo) (task : Bytes) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G)
    (h : RoundLog G) (v : View G) (r : Broadcast G) (c : Party G → ℕ) :
    coordBeforeCommit key task (.send s k) l h v r c =
      gather l v (l.n = 0) (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) >>= swEA key task k l h v r c := by
  rw [coordBeforeCommit]
  rfl
end MoulinHelped.ByteBlame
