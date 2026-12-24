import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Statement
/-! # The sealed game of helped Moulin on the code, where each key run needs an approval

The game of `Careful/Statement`, where the caller starts a key generation or a resharing only on an approval of its operator for this task, which the first message spends and a refused task does not, as in the specification. The attacker names
the approvals, as it names the messages to sign, so they serve as a count alone: all approvals together lie within both caps, on key generations and on resharings. A start with no approval gets no answer and counts as a step alone. So with no copy and no
repeated draw at a machine the goals hold no budget, no cap and no trust, and within the count of steps the network has no move that voids them. The bounds are those of `Unhit/Statement`, around the attacker whose refused starts a written layer drops.

Limits. S counts the starts that pass the test of approvals, refused ones included, so beside one unspent approval the network can raise it, and with it the terms of the KEM, up to the count of steps. The count of approvals takes each machine, both kinds of run and each retry, so 2^23 approvals are about 2^18 key generations among 25,
and the key-only term is charged for each approval. The network can spend an approval on a run that it then drops, and a key that no honest party stores is outside the goals. An approval names the machine and the bytes of the task, which hold the hashes of the committees, and neither the role nor an expiry.
In the specification the approval of a move names the sharing, the new description and the role, and serves each list of old parties. The step to it is by hand, since refused starts on many lists would each take an approval here. An approval
does not replace the two ideal tests of the caller, on the bytes of committees and on the public part at a new party, and so the claims do not show what an approval of a move guards. Approvals reach the caller over an ideal channel and are lost in no restart. The condition
on copies and draws is read on the calls that pass the test of approvals, refused starts included. `Witness` has one degenerate run, with no move and no corrupt party. The other limits of `Careful/Statement` stay. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Rest upper part)
variable {G : Setup} {α : Type} {K : MoulinHelped.Kem}

/-- A call of the game, or the approval of one start on a task by the operator of a machine. -/
abbrev Ask (G : Setup) := Call G ⊕ Party G × Bytes
abbrev Ask.Reply : Ask G → Type | .inl x => x.Reply | .inr _ => Unit
def Ask.isOra : Ask G → Bool | .inl x => x.isOra | .inr _ => false
abbrev Adversary (G : Setup) (α : Type) := (Party G → Option (Dig × Dig)) → Prog (Ask G) Ask.Reply α
/-- The approvals that are not spent. -/
abbrev Words (G : Setup) := List (Party G × Bytes)
/-- The approvals once machine i has taken a step, or none if the step starts a key run that has none. -/
def spends (l : Words G) (i : Party G) : Command (types G Unit) ⊕ Bid → Option (Words G)
  | .inr (.open _ task ..) => if part task 1 ∈ [[1], [3]] then if (i, task) ∈ l then some (l.erase (i, task)) else none else some l
  | _ => some l
/-- The calls of the careful caller, behind this test. -/
def move (X : Tables) : (x : Ask G) → World K G × Words G → x.Reply × World K G × Words G
  | .inr y, w => ((), w.1, y :: w.2)
  | .inl (.step i run x), w => (spends w.2 i x).elim (none, w) fun l => let r := Careful.move X (.step i run x) w.1; (r.1, r.2, if r.1.any greeted then l else w.2)
  | .inl x, w => let r := Careful.move X x w.1; (r.1, r.2, w.2)
def play (X : Tables) (win : Goal (layered (wire K G)) α) (A : Adversary G α) : PMF Prop :=
  (unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      ((⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World K G), [])).bind fun e =>
    (fixed (table X) (win e.1 e.2.1.read)).map fun b => e.2.1.broke ∨ b
/-- The chance that a call does not return, or that the goal is reached. -/
def chance (K : MoulinHelped.Kem) (r : Rest) (win : Goal (layered (wire K G)) α) (A : Adversary G α) : ℝ := upper fun d => play (tablesOf K r d) win A True
/-- The layer keeps the approvals, and drops each start that has none. -/
def gate (G : Setup) (α : Type) : Common.Layer (Party G → Option (Dig × Dig)) (Ask.Reply (G := G)) α (Party G → Option (Dig × Dig)) (Call.Reply (G := G)) α where
  σ := Words G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (y, [])
  host
    | .inr y, l => pure ((), y :: l)
    | .inl (.step i run x), l => (spends l i x).elim (pure (none, l)) fun l' => .ask (.inl (.step i run x)) fun y => .ret (y, if y.any greeted then l' else l)
    | .inl x, l => .ask (.inl x) fun y => .ret (y, l)
  last a _ := pure a
/-- At most M steps, reads of the directory and approvals together, approvals within both caps, and behind the test at most S starts of key runs and no copy or repeated draw. -/
def Fair (A : Adversary G α) (M S : ℕ) : Prop := Sends Ask.isOra A M ∧ (∀ i, Law.Calls Sum.isRight (A i) (min G.maxKeys G.maxReshares)) ∧
  ∀ i, Law.Calls Call.makes ((gate G α).run A i) S ∧ Clean ((gate G α).run A i) []
/-- The attacker as the reductions of the game on bytes run it. -/
abbrev below (T : Site) (K : MoulinHelped.Kem) (A : Adversary G α) := (relay T K G α).run ((lift K G α).run ((Careful.guard G α).run ((gate G α).run A)))

/-- Forgery, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Ask.isOra (A i) n) → Fair A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := below T K A
  chance K r forgedPlain A ≤ m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.counted n) M +
    (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Ask G) Ask.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Ask.isOra 1 n d h → Fair A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := below T K A.shadow
  Near (chance K r forgedPlain A.shadow) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M + (Gains.quantum n d h).collide 1 (hashed G M) (1 / 2 ^ 512))
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Ask.isOra (A i) n) → Fair A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := below T K A
  chance K r found A ≤ m / 2 ^ 183 + loss G (fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.counted n) M +
    (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- The same against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Ask G) Ask.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Ask.isOra 1 n d h → Fair A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := below T K A.shadow
  Near (chance K r found A.shadow) (m / 2 ^ 183 + loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M +
      (Gains.quantum n d h).collide 1 (hashed G M) (1 / 2 ^ 512))
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
