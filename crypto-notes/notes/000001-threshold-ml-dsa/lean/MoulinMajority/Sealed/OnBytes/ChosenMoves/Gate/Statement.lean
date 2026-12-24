import MoulinMajority.Sealed.OnBytes.ChosenMoves.Vetted.Statement
/-! # The sealed game on bytes with chosen keys and resharing: a share is stored only after all honest parties of the run took part

A party stores a share on a step that shows the task and the identifier of its run. The goal here is a store that comes too early: before some honest party of that run, old or new, has taken five
steps under the same task and identifier, which for an old party of a resharing are all its steps up to its last message. A store with no such mark, on a task that is not fit, at a party that does not store in that run, with other numbers
than those of the run, or in a resharing with another public key than that of the task, counts too. No agreement on a generated key is claimed, and a key generation stores at its 27th step, so five steps are a small part of it. The bounds hold the terms of the layer, of the KEM and of the step to bytes, and no term for ML-DSA-65. They are stated with the trust of new parties in the goal, and under the rule of `Vetted/Statement`, whose limits then hold.

So an honest party stores a moved key only if each honest old party of the signing set in the task took its steps in this move. The claim is on stores alone,
among fit committees. The gate in section 7 of proofs/second-committees.md lies earlier, where shares are read, and bears unfit targets.
A rule that a party starts a move only on an approval would narrow the excuses of `ChosenMoves/Statement` alone (by hand), and no such rule is in the game. A step counts whether or not it passed its tests. A win counts only within the budget for all sessions of all keys, and one
ciphertext with two secrets or two first bytes under one name win. No premise and no term reads the caps on identifiers of key runs, so they need not bind. The terms of the KEM lead. A search for coins gives about 2^-68 classically (2^-56.3 by the lattice estimate below) and 2^-34 in depth 2^32 at work 2^128 and a start at each of 2^59 steps. At a failure rate of 2^-175 and a spread of 2^-256, failures and repeats cost about 2^-99 among
256 machines and 2^-83 among 2^15 (by hand). Each chance up to about 2^-90 meets the quantum bounds at 2^128 calls in 2^32 layers, and they are void from about 2^162 calls, once calls times layers reach about 2^250, or once the work of the search for coins times its depth reaches 2^194.
The terms of the KEM and the relay are those of `ChosenMoves/Statement`, with its figures: the work of the relay and the solvers is not counted, at this work the search for coins gives about 2^-45 classically and 2^-11 in depth 2^32 (2^-8 in the layers of the solvers, and void if streams are filled in sequence), the quantum bounds are void there at one key
of ML-KEM, and the spread is a heuristic premise (at 2^-174.8 repeats cost 2^-21.6 among 256 machines and 2^-2.2 among 2^15). The figures at the work of the solvers take indexed tables and one pass over each stream, a form that is not written. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. At 2^59 starts and the depth of the adversary the search then gives 2^-38 and 2^-6, or 2^-20 and a void from about 2^145 in calls times depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). `Gate/ControlStatement` has the
controls. The two solvers of IND-CCA2 are those for this goal, whose test makes no call, so the claims `SolversInBound` name their circuits.
`Witness/SignsStatement` has a move with a store after all these steps, and no claim says that an honest run is gated. The search for coins leaves out the
lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of the search loses
11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the core-SVP
estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search still
leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more
challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Common Common.Threshold Finset
variable {G : Setup} {W : Wire G}

/-- Party j took its step k under the task t and the identifier rid. -/
def TookStep (l : List (Event (layered W))) (j : Party G) (t : Task G) (rid : Dig) (k : ℕ) : Prop := ∃ run x y notes, .step j run x y notes ∈ l ∧ y.mark = some (t, rid, k)
/-- Each store shows its run, lies at a member of the committee in which the run ends, holds the numbers of a fit task and, in a resharing, its public key, and comes after five steps of each honest party of the run. -/
def Gated (w : Log (layered W)) : Prop := ∀ l i run x y notes l', w.events = l ++ .step i run x y notes :: l' → ∀ key ∈ y.stored, ∃ t rid n, y.mark = some (t, rid, n) ∧
  ¬ t matches .batch .. ∧ i ∈ G.members (target t) ∧ G.members key.committee = G.members (target t) ∧ key.runNo = code rid ∧ key.keyNo = (keyIn t).elim (code rid) (·.keyNo) ∧
  t.Ok ∧ (∀ k ∈ keyIn t, (key.rho, key.t) = (k.rho, k.t)) ∧ ∀ j ∈ everyone t \ G.corrupt, ∀ k < 5, TookStep l' j t rid k
/-- The first store of the key for committee ρ under the number of the move rid is at a member of ρ, in this move, after the first five steps of all honest members of both committees. -/
def Handover (w : Log (layered W)) (key : KeyInfo) (ρ : ℕ) (rid : Dig) : Prop := let t : Task G := .reshare (G.members key.committee) key ρ
  ∃ l i run x y notes l' n, w.events = l ++ .step i run x y notes :: l' ∧ y.stored = some { key with runNo := code rid, committee := ρ } ∧ y.mark = some (t, rid, n) ∧ i ∈ G.members ρ ∧
    (¬ ∃ j run x y notes, .step j run x y notes ∈ l' ∧ y.stored = some { key with runNo := code rid, committee := ρ }) ∧
    ∀ j ∈ (G.members key.committee ∪ G.members ρ) \ G.corrupt, ∀ k < 5, TookStep l' j t rid k
/-- A store that is not gated, within the budget and the caps. -/
def ungated (_ : Unit) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := pure (¬ Gated g.log ∧ Budget g.log ∧ Capped g.log)
/-- The same with no clause on trust. -/
def ungatedFree (_ : Unit) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := pure (¬ Gated g.log ∧ Budget g.log ∧ Caps g.log)
namespace Making
open RealKem (Sized kemTerm rootTerm' addedTerm')
/-- Against a classical adversary with n calls. -/
def Gate : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Room G (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let B := (relay T K G _).run A
  reach K ungated A ≤ addedTerm' (.counted (n + 5 * M)) G (own G m) m + kemTerm K (wire K G) ungated m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def GateQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker K G Unit), Sized K → Even K → T.Codes G → Room G (M + G.n) →
  A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach K ungated A.shadow) 0 (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) ungated m S B + byteTerm K G (.quantum n d h) M)
/-- The same for each program that these gains bound in both directions. -/
def GateBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes K G) Unit), Sized K → Even K → T.Codes G → Room G (M + G.n) →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach K ungated A) 0 (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) ungated m S B + byteTerm K G (.quantum n d h) M)
/-- The three bounds under the rule that refuses an untrusted start. -/
def Vetted.Gate : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Room G (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let B := (relay T K G _).run ((vet K G _).run A)
  attain K ungatedFree A ≤ addedTerm' (.counted (n + 5 * M)) G (own G m) m + kemTerm K (wire K G) ungated m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def Vetted.GateQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker K G Unit), Sized K → Even K → T.Codes G → Room G (M + G.n) →
  A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run ((vet K G _).run A.shadow)
  Near (attain K ungatedFree A.shadow) 0 (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) ungated m S B + byteTerm K G (.quantum n d h) M)
/-- The same for each program that these gains bound in both directions. -/
def Vetted.GateBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes K G) Unit), Sized K → Even K → T.Codes G → Room G (M + G.n) →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run ((vet K G _).run A)
  Near (attain K ungatedFree A) 0 (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) ungated m S B + byteTerm K G (.quantum n d h) M)
end Making
end MoulinMajority.Sealed.OnBytes.ChosenMoves
