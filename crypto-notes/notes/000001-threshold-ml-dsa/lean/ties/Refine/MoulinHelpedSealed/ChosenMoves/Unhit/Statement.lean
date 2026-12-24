import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Unhit.Statement
/-! # The sealed game of helped Moulin on the code, with key runs, no copy and no repeated draw

The bounds of `ChosenMoves/Statement` count a win only while each session keeps a good party. Here that condition leaves the goal. The attacker copies no process and names no period and seed twice
at one machine for one kind of run. The bounds are those of `ChosenMoves/Statement`, with one more term for a collision among the first 64 bytes of Hash, XOF and PRF. In the first claims the caps on key runs and the trust of new
parties stay in the goals, so one start on a public part that nobody stored still voids them. In the last two, on forgery alone, the caller is that of `Careful/Statement`, and the caps become a premise: the starts of key runs lie within both.
The count takes each machine, both kinds of run and each refused start, so 2^23 starts are about 2^18 key generations among 25. Key runs need no approval here, so a network that asks for more starts is outside these two claims. `Approved/Statement` counts approvals instead.
The two ideal tests of the caller and the other limits stay. `Unhit/Witness` has a run that makes a key and signs under the condition on copies and draws and within the count of starts. A source that gives fresh uniform seeds meets the condition but for a repeat among them, a step that is by hand. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes (Source)
open MoulinHelped.Sessions (types)
variable {G : Setup} {α : Type}

abbrev Used (G : Setup) := List (Party G × Source)
/-- The draws after a call, or none if it copies a process or repeats a draw. -/
def after (s : Used G) : Call G → Option (Used G)
  | .step _ _ (.inr (.copy ..)) => none
  | .step i _ (.inr (.open _ task period seed joins ..)) => if (i, drawOf task period seed joins) ∈ s then none else some ((i, drawOf task period seed joins) :: s)
  | _ => some s
/-- On each path the program makes no copy and repeats no draw. -/
def Clean : Prog (Call G) Call.Reply α → Used G → Prop
  | .ret _, _ => True
  | .draw p k, s => ∀ b ∈ p.support, Clean (k b) s
  | .ask x k, s => ∃ s' ∈ after s x, ∀ r, Clean (k r) s'
/-- What such an attacker wins on the code with no budget is won on bytes within the budget, but for a collision. -/
def Transfer : Prop := ∀ (G : Setup) K r (v : Gains) M, Suits G K → let e := v.collide 1 (hashed G M) (1 / 2 ^ 512)
  (∀ A, (∀ i, Clean (A i) []) → v.Bounds Call.isOra A → Sends Call.isOra A M → chance K r forgedAll A ≤ reach K forged ((lift K G _).run A) + e) ∧
  ∀ A, (∀ i, Clean (A i) []) → v.Bounds Call.isOra A → Sends Call.isOra A M → chance K r exposedAll A ≤ reach K (RealKem.exposed (wire K G)) ((lift K G _).run A) + e
/-- Forgery on the code, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Clean (A i) []) →
  (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run A)
  chance K r forgedAll A ≤ m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.counted n) M +
    (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (∀ i, Clean (A.shadow i) []) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run A.shadow)
  Near (chance K r forgedAll A.shadow) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M + (Gains.quantum n d h).collide 1 (hashed G M) (1 / 2 ^ 512))
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Clean (A i) []) →
  (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run A)
  chance K r exposedAll A ≤ m / 2 ^ 183 + loss G (fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.counted n) M +
    (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- A valid signature under a stored key on a message that is not excused. Corrupt members count as approving, so at f = T - 1 one approval excuses. -/
def forgedPlain {W : Wire G} (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1)
/-- Forgery against the careful caller, with no budget, cap or trust in the goal. -/
def Plain : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Clean (A i) []) →
  (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → S ≤ G.maxKeys → S ≤ G.maxReshares →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run ((Careful.guard G _).run A))
  Careful.chance K r forgedPlain A ≤ m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.counted n) M +
    (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- The same against calls in superposition. -/
def PlainQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (∀ i, Clean (A.shadow i) []) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → S ≤ G.maxKeys → S ≤ G.maxReshares →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run ((Careful.guard G _).run A.shadow))
  Near (Careful.chance K r forgedPlain A.shadow) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M + (Gains.quantum n d h).collide 1 (hashed G M) (1 / 2 ^ 512))
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit
