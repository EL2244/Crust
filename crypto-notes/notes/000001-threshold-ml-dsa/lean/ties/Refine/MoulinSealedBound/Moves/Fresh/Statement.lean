import Refine.MoulinSealedBound.Moves.Careful.Statement
/-! # The sealed game on the code with resharing, with no copy and no repeated draw

The bounds of `Moves/Careful/Statement` count a win only within the budget on forks and the caps on key runs. Here these conditions leave the goal, and premises on the attacker take their place. The caller is that of
`Moves/Careful/Statement`. The attacker still names the period and the seed of each draw, but it copies no process, names no period and seed twice for one kind of task and role at one machine, refused starts included, and asks for no
more starts of key generation and resharing together than the smaller cap, at most 2^23. Then each right secret counts, and each forgery on a message that no committee with a stored share approved, at the price of the bound within the
budget and the caps plus one term for collisions among hashes, draws and nonces.

Limits. A start needs no approval, so 2^23 starts of key runs at one honest machine of any committee, one copy or one repeated seed leave the premises for all keys. Neither the code nor this caller tests them, so they are further duties
of the callers. The count takes each machine, both kinds of run and each refused start, so 2^23 starts are about 2^18 key generations among 25 parties, and the loss sums over the cap on keys. One key and one move between committees of
17 of 25 take 43 starts or more, and with the reduction as written the first term is void at 2^59 steps from 14 to 25 starts if no call is made and, at 2^128 calls, for
each count that holds a key (by hand). A caller with uniform seeds repeats one with chance at most M^2 / 2^513, and the step to it is by hand. The other limits of
`Moves/Careful/Statement` hold, among them: the ideal test of a new party on the public part, moves that need no approval, so that a key is as safe as its weakest
committee, no machine in two committees, old shares
that stay, KEM keys that are honestly made also at corrupt members, static corruption, at most 2^59 steps, and no count of work. No claim names circuits for the quantum bounds, and no run within these premises is shown. -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Fresh
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (part)
variable {G : Setup} {α : Type}

/-- The machine, the kind of the task, the role, the period and the seed that a call names. -/
def named : Call G → List (Party G × Fin 256 × Bool × Fin (2 ^ 64) × Dig)
  | .step i _ (.inr (.open _ task period seed joins)) => [(i, (part task 1).headD 0, joins.isSome, period, seed)] | _ => []
/-- On each path no call copies a process, and none names a draw of L or of an earlier call. -/
def Sound : Prog (Call G) Call.Reply α → List (Party G × Fin 256 × Bool × Fin (2 ^ 64) × Dig) → Prop
  | .ret _, _ => True
  | .draw p k, L => ∀ b ∈ p.support, Sound (k b) L
  | .ask x k, L => (∀ i run p p', x ≠ .step i run (.inr (.copy p p'))) ∧ (∀ z ∈ named x, z ∉ L) ∧ ∀ y, Sound (k y) (named x ++ L)
/-- The S starts of key runs stay within both caps, with no copy and no repeated draw. -/
def Sparing (A : Adversary G α) (S : ℕ) : Prop := S ≤ G.maxKeys ∧ S ≤ G.maxReshares ∧ ∀ i, Sound (A i) []
/-- A valid signature under a stored key, on a message that no signing set of a committee that stores the key has approved. -/
def forgedFree {W : Wire G} (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1)
/-- Forgery, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits T G K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing A S →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A))
  Careful.chance T K r forgedFree A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) forgedHere m S B + byteTerm K G (.counted n) M +
    (Gains.counted (n + 4 * M + G.n)).collide 1 (own G m) (1 / 2 ^ 512)
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits T G K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → Sparing A.shadow S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A.shadow))
  Careful.chance T K r forgedFree A.shadow ≤ (√(loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) forgedHere m S B)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + byteTerm K G (.quantum n d h) M
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits T G K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing A S →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A))
  Careful.chance T K r found A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) (RealKem.exposed (wire G)) m S B + byteTerm K G (.counted n) M +
    (Gains.counted (n + 4 * M + G.n)).collide 1 (own G m) (1 / 2 ^ 512)
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits T G K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → Sparing A.shadow S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A.shadow))
  Careful.chance T K r found A.shadow ≤ (√((loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) (RealKem.exposed (wire G)) m S B)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + byteTerm K G (.quantum n d h) M
end Refine.MoulinSealedBound.Moves.Fresh
