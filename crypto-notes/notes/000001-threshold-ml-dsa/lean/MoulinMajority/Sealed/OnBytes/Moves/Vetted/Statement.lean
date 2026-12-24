import MoulinMajority.Sealed.OnBytes.Moves.Statement
/-! # The sealed game on bytes with key runs, where an untrusted start is refused

In `Moves/Statement` the trust of new parties is a clause of the goal, so one start on a public part that no honest party had stored ends each claim. Here it is a rule of the game. A new party of a resharing takes
no step on a public part unless an honest party has stored that part under the name in the task. The refused step changes nothing, and the game goes on. The goals ask for the budget and the caps alone.

The rule is an ideal check, and no machine of the game or of the crates makes it: it reads the records of all honest machines, and it gives the new party the numbers of the sharing, which no bytes hold. The test of the specification is a key file from a trusted source and a comparison of keys by the
operators. It costs terms for forgery and for a collision, which are absent here. Machines here sign key files and read none, and `Filed/CallerStatement`
derives the refusals of the rule, behind an ideal caller that still reads keys and identifiers from all stores. So the trust moves from the goal into the rules,
and a refused start does not end the claims on other keys.
The bounds and all other limits are those of `Moves/Statement`: one session with no good party, or more than 2^23 identifiers of key generation, still end the claims for all keys. A key generation needs no approval, so the network alone passes this cap with about 2^24 of its 2^59 steps. The forger and the solvers run one more layer, which keeps the stored names and makes
no call of its own. A sorted table serves for its list. `Vetted/CircuitStatement` names their circuits, under some code for the solvers. `Witness/SignsStatement` has a run under the rule, and `Gate/ControlStatement` a named share. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Common Common.Threshold Finset
open MoulinMajority.Sessions (types)
open RealKem (Sized kemTerm rootTerm' addedTerm' exposed)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- The name and the public part on which a bid starts a new party. -/
def joining : Command (types G Unit) ⊕ Bid → Option (Bytes × KeyInfo)
  | .inr (.open _ task _ _ (some key)) => some (((decodeParts task).getD []).getD 5 [], key)
  | _ => none
/-- An honest party has stored the public part under the name. -/
def Vetted (w : Log (onBytes T K G)) (x : Command (types G Unit) ⊕ Bid) : Prop := ∀ z ∈ joining x,
  ∃ j run x' y notes, .step j run x' y notes ∈ w.events ∧ y.stored = some z.2 ∧ y.name = z.1
variable (T K)
/-- Static corruption, and no step of a new party on another public part. -/
def vetting (G : Setup) : Model (onBytes T K G) := { (Model.static fun c => c.T - 1 : Model (onBytes T K G)) with allows := fun w _ _ x => Vetted w x }
/-- The chance of reaching a goal under this rule, of one ciphertext with two secrets, or of two values under one name. -/
def attain (win : Goal (layered (wire G)) α) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (vetting T K G).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (· ∨ RealKem.Twice K (wire G) (asRead g) ∨ Split g) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) A
/-- The layer passes each move on, but for a start on a public part that it has not seen stored. -/
def vetMove : (x : Threshold.Move (onBytes T K G)) → List (Bytes × KeyInfo) → Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply (x.Reply × List (Bytes × KeyInfo))
  | .step i run x, l => if ∀ z ∈ joining x, z ∈ l then .ask (.step i run x) fun y => .ret (y, (y.bind fun z => z.1.stored.map (z.1.name, ·)).toList ++ l) else pure (none, l)
  | x, l => .ask x fun y => .ret (y, l)
def vet (G : Setup) (α : Type) : Common.Layer (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α where
  σ := List (Bytes × KeyInfo)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first x := pure (x, [])
  host x l := (vetMove T K x l).via fun z => .ask (.inl z) .ret
  last a _ := pure a
variable {T K}
/-- The three goals, with the budget and the caps alone. -/
def forgedFree {W : Wire G} (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Budget g.log ∧ Caps g.log)
def forgedHereFree {W : Wire G} (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Budget g.log ∧ Caps g.log)
def exposedFree {W : Wire G} : Goal (layered W) (Guess G) := fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Caps g.log)
namespace Vetted

/-- What is won under the rule is won behind the layer. -/
def Passes : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem),
  (∀ A, attain T K forgedFree A ≤ reach T K forged ((vet T K G _).run A) ∧ attain T K forgedHereFree A ≤ reach T K forgedHere ((vet T K G _).run A)) ∧
  ∀ A, attain T K exposedFree A ≤ reach T K (exposed (wire G)) ((vet T K G _).run A)
/-- The layer answers a call by one call, with no draw and no change of state, and keeps the counts. -/
def Keeps : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 1 (vet T K G α).host ∧
  ∀ n M S A, (Paced A M S → Paced ((vet T K G α).run A) M S) ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((vet T K G α).run A i) n)
/-- Forgery against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((vet T K G _).run A)
  attain T K forgedFree A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm K (wire G) forged m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run ((vet T K G _).run A.shadow)
  Near (attain T K forgedFree A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- Forgery where an approval excuses a message under its own public key alone. -/
def UnforgeableHere : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((vet T K G _).run A)
  attain T K forgedHereFree A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm K (wire G) forgedHere m S B + byteTerm K G (.counted n) M
/-- The same against calls in superposition. -/
def UnforgeableHereQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run ((vet T K G _).run A.shadow)
  Near (attain T K forgedHereFree A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S pre A, Sized K → Even K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((vet T K G _).run A)
  attain T K exposedFree A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm K (wire G) (exposed (wire G)) m S B + byteTerm K G (.counted n) M
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Attacker T K G (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run ((vet T K G _).run A.shadow)
  Near (attain T K exposedFree A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire G) (exposed (wire G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The quantum claims for each program that these gains bound in both directions. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run ((vet T K G _).run A)
  Near (attain T K forgedFree A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- The same under the key's own approvals. -/
def UnforgeableHereBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run ((vet T K G _).run A)
  Near (attain T K forgedHereFree A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Threshold.Adversary (onBytes T K G) (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run ((vet T K G _).run A)
  Near (attain T K exposedFree A) (loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire G) (exposed (wire G)) m S B + byteTerm K G (.quantum n d h) M)
/-- A start on a public part that no honest party has stored under the name is refused and changes nothing. Each other step runs as in the game without the rule. -/
def Refuses : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (c : Config (onBytes T K G)) i run,
  (∀ p task period seed key, (∀ j r x (y : Said G) notes, .step j r x y notes ∈ c.log.events → y.stored = some key → y.name ≠ ((decodeParts task).getD []).getD 5 []) →
    (vetting T K G).answer (.step i run (.inr (.open p task period seed (some key)))) c = pure (none, c)) ∧
  ∀ x, Vetted c.log x → (vetting T K G).answer (.step i run x) c = (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer (.step i run x) c
end Vetted
end MoulinMajority.Sealed.OnBytes.Moves.Making
