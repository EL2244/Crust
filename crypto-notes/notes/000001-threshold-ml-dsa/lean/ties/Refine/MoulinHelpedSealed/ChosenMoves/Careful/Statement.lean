import Refine.MoulinHelpedSealed.ChosenMoves.Algorithm.Statement
/-! # The sealed game of helped Moulin on the code with chosen keys and resharing, for a caller that tests the public part

The game of `ChosenMoves/Statement`, where the caller of a new party refuses to start unless an honest party has stored a share with the named committee, seed and vector t under the name in the task. The trust then
leaves the goals. The bounds are those of `ChosenMoves/Statement`, around an attacker whose other starts a written layer drops. All other limits and the figures of that file stand, the test of the caller on the bytes of committees among them, so two ideal tests stand under these bounds.

*The test* reads the record of all honest machines, so it is an ideal one, and no term pays for a real one. It stands for the trust of the operators in this part. The named committee is a number in the set-up, and the test reads neither description, where the specification tests the old one. A valid key file alone does not give it, since
anyone can sign one under a key of their own. No party reads a key file in this game, and `Filed/Statement` has a caller that does. The test passes after one store, before confirm, and for old sharings. The two identifiers of
a sharing, which neither the task nor a key file holds, are those of a stored record. Approvals are matched on one of them, so the ideal step also supplies data, and where several stored parts match, the network picks among them. `Stricter` covers each further refusal by a test on the record, for classical counts. By reading, it covers a comparison of the old bytes with those of a store, and it cannot state the approval of the bytes of a key generation, since it is fixed before the keys and sees no directory. Such a test calls no oracle,
draws nothing and sees no earlier bid, so the check of a key file, a comparison of hashes of keys and the refusal of a repeated draw are outside.

*The attacker can still void the claims for all keys.* The budget and both caps stay in the goals. A start, a copy and two equal replies take an honest party off its line, so 8 steps end the budget in a key generation of three with
one corrupt member, and four steps at the one honest signer of a batch do so at f = T - 1. About 2^24 steps at one machine pass the cap on key generations (all by hand). The cap on resharings need not bind, since no premise and no term reads it. Dropped starts still count as steps and starts, and
the work of the layer on its list is not counted. The last two claims name the circuits in the quantum bounds, with the counts and limits of `ChosenMoves/Algorithm/Statement`. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Careful
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Rest upper part)
open scoped ENNReal
variable {G : Setup} {α : Type} {K : MoulinHelped.Kem}

/-- The names and public parts that honest parties stored. -/
def stored (w : Log (layered (wire K G))) : List (Bytes × KeyInfo) := w.events.filterMap fun | .step _ _ _ y _ => y.stored.map (y.name, ·) | _ => none
/-- The part z has the name, the committee, the seed and the vector t that the network names. -/
def Matches (named : Bytes) (key : KeyInfo) (z : Bytes × KeyInfo) : Prop := z.1 = named ∧ z.2.committee = key.committee ∧ z.2.rho = key.rho ∧ z.2.t = key.t
/-- The test against the list s. A start of a new party passes on a part of the list, and takes the identifiers of a part that matches. -/
def checked (s : List (Bytes × KeyInfo)) : Command (types G Unit) ⊕ Bid → Option (Command (types G Unit) ⊕ Bid)
  | .inr (.open p task period u (some key) old new) => if (part task 5, key) ∈ s then some (.inr (.open p task period u (some key) old new)) else
      (s.find? (Matches (part task 5) key ·)).map fun z => .inr (.open p task period u (some z.2) old new)
  | x => some x
/-- The calls of the game, where other starts of new parties are refused. -/
def move (X : Tables) : (x : Call G) → World K G → x.Reply × World K G
  | .step i run x, w => (checked (stored w.log) x).elim (none, w) fun x => World.move X (.step i run x) w
  | x, w => World.move X x w
def play (X : Tables) (win : Goal (layered (wire K G)) α) (A : Adversary G α) : PMF Prop :=
  (unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World K G)).bind fun e =>
    (fixed (table X) (win e.1 e.2.read)).map fun b => e.2.broke ∨ b
/-- The chance that a call does not return, or that the goal is reached. -/
def chance (K : MoulinHelped.Kem) (r : Rest) (win : Goal (layered (wire K G)) α) (A : Adversary G α) : ℝ := upper fun d => play (tablesOf K r d) win A True
/-- The goals, within the budget and the caps on identifiers alone. -/
def forging : Goal (layered (wire K G)) Claim := fun f g => do
  pure ((← (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Budget g.log ∧ Caps g.log)
def finding : Goal (layered (wire K G)) (Guess G) := fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Caps g.log)
/-- The layer notes each store that it is shown, and drops each start on another part. -/
def guard (G : Setup) (α : Type) : Common.Layer (Party G → Option (Dig × Dig)) (Call.Reply (G := G)) α (Party G → Option (Dig × Dig)) (Call.Reply (G := G)) α where
  σ := List (Bytes × KeyInfo)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (y, [])
  host
    | .step i run x, s => (checked s x).elim (pure (none, s)) fun x => .ask (.inl (.step i run x)) fun y => .ret (y, (y.bind fun y => y.stored.map (y.name, ·)).toList ++ s)
    | x, s => .ask (.inl x) fun y => .ret (y, s)
  last a _ := pure a
/-- What is won against this caller is won in the game of `ChosenMoves/Statement`, at no more calls, steps or starts. -/
def Guarded : Prop := ∀ (G : Setup) K r,
  (∀ A, chance K r forging A ≤ ChosenMoves.chance K r forged ((guard G _).run A)) ∧ (∀ A, chance K r finding A ≤ ChosenMoves.chance K r (RealKem.exposed (wire K G)) ((guard G _).run A)) ∧
  ∀ (α : Type) (A : Adversary G α) n M S, ((∀ i, Law.Calls Call.isOra (A i) n) → ∀ i, Law.Calls Call.isOra ((guard G α).run A i) n) ∧ (Paced A M S → Paced ((guard G α).run A) M S)
/-- A caller that also refuses each step that fails the test P on the record. -/
def strict (P : Log (layered (wire K G)) → Party G → ℕ → Command (types G Unit) ⊕ Bid → Prop) (X : Tables) : (x : Call G) → World K G → x.Reply × World K G
  | .step i run x, w => if P w.log i run x then move X (.step i run x) w else (none, w)
  | x, w => move X x w
/-- The attacker keeps the record from what it is shown, and drops these steps itself. -/
def track (P : Log (layered (wire K G)) → Party G → ℕ → Command (types G Unit) ⊕ Bid → Prop) : (x : Call G) → Log (layered (wire K G)) → Prog (Call G) Call.Reply (x.Reply × Log (layered (wire K G)))
  | .step i run x, s => if P s i run x then .ask (.step i run x) fun y => .ret (y, y.elim s fun y => s.add (.step i run (x.map id fun _ => .copy 0 0) y [])) else pure (none, s)
  | x, s => .ask x fun y => .ret (y, s)
/-- A run against such a caller has the law of a run of this game, at no more calls, steps or starts. -/
def Stricter : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (α : Type) P (p : Prog (Call G) Call.Reply α),
  (∀ (X : Tables) (w : World K G), lawWith (fun x w => .pure (strict P X x w)) p w = lawWith (fun x w => .pure (move X x w)) (Prod.fst <$> p.serve (track P) w.log) w) ∧
  ∀ (o : Call G → Bool) n s, Law.Calls o p n → Law.Calls o (Prod.fst <$> p.serve (track P) s) n
/-- Forgery, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run ((guard G _).run A))
  chance K r forging A ≤ m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run ((guard G _).run A.shadow))
  Near (chance K r forging A.shadow) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run ((guard G _).run A))
  chance K r finding A ≤ m / 2 ^ 183 + loss G (fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.counted n) M
/-- The same against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run ((guard G _).run A.shadow))
  Near (chance K r finding A.shadow) (m / 2 ^ 183 + loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The same from key recovery by the finder alone. -/
def SecretQuantumByFinder : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run ((guard G _).run A.shadow))
  Near (chance K r finding A.shadow) (m / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K (wire K G)).run B))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)

/-! ## The bounds with circuits in their terms -/
/-- x is the advantage in IND-CCA2 of the named circuit of a solver around A, under some code of the answers and under each one-to-one code. -/
def Solved {G : Setup} {α : Type} (T : Site) (K : MoulinHelped.Kem) (named : Bool) (win : Goal (layered (wire K G)) α) (m : ℕ)
    (A : Quantum.Attacker (Party G → Option (Dig × Dig)) (Call G) Call.Reply α) (q d n : ℕ) (x : ℝ) : Prop :=
  let L := (guard G α).comp ((lift K G α).comp (attacking T K named win m))
  let Under (V : Type) [Fintype V] [AddCommGroup V] (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V) : Prop := ∀ b,
    let C := Hop.general L (fun _ => false) A b n 4 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) n
      ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run ((relay T K G α).run ((lift K G α).run ((guard G α).run A.shadow))))) C ∧ x = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
  (∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V), ∃ code side, Under V code side) ∧
  ∀ (V : Type) [Fintype V] [AddCommGroup V] code side, (∀ z, Function.Injective (side z)) → Under V code side
/-- `UnforgeableQuantum`, where the terms for key-only forgery and for IND-CCA2 are advantages of named circuits. -/
def UnforgeableByCircuits : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (RealKem.unlayer K (wire K G)).run ((relay T K G _).run ((lift K G _).run ((guard G _).run A.shadow))); let n' := Making.calls G M + 4 * h
  ∃ (first : ℕ → ℝ) (solving : Bool → ℝ),
    (∀ κ, Circuit ((guard G _).comp ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (KeyOnly.forgingAll G false κ))))) A n d n' (forgerLate G κ B)
        (first κ = World.rom.nma65 true ·) ∧
      Circuit ((guard G _).comp ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (LightSimulator.forgingLate G false κ))))) A n d n'
        ((LightSimulator.forgingLate G false κ).run B) (first κ = World.rom.nma65 true ·)) ∧
    (∀ named, Solved T K named forged (2 ^ 8 * S) A n d (solverCalls G M + 4 * h) (solving named)) ∧
    Near (chance K r forging A.shadow) (m / 2 ^ 183 + loss G (fun κ => first κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512))
      (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + (solving false + solving true + (2 ^ 8 * S : ℕ) * G.n * (2 * K.fail + 3 * secrets G m * RealKem.spread K)) + byteTerm K G (.quantum n d h) M)
/-- The same for `SecretQuantum`. The circuit of the finder alone has the advantage in the term of `SecretQuantumByFinder`. -/
def SecretByCircuits : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (RealKem.exposing K (wire K G)).run ((relay T K G _).run ((lift K G _).run ((guard G _).run A.shadow))); let n' := Making.calls G M + 4 * h
  ∃ (first : ℕ → ℝ) (solving : Bool → ℝ),
    (∀ κ, let P (C) := first κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
        KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) = KeyOnly.recover C
      Circuit ((guard G _).comp ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (KeyOnly.findingAll G true κ))))) A n d n'
        (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) P ∧
      Circuit ((guard G _).comp ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (LightSimulator.findingLate G true κ))))) A n d n'
        ((LightSimulator.findingLate G true κ).run B) P) ∧
    (∀ named, Solved T K named (RealKem.exposed (wire K G)) (2 ^ 8 * S) A n d (solverCalls G M + 4 * h) (solving named)) ∧
    Near (chance K r finding A.shadow) (m / 2 ^ 183 + loss G fun κ => first κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
      (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + (solving false + solving true + (2 ^ 8 * S : ℕ) * G.n * (2 * K.fail + 3 * secrets G m * RealKem.spread K)) + byteTerm K G (.quantum n d h) M)
end Refine.MoulinHelpedSealed.ChosenMoves.Careful
