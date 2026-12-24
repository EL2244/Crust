import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Model.Claims
/-! # The claims on bytes with one multi-user advantage for ML-KEM

The IND-CCA2 game for many keys and many challenges has one bit and at most m challenges. The claims here pay for
ML-KEM by one advantage in that game, in place of a sum over ciphertexts and hosts. -/
open MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.ManyKeys
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- Encaps and Decaps under the key with the index i. -/
inductive Ask (ι : Type) | enc (i : ι) | dec (i : ι) (ct : Bytes)
/-- A challenge with its key, or a decapsulated key. A refused call gives none. -/
abbrev Ask.Reply {ι : Type} : Ask ι → Type | enc _ => Option (Bytes × Coins) | dec .. => Option Coins
/-- IND-CCA2 for many keys and many challenges. -/
def game (K : Kem) (ι : Type) [Fintype ι] (m : ℕ) (own : Bool) : Game (ι → Bytes) (Ask.Reply (ι := ι)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    ((fun x : ι → Dig => (fun i => (K.gen (x i)).1, x, ([] : List (ι × Bytes)))) <$> sample (unif _))
    (fun | .enc i, s => if s.2.length < m then (fun c : Coins × Coins => let y := K.enc (K.gen (s.1 i)).1 c.1
              (some (y.1, if own then y.2 else c.2), s.1, s.2 ++ [(i, y.1)])) <$> sample (unif _) else pure (none, s)
         | .dec i ct, s => pure (if (i, ct) ∈ s.2 then none else some (K.dec (K.gen (s.1 i)).2 ct), s)) fun b _ => pure b
/-- The advantage of D in IND-CCA2 for many keys and at most m challenges. -/
def cca (K : Kem) (ι : Type) [Fintype ι] (m : ℕ) (D : (ι → Bytes) → Prog (Ask ι) Ask.Reply Bool) : ℝ :=
  |(game K ι m true).chance D - (game K ι m false).chance D|
variable (k : Kit G)
/-- The hosts, each named by a party. -/
abbrev Hosts := {h : Party G // k.host h = h}
/-- The solver, which passes Encaps and Decaps at a host on to the game. -/
def toMany : Layer (Party G → Bytes) (KemCall.Reply (G := G)) Bool (Hosts k → Bytes) (Ask.Reply (ι := Hosts k)) Bool where
  σ := KemState G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := (fun x => (fun h => if e : k.host h = h then y ⟨h, e⟩ else x.1 h, x.2)) <$> KemState.first k
  host
    | .enc h, s => if e : k.host h = h then .ask (.inl (.enc ⟨h, e⟩)) fun r =>
        let x := r.map fun x => (x.1, List.ofFn x.2); .ret (x, s.1, s.2 ++ x.toList.map (h, ·)) else pure (none, s)
    | .dec h ct, s => if e : k.host h = h ∧ ∀ x ∈ s.2, ¬ (x.1 = h ∧ x.2.1 = ct) then
        .ask (.inl (.dec ⟨h, e.1⟩ ct)) fun r => .ret ((List.ofFn (r.getD 0), false), s)
      else KemCall.answer k true (fun _ => true) (.dec h ct) s
  last b _ := pure b
/-- Its advantage above a caller B of ML-KEM. -/
def advantage (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) : ℝ := cca k.K (Hosts k) k.m ((toMany k).run B)

variable {k}
/-- The terms of ML-KEM: a failed Decaps, two equal ciphertexts, and the one advantage. -/
def kemTerms' (last : α → State G → X Bool) (A : ByteAdversary G α) : ℝ :=
  k.m * #{h | k.host h = h} * (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) +
  advantage k ((safe k false).run ((above k last).run A))
/-- The chance of a win is near x plus the terms of ML-KEM, with the one advantage. -/
def Close' (last : α → State G → X Bool) (v : Gains) (M : ℕ) (A : ByteAdversary G α) (x : ℝ) : Prop := let n := calls M
  Near ((onBytes k last).chance A) (x + kemTerms' (k := k) last A)
    (max 0 (v.hideX 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideX 2 n (n / 2 ^ 512)))
    (max 0 (v.hideE 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideE 2 n (n / 2 ^ 512)) + max 0 (v.collide 2 n (1 / 2 ^ 512)) +
      3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512)
/-- Each win on bytes that does not read the table of pads is near the same win over ideal channels. -/
def ChannelsIdeal' : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → State G → X Bool), k.Ok → Unpadded last →
  Against fun v M A => Close' (k := k) last v M A ((MoulinHelped.game last).chance (reduced (k := k) A))
/-- Unforgeability and secrecy on bytes, in the nested form. -/
def Bound' : Prop := ∀ (G : Setup) (k : Kit G) (a : ℝ), k.Ok → 1 < a → a ≤ 2 ^ 16 → Against fun v M A =>
  let u := ((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (M + 2) + 2
  let x := checkError G + samplerFactor G * bound G.caps Chain.law21 a (u.under id (1024 * N)) (32 * N) ((simulator G).run (reduced (k := k) A))
  Close' (k := k) (adversaryWins true) v M A x ∧ Close' (k := k) (adversaryWins false) v M A (x + u.collide 1 (1024 * N) (1 / 2 ^ 512))
/-- Key consistency on bytes. -/
def KeyConsistent' : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → Against fun v M A => Close' (k := k) inconsistent v M A (checkError G + G.maxKeys / 2 ^ 146)
def ConcreteAt' (k : Kit G) (A : ByteAdversary G Win) (M : ℕ) (x : ℝ) : Prop := G.maxRuns ≤ 2 ^ 64 → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 → G.maxAttempts ≤ 2 ^ 60 →
  Sends ByteMove.isOra A M → M ≤ 2 ^ 80 → ∀ (b : Bool) (Y Z : ℝ), kemTerms' (k := k) (adversaryWins b) A ≤ Z →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) A)))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  (onBytes k (adversaryWins b)).chance A ≤ (x + √(Z + 1 / 2 ^ 70 + 1.001 * G.maxKeys *
    (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)))) ^ 2
def Concrete' : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
  (∀ (A : Quantum.Attacker (Party G → Bytes) (ByteMove G) ByteMove.Reply Win) (n d h : ℕ), A.Caps ByteMove.isOra 1 n d h →
    n ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → ConcreteAt' k A.shadow M (1 / 2 ^ 19)) ∧
  ∀ A, (∀ i, Law.Calls ByteMove.isOra (A i) (2 ^ 180)) → ConcreteAt' k A M 0
/-- The one advantage is at most the sum of the single-challenge advantages. -/
def Summed : Prop := ∀ (G : Setup) (k : Kit G) (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool),
  advantage k B ≤ ∑ n ∈ range k.m, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B)
/-- The oracle calls of the solver. -/
def KemSolverCalls : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → State G → X Bool), k.Ok →
  (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
  Hop.Solver ((above k last).comp ((safe k false).comp (toMany k))) ByteMove.isOra (fun _ => false)
    (fun A => (toMany k).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) 2 (2 ^ 40) False
def Claims : Prop := ChannelsIdeal' ∧ Bound' ∧ KeyConsistent' ∧ Concrete' ∧ Summed ∧ KemSolverCalls
end MoulinHelped.ManyKeys
