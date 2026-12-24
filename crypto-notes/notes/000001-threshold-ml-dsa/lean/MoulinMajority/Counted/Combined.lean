import MoulinMajority.Counted.Cheaters
import MoulinMajority.Counted.Forgery
/-! # Majority Moulin: the combined claim with counted reductions

The game, the coordinator, the counts and the bound are those of Model/Bytes/Combined. Queries, registers, tolls,
steps, units and upkeep are those of Forgery, with its limits. The reductions may depend on the setup, the kit, the
sampler, the caps and the cap n on batches, within a stated length. They are chosen before the searches, the prices
and the adversary. Each lattice term gains 4 ε T, where T is spent, and Y must cover these terms. Each message also
pays for each party and for searches, and a value for the adversary may grow with the messages.

Caps and floors. The claim holds for query depth at most 2^32, 2^60 attempts and 2^39 ciphertexts, has a floor of
2^-82, and says nothing at level 2 from 2^22.9 batches on. Corruption is static, the hashes are random oracles,
SelfTargetMSIS has the two calls of the verifier, and the quantum reading (Cost.Superposed.Row) needs memory of over
2^123 bits read in superposition at 2^72 messages, and private oracles as keyed sponges with no term. -/
open Cost Cost.Circuit MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Forgery MoulinMajority.OnBytes
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Combined
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val
open Cost.Data (code)
open Common (Layer Nothing Sends)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.OnBytes (Play Question Aim)
open MoulinMajority.Approvals (Report)
open MoulinMajority.Counted (Caps)
open MoulinMajority.Counted.Cheaters (Prices searching Family)
variable {G : Setup}

/-- Calls of the game on bytes, calls of operators, and replies of the cheaters. -/
abbrev Call (G : Setup) := Forgery.Call G ⊕ Approvals.OperatorCall G ⊕ Cheaters.CorruptReply G
abbrev Reply : Call G → Type := Two Call.Reply (Two (fun _ => Option Unit) fun _ => Option (Question G))
def Call.isOra : Call G → Bool := Sum.elim Forgery.Call.isOra fun _ => false
def Call.kind : Call G → ℕ := Sum.elim Forgery.Call.kind fun _ => 5
variable (z : ℕ → Search G)
def Call.read : (x : Call G) → Prog (Play G) Play.Reply (Reply x)
  | .inl x => x.read.via fun y => call (R := Play.Reply) (.inl (.inr y)) | .inr (.inl w) => call (R := Play.Reply) (.inl (.inl w))
  | .inr (.inr a) => call (R := Play.Reply) (.inr (a.up z))
abbrev Adversary (G : Setup) := (Party G → Bytes) → Prog (Call G) Reply Aim
/-- The adversary of the combined game. Each call becomes one call. -/
def combined (A : Adversary G) : CombinedAdversary G := fun pk => (A pk).via (Call.read z)
instance : ∀ u : Call G, Nonempty (Reply u) := fun | .inl u => inferInstanceAs (Nonempty u.Reply) | .inr (.inl _) => ⟨none⟩ | .inr (.inr _) => ⟨none⟩
instance : ∀ u : Call G, Data (Reply u) := fun | .inl u => inferInstanceAs (Data u.Reply) | .inr (.inl _) => inferInstance | .inr (.inr _) => inferInstance
variable (k : Kit G) (x : Caps) (y : Cheaters.Prices) (E : Library) (n : ℕ)
/-- The three numbers in a key record that the cheaters name sum to 2^256 or more. -/
def Wide : Call G → Prop | .inr (.inr a) => 2 ^ 256 ≤ a.key.runNo + a.key.keyNo + a.key.committee | _ => False
/-- At most M messages, each of at most B bits and not Wide, and an output of at most B bits. -/
def Brief (A : Adversary G) : Prop := Sends Call.isOra A x.M ∧ ∀ i,
  Law.Calls (fun u => !u.isOra ∧ (x.B < (code u).size ∨ Wide u)) (A i) 0 ∧
  Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ x.B

section
variable (c : ℕ → ℕ)
/-- The own steps and tolls, with c 41 more permutations for each block of the cap B at each party and message. -/
def spent (G : Setup) : ℕ := Cheaters.ownSteps x y c G + (G.n + x.M + 1) * (c 41 * y.g * (x.B / 1088 + 1))
/-- Φ s bounds what the copies of tables hold. A move writes at most c 6 bits beside what Φ gains, so all writes sum to at
most the upkeep. -/
def Kept {Q' : Type} [Data Q'] (R' : Q' → Type) [∀ z, Data (R' z)] (M : Reduction) (φ : Shape) (Φ : Val → ℕ) (s : Val) : Prop :=
  φ.Writes keyBits (num 0) s (Φ s) ∧ Φ s ≤ room x c ∧ ∀ u : Call G, ¬ u.isOra → (code u).size ≤ x.B → ¬ Wide u → Ends R' E (2 ^ 14)
    (fun r _ => ∃ m, φ.Writes keyBits s r.1.snd m ∧ m + Φ s ≤ c 6 + Φ r.1.snd) (run E M.host (pair (code u) s)) 0
variable (A : Adversary G) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Data I'] [Data Q']
  [∀ u, Data (R' u)] [Data α'] [Nonempty α']
/-- The program that the reduction M makes of the adversary A. -/
def runs : I' → Prog Q' R' α' := (M.layer E Call.isOra).run A
/-- Costed of Forgery. A query carries the tag 0 in front, and a value for the adversary has c 46 bits more for each
message. -/
def Costed (T : ℕ) (τ : Call G → ℕ) (below : Bool) : Prop := ∃ (φ : Shape) (Φ : Val → ℕ), M.size + 16 * φ.text ≤ c 0 ∧
  M.Costs I' α' R' E Call.isOra (2 ^ 14) (c 1 + c 2 * G.n + c 46 * (x.M + 1)) A (2 ^ 20 + 2 ^ 16 * G.n) T (fun s =>
    M.Quick (Reply (G := G)) R' E Call.isOra (2 ^ 14) (c 1) τ s ∧ Kept (G := G) x E c R' M φ Φ s ∧
    ∀ j < 5, ∀ a ≥ (room x c).size, ∀ g u v w,
      Wired (lends below) a g M φ (.node (.known (num 0)) (site j u v w)) (fun d => units c a g j (u + v + w) (perms j d)) s) ∧
  Law.Pointwise Call.isOra (Sum.elim (fun _ => below) fun _ => true) (c 3)
    (M.layer E Call.isOra : Layer (Party G → Bytes) (Reply (G := G)) Aim I' R' α').host
/-- Costed at the own steps spent and the steps of queries. -/
def Fast (below : Bool) : Prop :=
  Costed x E c A M I' R' α' (spent x y c G) (fun u => steps y.toPrices c u.kind (code u).size) below
end

variable (c : ℕ → ℕ → ℕ) (F : Cheaters.Family)
/-- The bound at a level, with the advantages of the reductions. -/
def BoundAt (A : Adversary G) (level q d h : ℕ) : Prop := ∀ Y Z : ℝ,
  ManyKeys.cca k.K (Hosts k) k.m (runs E A (F.kem level) _ _ _) ≤ Z →
  (∀ κ < G.maxKeys, Chain.mlwe (runs E A (F.mlwe κ) _ _ _) + Shared.Gauss.selfTarget (runs E A (F.sis κ) _ _ _) +
    4 * x.ε * (spent x y (c 1) G + spent x y (c 2) G) ≤ Y) →
  (OnBytes.whole k level).chance (met k n (combined z A)) ≤
    bound q d h G.maxKeys (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y Z
/-- The reductions are fast, and the bound holds at each level for quantum and for classical adversaries. The numbers c 0
serve ML-KEM, c 1 MLWE and c 2 SelfTargetMSIS. -/
def Holds (A : Adversary G) : Prop :=
  (∀ level, Fast x y E (c 0) A (F.kem level) (Hosts k → Bytes) (Ask.Reply (ι := Hosts k)) Bool false) ∧
  (∀ κ < G.maxKeys, Fast x y E (c 1) A (F.mlwe κ) (Mat × Vec 6 Fq) Nothing Bool false ∧
    Fast x y E (c 2) A (F.sis κ) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true) ∧
  ∀ level, (∀ (Q : Quantum.Attacker _ _ _ Aim) q d h, Q.Caps Call.isOra 1 q d h → A = Q.shadow →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → BoundAt z k x y E n c F A level q d h) ∧
    ∀ h ≤ 2 ^ 180, (∀ i, Law.Calls Call.isOra (A i) h) → BoundAt z k x y E n c F A level 0 0 h
/-- One family of programs serves all searches, prices and adversaries. -/
def Claims : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∃ F : Cheaters.Family, ∀ (z : ℕ → Search G) y A, Brief x A →
    Holds z k x y { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices } n c F A
end MoulinMajority.Counted.Combined
