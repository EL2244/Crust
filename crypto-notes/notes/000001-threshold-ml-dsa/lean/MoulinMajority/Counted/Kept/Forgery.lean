import MoulinMajority.Counted.Kept.Chain
/-! # Majority Moulin: unforgeability and key consistency against adversaries that keep states of a sponge

The claims are those of Counted/Forgery, and each reduction is also Linked: one form of its state serves Kept, Wired
and the chains. The codes of the chains count in the length. A reduction pays takes twice for each block that the
adversary takes in, ends twice for each query with a whole block and each pick of a polynomial, and units twice for
each other query. Each table that oracle 17 reads has a second copy, keyed by digests, so the upkeep counts g / 1,088
+ 6 times. The rows on upkeep take this factor as given, and Lemma 3 of proofs/counted-premises.md derives it under premise (P5) there.

The six duties of Cost.Statement.KeptBlocks are met. Wired holds at the same form and state, the strings are those of
the query, the carry has at most 1,200 wires, a lane pays g + 1,600, the codes count in c 0 and come before the state,
and the tables are all true ones. The same reductions are Fast, so ans has a value (Cost.Kept.Valued). Kept/Controls
has the controls.

The premise that the adversary pays each block at each query goes. These premises come.
- The adversary pays g to take in a whole block of 136 bytes, and g max 1 p to end a query on kept blocks. The kind,
the count of kept blocks, the lengths and the part that is read are classical. Where one permutation serves several
events, or a kept state several kinds of query, the reduction's prices add up.
- H is SHAKE256, G is cSHAKE256 with the label as its customization string, Prf is KMACXOF256, and Hash is SHA3-512.
So the label comes first, then the key, each filled up to whole blocks. An end of Hash may cost one step more.
- The adversary may pick one of its kept states by an index in wires, among states of one kind, count and lengths. It
picks 1,600 wires, and the reduction at most 6,064.
- Private keys are laid one to one, blocks first, so that a private lane holds the private sponge's state after its
bits.
- Digests are values of a private random function at points of their own, which no reply shows. Ends read by digests, and this changes the chance of each event
  by under 2^-163 over 2^180 queries in superposition, for an upkeep under 2^125 bits as in the rows of numbers (proofs/counted-premises.md, Lemma 8, under
  premise (P5) there).
  No term of the bound holds this change.
- Kept wires cost memory alone, which no claim counts. A matrix is 30 sponges, and the adversary pays for one of them
at least. -/
open Cost Cost.Kept MoulinMajority.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit MoulinMajority.Counted.Forgery
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.Counted (Prices Caps Family room Given)
variable {G : Setup} {α : Type} (k : Kit G) (x : Caps) (y : Prices) (E : Library)

/-- The key, the label and the last string of a query. -/
def strings (z : Call G) : ℕ × ℕ × ℕ := let v := (code z).snd
  match z.kind with | 3 => (0, v.fst.nat, v.snd.nat) | 4 => (v.fst.nat, v.snd.fst.nat, v.snd.snd.nat) | _ => (0, 0, v.nat)
section
variable (c : ℕ → ℕ)
/-- The units of a step at kind j. -/
def takes (g j : ℕ) : ℕ := c (128 + 2 * j) + c (129 + 2 * j) * (g + 1600)
/-- The units for the end of a query of kind j with last parts of k bits and strings of ℓ, of whose answer p permutations
are read: control, reads by keys, calls, a read by a digest up to c 8 bits, and the parts after the first. -/
def ends (a g j k ℓ p : ℕ) : ℕ := let c (i : ℕ) := c (144 + 16 * j + i)
  c 0 + c 1 * k + c 2 * ℓ.size + (c 3 + c 4 * a) * a + (if 2 < j ∧ 9 < p then 2 else 1) * (c 5 * g + c 6 * g * ((k + c 7) / 1088)) +
    (if k ≤ c 8 then (c 9 + c 10 * a) * a + c 11 * g else 0) + (c 12 + c 13 * a + c 14 * g) * (p - 1)
/-- The length of the chains. -/
def text (C : ℕ → Chain) : ℕ := ∑ j ∈ range 5, ((C j).step.size + (C j).fin.size + (C j).tab.size)
/-- The chain C j serves the queries of kind j, whose codes f gives, at addresses that reach the room. -/
def Links {Q' : Type} [Data Q'] (R' : Q' → Type) [∀ z, Data (R' z)] (below : Bool) (f : Call G → Val) (C : ℕ → Chain)
    (M : Reduction) (φ : Shape) (s : Val) : Prop := ∀ j < 5, ∀ a ≥ (room x c).size, ∀ g,
  let X := {u | ∃ z : Call G, z.kind = j ∧ u = (f z, strings z)}; let w := Truly E R' (2 ^ 14)
  if j = 1 then Picked below a g E (C j) w M φ X (fun d => ends c a g j 257 257 (Kept.perms d)) s
  else Chained below a g E (C j) w M φ X (takes c g j) (fun k ℓ d => ends c a g j k ℓ (Forgery.perms j d)) s
/-- Costs, Kept and Wired as in Costed, with the chains. -/
def Linked [Data α] (A : Forgery.Adversary G α) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Data I'] [Data Q']
    [∀ z, Data (R' z)] [Data α'] (below : Bool) : Prop :=
  ∃ (φ : Shape) (Φ : Val → ℕ) (C : ℕ → Chain), M.size + 16 * φ.text + text C ≤ c 0 ∧
  M.Costs I' α' R' E Call.isOra (2 ^ 14) (c 1 + c 2 * G.n) A (2 ^ 20 + 2 ^ 16 * G.n) (spent x y c G) fun s =>
    Kept (G := G) x E c R' M φ Φ s ∧ Links (G := G) x E c R' below code C M φ s ∧ ∀ j < 5, ∀ a ≥ (room x c).size, ∀ g u v w,
      Wired (lends below) a g M φ (site j u v w) (fun d => units c a g j (u + v + w) (Forgery.perms j d)) s
end
variable (c : ℕ → ℕ → ℕ)
/-- Linked, for a reduction to ML-KEM. -/
def KemLinked [Data α] (A : Forgery.Adversary G α) (M : Reduction) : Prop :=
  Linked x y E (c 0) A M (Hosts k → Bytes) (Ask.Reply (ι := Hosts k)) Bool false
/-- One family of programs serves all prices and adversaries, and is linked. -/
def Claims : Prop := Given fun G k x E => ∃ F : Family, ∀ y, let E := { E y with toll := toll y }
  (∀ A, Forgery.Brief x A → Forging k x y E c F A ∧ (∀ b, KemLinked k x y E c A (F.kem b)) ∧ ∀ κ < G.maxKeys,
    Linked x y E (c 1) A (F.mlwe κ) (Mat × Vec 6 Fq) Nothing Bool false ∧
    Linked x y E (c 2) A (F.sis κ) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true) ∧
  ∀ A, Forgery.Brief x A → Consistent k x y E c F A ∧ KemLinked k x y E c A F.consistent
end MoulinMajority.Counted.Kept
