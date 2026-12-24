import Spec.Cover
import Spec.Dspr
import Spec.DsprForms
import Spec.ManyKeys
import Spec.Sharing
import Spec.Shrincs.Reference
/-!
# The claims

Each claim is a proposition here and a theorem of the same name in `Solution.lean`.
-/
open Sylvanite
namespace Upgrade.Challenge

/-! ## Appendix A: the cover condition -/

section
open Cover

/-- With `Δ - 1` blocks' notice from the announcement `a`, disabling costs the party nothing,
if it alone can make the ECC witnesses and nodes shield PQC spends. -/
def cover_notice : Prop :=
  ∀ (P : Protocol) (x Δ a : ℕ) (d : Disabling), Covered P → Ordered P → Guarantees P x Δ Δ →
    a ≤ d.c → a + Δ ≤ d.c + 1 → ¬ d.replace → Alone P (¬ P.pqc ·) → d.Shields a → Safe P x d Δ a

/-- Without notice, an allowance of `2Δ - 1` blocks suffices, if nodes evict ECC spends at the cutoff. -/
def cover_no_notice : Prop :=
  ∀ (P : Protocol) (x Δ D : ℕ) (d : Disabling), Covered P → Ordered P → Guarantees P x Δ D →
    2 * Δ ≤ D + 1 → d.lag = 0 → ¬ d.replace → Safe P x d Δ d.c

/-- If nodes let a PQC witness replace an ECC one, `n` blocks' notice and an allowance of `Δ + k` suffice
for `n + k ≥ Δ - 1`, if the party alone can make the PQC witnesses and nodes shield PQC spends. -/
def cover_replacement : Prop :=
  ∀ (P : Protocol) (x Δ a n k : ℕ) (d : Disabling), Covered P → Ordered P → Guarantees P x Δ (Δ + k) →
    d.c = a + n → Δ ≤ n + k + 1 → d.replace → Alone P P.pqc → d.Shields a → Safe P x d Δ a

/-- The second part of the cover condition holds for a run whose backup witnesses are discreet. -/
def cover_second_part : Prop :=
  ∀ (P : Protocol) (r : Run P), Able P → r.Legal → Discreet P r →
    ∃ r' : Run P, r'.Legal ∧ r'.Unswitched ∧ r'.outline = r.outline

end


/-! ## Appendix F: the sharing rule -/

section
open Sharing

/-- A check passes on a description that was not supplied with at most the probability of a forgery plus that of a collision.
The forger and the collision finder make at most the attacker's calls, with one request to a key for each of its requests. -/
def sharing_authorizes : Prop :=
  ∀ (sha : Bytes → Digest) (verify : Key → Digest → Bytes → Prop) (Q : Type) (R : Q → Type) (W : World Q R) (A : Attacker Q R),
    unauthorized W (fun K r => r.message sha K) (Check.Passes sha verify) A ≤
      forgery verify W (forger sha A) + collides sha W (finder sha A) ∧
    ∀ (w : Q ⊕ Key → ℕ) (n : ℕ), A.Cost (fun c => w (c.map id (·.1))) n →
      (forger sha A).Cost (fun c => w (c.map id (·.1))) n ∧ (finder sha A).Cost (fun c => w (c.map id (·.1))) n

/-- Under the three conditions, other witnesses that pass the same checks are the signers' own, or one of their signatures
was not issued, or two of the hashed strings collide. -/
def sharing_malleability : Prop :=
  ∀ (sha : Bytes → Digest) (verify : Key → Digest → Bytes → Prop) (E : Curve) (sites : List (Site E)) (tx tx' : Tx)
    (read read' : Site E → Reading) (I : Issued E),
    Signed sha verify sites tx read I → Once I → Used sites tx read I → Single sites tx read →
    Separated sha sites tx read I → Variant sites tx tx' → (∀ s ∈ sites, s.Passes sha verify tx' (read' s)) →
    tx' = tx ∨ (∃ s ∈ sites, ¬ s.Genuine sha I (read' s)) ∨
      ∃ x y, collision sha (allHashed sha sites read read' I) = some (x, y) ∧ x ≠ y ∧ sha x = sha y

end


/-! ## Appendix G: many keys -/

/-- With `q` classical queries, those that verify the forgery included, the attacker wins with probability at most
`q (σ + ε)` and the probability that a signer abandons its search. -/
def many_keys : Prop :=
  ∀ (V U : Type) [Fintype V] [Inhabited V] [Finite U] (K : U → ManyKeys.Key V) [∀ u, Nonempty (K u).Draw]
    (A : ManyKeys.Attacker K) (q : ℕ),
    (∀ u, Fintype.card V ≤ Fintype.card (K u).RF ∧ Fintype.card V ≤ Fintype.card (K u).DF) →
    (ManyKeys.play A).Cost ManyKeys.cost q →
    Pr (ManyKeys.game A) ManyKeys.Wins ≤
      q * (ManyKeys.sigma K + ManyKeys.eps K) + Pr (ManyKeys.game A) ManyKeys.Abandons

/-- With `q` quantum queries, the first term is `4 q² (√σ + 1 / √|V| + √ε)²`, for hashes with values in `V`. -/
def many_keys_quantum : Prop :=
  ∀ (V U : Type) [Fintype V] [Inhabited V] [Finite U] (K : U → ManyKeys.Key V) [∀ u, Nonempty (K u).Draw]
    (G : Quantum.Reg (ManyKeys.Input K)) (A : ManyKeys.QProg K G (ManyKeys.Forgery K)) (q : ℕ),
    (∀ u, Fintype.card V ≤ Fintype.card (K u).RL ∧ Fintype.card V ≤ Fintype.card (K u).RF ∧
      Fintype.card V ≤ Fintype.card (K u).DF) →
    (ManyKeys.qplay A).Cost (Quantum.weight 1 ManyKeys.cost) q →
    Pr (ManyKeys.game A.den) ManyKeys.Wins ≤
      4 * q ^ 2 * (ManyKeys.sigma K ^ (1 / 2 : ℝ) + (Fintype.card V : ENNReal)⁻¹ ^ (1 / 2 : ℝ) +
        ManyKeys.eps K ^ (1 / 2 : ℝ)) ^ 2 + Pr (ManyKeys.game A.den) ManyKeys.Abandons

/-- For SHRINCS keys with any stateful trees and the limit `2^40`, `ε` lies between `2^-127` and `2^-127 + U / 2^161`,
where `U` is the number of keys. -/
def shrincs_eps : Prop :=
  ∀ (n : ℕ) (U : Type) [Finite U] (tree : U → Fin 256 → Fin (2 ^ 64) → Shrincs.Place),
    2⁻¹ ^ 127 ≤ ManyKeys.eps (fun u => Shrincs.shrincs n (tree u)) ∧
    ManyKeys.eps (fun u => Shrincs.shrincs n (tree u)) ≤ 2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161

/-- The attacker on such keys wins with probability at most `q (2^-127 + U / 2^161)`. -/
def shrincs_many_keys : Prop :=
  ∀ (n : ℕ) (U : Type) [Finite U] (tree : U → Fin 256 → Fin (2 ^ 64) → Shrincs.Place)
    (A : ManyKeys.Attacker fun u => Shrincs.shrincs n (tree u)) (q : ℕ), (ManyKeys.play A).Cost ManyKeys.cost q →
    Pr (ManyKeys.game A) ManyKeys.Wins ≤ q * (2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161)

/-- With quantum queries, the bound is `4 q² (2^-64 + √(2^-127 + U / 2^161))²`. -/
def shrincs_many_keys_quantum : Prop :=
  ∀ (n : ℕ) (U : Type) [Finite U] (tree : U → Fin 256 → Fin (2 ^ 64) → Shrincs.Place)
    (G : Quantum.Reg (ManyKeys.Input fun u => Shrincs.shrincs n (tree u)))
    (A : ManyKeys.QProg _ G (ManyKeys.Forgery fun u => Shrincs.shrincs n (tree u))) (q : ℕ),
    (ManyKeys.qplay A).Cost (Quantum.weight 1 ManyKeys.cost) q →
    Pr (ManyKeys.game A.den) ManyKeys.Wins ≤
      4 * q ^ 2 * (2⁻¹ ^ 64 + (2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161) ^ (1 / 2 : ℝ)) ^ 2

section
open ManyKeys Shrincs Reference

/-- Distinct tweaks have distinct addresses. -/
def shrincs_addresses : Prop := Function.Injective Tw.address

/-- The verifier on bytes accepts exactly the encodings of the signatures that the family's verifier accepts,
and no two accepted signatures have one encoding. -/
def shrincs_verifier : Prop :=
  ∀ (n tries : ℕ) (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (pk : Word × Word) (m : Msg n),
    (∀ b, shrincsVerify H m b pk = true ↔ ∃ σ, encode σ = b ∧ (Scheme.verify pk m σ).eval H = PMF.pure true) ∧
    ∀ σ σ', (Scheme.verify pk m σ).eval H = PMF.pure true → (Scheme.verify pk m σ').eval H = PMF.pure true →
      encode σ = encode σ' → σ = σ'

/-- The game's keys and signatures are those of the signer on bytes. -/
def shrincs_signer : Prop :=
  ∀ (n : ℕ) (tree : Fin 256 → Fin (2 ^ 64) → Place) (w : (shrincs n tree).World) (s : (shrincs n tree).Past) (m : Msg n),
    Key.answer w s .pub = shrincsKeygen w.H (w.seed .skSeed) (w.seed .skPrf) tree ∧
    (Key.count s < 2 ^ 40 → (Key.answer w s (.signL m)).1.map encode =
      some (signStateless w.H (w.seed .skSeed) (w.seed .skPrf) tree m)) ∧
    ∀ p, (shrincs n tree).Live (.inr p) → ¬ Key.Used s p → (Key.answer w s (.signF p m)).map encode =
      signStateful w.H (w.seed .skSeed) (w.seed .skPrf) tree p m

end

/-! ## Appendix H: decisional second-preimage resistance -/

section
open Dspr Fintype

/-- With `q` classical queries, `R - W ≤ (q + 1) / N`, and `R ≤ W` if `q + 1 ≤ 0.3 N`. -/
def dspr_classical : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (A : Attacker S T M Y) (q : ℕ),
    card Y ≤ D.card → A.Cost cost q →
    right D A - wrong D A ≤ (q + 1) / card Y ∧ ((q + 1 : ℝ) ≤ 0.3 * card Y → right D A ≤ wrong D A)

/-- With `q` quantum queries, `R - W ≤ 32 q² / N`. -/
def dspr_quantum : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (G : Quantum.Reg (S × T × M)) (A : QAttacker S T M Y G) (q : ℕ),
    32 ≤ card Y → card Y ≤ card S → card Y ≤ D.card → A.Cost (Quantum.weight 1 cost) q →
    right D A.den - wrong D A.den ≤ 32 * q ^ 2 / card Y

/-- Kudinov's advantage is `max(0, R - W)`. -/
def dspr_bit_form : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (B : Namer S T M Y),
    advantage D B = max 0 (right D B.claims - wrong D B.claims)

/-- The classical half of the conjectured row of Kudinov's Table 6. -/
def dspr_row_classical : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (B : Namer S T M Y) (q : ℕ),
    card Y ≤ D.card → B.Cost cost q → advantage D B ≤ (2 * q + 1) / card Y

/-- The quantum half of that row. -/
def dspr_row_quantum : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (G : Quantum.Reg (S × T × M)) (B : QNamer S T M Y G) (q : ℕ),
    card Y ≤ card S → card Y ≤ D.card → B.Cost (Quantum.weight 1 cost) q →
    advantage D B.den ≤ 32 * (q + 1) ^ 2 / card Y

/-- The classical bounds for DM-DSPR. -/
def dspr_keys_classical : Prop :=
  ∀ (K M Y : Type) [Fintype K] [Fintype M] [Fintype Y] [Nonempty M] [Nonempty Y] (A : Keys.Attacker K M Y) (q : ℕ),
    card Y ≤ card M → A.Cost Keys.cost q →
    Keys.right A - Keys.wrong A ≤ (q + 1) / card Y ∧ ((q + 1 : ℝ) ≤ 0.3 * card Y → Keys.right A ≤ Keys.wrong A)

/-- The quantum bound for DM-DSPR. -/
def dspr_keys_quantum : Prop :=
  ∀ (K M Y : Type) [Fintype K] [Fintype M] [Fintype Y] [Nonempty M] [Nonempty Y]
    (G : Quantum.Reg (K × M)) (A : Keys.QAttacker K M Y G) (q : ℕ),
    32 ≤ card Y → card Y ≤ card M → A.Cost (Quantum.weight 1 Keys.cost) q →
    Keys.right A.den - Keys.wrong A.den ≤ 16 * q ^ 2 / card Y

end

end Upgrade.Challenge
