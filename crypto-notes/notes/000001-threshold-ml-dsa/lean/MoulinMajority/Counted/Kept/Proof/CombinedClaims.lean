import MoulinMajority.Counted.Kept.Combined
import MoulinMajority.Counted.Proof.Combined.Claims
open MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery MoulinMajority.ManyKeys MoulinMajority.OnBytes MoulinMajority.Reduction
noncomputable section
set_option exponentiation.threshold 6000
namespace MoulinMajority.Counted.Kept.Combined
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority MoulinMajority.Counted.Combined
open Common (Layer Gains Nothing Sends)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.OnBytes (Play Aim front Fine)
open MoulinMajority.Counted (Caps Given)
open MoulinMajority.Counted.Cheaters (Prices searching Family under_of)
variable (c : ℕ → ℕ → ℕ)
def Kem : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∀ level, ∃ M, ∀ (z : ℕ → Search G) (y : Cheaters.Prices) (A : Combined.Adversary G),
  let E' := { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices }
  Combined.Brief x A → (Combined.Fast x y E' (c 0) A M (Hosts k → Bytes) (ManyKeys.Ask.Reply (ι := Hosts k)) Bool false ∧
      Linked x y E' (c 0) A M (Hosts k → Bytes) (ManyKeys.Ask.Reply (ι := Hosts k)) Bool false) ∧
    advantage k ((safe k false).run ((probed k level).run (front k n (Combined.combined z A)))) ≤
      ManyKeys.cca k.K (Hosts k) k.m (Combined.runs E' A M _ _ _)
def Key : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∀ κ < G.maxKeys, ∃ M, ∀ (z : ℕ → Search G) (y : Cheaters.Prices) (A : Combined.Adversary G),
  let E' := { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices }
  Combined.Brief x A → (Combined.Fast x y E' (c 1) A M (Mat × Vec 6 Fq) Nothing Bool false ∧ Linked x y E' (c 1) A M (Mat × Vec 6 Fq) Nothing Bool false) ∧
    Chain.mlwe ((toMLWE G.caps).run (Combined.inner z k n κ A)) ≤
      Chain.mlwe (Combined.runs E' A M _ _ _) + 4 * x.ε * Combined.spent x y (c 1) G
def Sis : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∀ κ < G.maxKeys, ∃ M, ∀ (z : ℕ → Search G) (y : Cheaters.Prices) (A : Combined.Adversary G),
  let E' := { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices }
  Combined.Brief x A → (Combined.Fast x y E' (c 2) A M (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true ∧
      Linked x y E' (c 2) A M (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true) ∧
    Shared.Gauss.selfTarget ((toSelfTarget G.caps).run (Combined.inner z k n κ A)) ≤
      Shared.Gauss.selfTarget (Combined.runs E' A M _ _ _) + 4 * x.ε * Combined.spent x y (c 2) G

theorem claims_of (kem : Kem c) (key : Key c) (sis : Sis c) : Claims c := by
  intro G k D x ok e s cap home t len caps n hn
  choose K hK using kem G k D x ok e s cap home t len caps n hn
  have : Nonempty _root_.Cost.Reduction := ⟨K 0⟩
  choose! M hM using key G k D x ok e s cap home t len caps n hn
  choose! S hS using sis G k D x ok e s cap home t len caps n hn
  refine ⟨⟨K, M, S⟩, fun z y A => ?_⟩
  intro E hA
  refine ⟨⟨fun l => (hK l z y A hA).1.1, fun κ h => ⟨(hM κ h z y A hA).1.1, (hS κ h z y A hA).1.1⟩, fun level => ?_⟩,
    fun l => (hK l z y A hA).1.2, fun κ h => ⟨(hM κ h z y A hA).1.2, (hS κ h z y A hA).1.2⟩⟩
  have pass {q d h : ℕ} (u : OnBytes.BoundAt k level n (Combined.combined z A) q d h) :
      Combined.BoundAt z k x y { searching z (Counted.library k D y.toPrices) y.ψ with toll := toll y.toPrices } n c ⟨K, M, S⟩ A level q d h := fun Y Z hZ hY =>
    u Y Z ((hK level z y A hA).2.trans hZ) fun κ h => (add_le_add (hM κ h z y A hA).2 (hS κ h z y A hA).2).trans
      (le_trans (le_of_eq (by ring)) (hY κ h))
  refine ⟨fun Q q d h cq eq hq hd hh => pass (Cheaters.under_of ok caps level n (gains hA.1 (eq ▸ Mix.claim _ _ _ _ _ Q q d h cq)) (sends hA.1)
      (fine_mixed (s := 0) hq hd hh (Nat.zero_le _)) fun s t l => ?_),
    fun h hh cq => pass (Cheaters.under_of ok caps level n (gains hA.1 ((Hop.tools.meets _ _ _ _ _).1 A h cq)) (sends hA.1)
      (fine_counted (s := 0) hh (Nat.zero_le _)) fun s t l => ?_)⟩
  · rw [mixed_under, mixed_under, add_assoc]; exact fine_mixed hq hd hh l
  · rw [counted_under, counted_under, add_assoc]; exact fine_counted hh l
end MoulinMajority.Counted.Kept.Combined
