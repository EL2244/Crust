import MoulinHelped.Counted.Kept.Forgery
import MoulinHelped.Counted.Proof.Forgery.Claims
open Cost Shared.Gauss MoulinMajority.Reduction MoulinHelped.Counted.Forgery MoulinHelped.Counted.Forgery.Laws MoulinHelped.ManyKeys
noncomputable section
set_option exponentiation.threshold 6000
namespace MoulinHelped.Counted.Kept
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Counted.Forgery MoulinHelped.Counted.Forgery.Laws
open Common (Layer Gains Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinHelped.Counted (Prices Caps Close Given lifted lifted_bounds heldAt chain_held chain_mono figure_mixed figure_counted)
variable {G : Setup} {α : Type}

variable (c : ℕ → ℕ → ℕ)
def Kem (α : Type) [Data α] (last : ∀ G : Setup, α → State G → Box.X Bool) : Prop := Given fun G k x E => ∃ M, ∀ y (A : Forgery.Adversary G α),
  let E := { E y with toll := toll y }
  Forgery.Brief x A → (KemFast k x y E c A M ∧ KemLinked k x y E c A M) ∧
    advantage k ((safe k false).run ((above k (last G)).run ((Forgery.plain α).run A))) ≤ Forgery.cca k E A M
def Key : Prop := Given fun G k x E => ∀ κ < G.maxKeys, ∃ M, ∀ y (A : Forgery.Adversary G Win), let E := { E y with toll := toll y }
  Forgery.Brief x A → (Fast x y E (c 1) A M (Mat × Vec 6 Fq) Nothing Bool false ∧ Linked x y E (c 1) A M (Mat × Vec 6 Fq) Nothing Bool false) ∧
    Chain.mlwe ((toMLWE G.caps).run (Forgery.inner k κ A)) ≤ Chain.mlwe (runs E A M _ _ _) + 4 * x.ε * spent x y (c 1) G
def Sis : Prop := Given fun G k x E => ∀ κ < G.maxKeys, ∃ M, ∀ y (A : Forgery.Adversary G Win), let E := { E y with toll := toll y }
  Forgery.Brief x A → (Fast x y E (c 2) A M (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true ∧
      Linked x y E (c 2) A M (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true) ∧
    selfTarget ((toSelfTarget G.caps).run (Forgery.inner k κ A)) ≤ selfTarget (runs E A M _ _ _) + 4 * x.ε * spent x y (c 2) G

theorem claims_by (kem : ∀ b, Kem c Win fun _ => adversaryWins b) (last : ∀ G : Setup, Unit → State G → Box.X Bool) (whole : Kem c Unit last)
    (more : ∀ G (k : Kit G) A, k.Ok → (onBytes k inconsistent).chance A ≤ (onBytes k (last G)).chance A)
    (ideal : ∀ G A, G.Ok → (game (last G)).chance A ≤ checkError G + G.maxKeys / 2 ^ 146) (key : Key c) (sis : Sis c)
    (bare : ∀ G, Unpadded (last G) := by exact fun _ _ _ _ => rfl) : Claims c := by
  intro G k D x ok e s cap home t len
  choose K hK using fun b => kem b G k D x ok e s cap home t len
  obtain ⟨W, hW⟩ := whole G k D x ok e s cap home t len
  have : Nonempty Reduction := ⟨W⟩
  choose! M hM using key G k D x ok e s cap home t len
  choose! S hS using sis G k D x ok e s cap home t len
  refine ⟨⟨K, W, M, S⟩, fun y => ⟨fun A hA => ⟨?_, fun b => (hK b y A hA).1.2, fun κ h => ⟨(hM κ h y A hA).1.2, (hS κ h y A hA).1.2⟩⟩,
    fun A hA => ⟨⟨(hW y A hA).1.1, Laws.against fun v hv =>
    le_trans (Real.sqrt_le_sqrt (more G k _ ok)) (close_of ((ManyKeys.security.1 G k Unit (last G) ok (bare G)).1 _ _ _
      (lifted_bounds (gains hA.1 hv)) (sends hA.1)) (ideal G _ ok.1) (hW y A hA).2)⟩, (hW y A hA).1.2⟩⟩⟩
  have Y : ∀ κ < G.maxKeys, heldAt G ((simulator G).run (reduced (k := k) ((Forgery.plain Win).run A))) κ ≤
      lattice x y { Counted.library k D y with toll := toll y } c ⟨K, W, M, S⟩ A κ := fun κ h => by
    have := add_le_add (hM κ h y A hA).2 (hS κ h y A hA).2
    refine le_trans this (le_of_eq ?_)
    simp only [lattice]; ring
  refine ⟨fun b => (hK b y A hA).1.1, fun κ h => ⟨(hM κ h y A hA).1.1, (hS κ h y A hA).1.1⟩, fun a a1 a2 => Laws.against fun v hv => ?_,
    fun Q n d h q hQ hn hd hh nb R B N m b Y' Z' z l => ?_, fun q nb R B N m b Y' Z' z l => ?_⟩
  · have C := (ManyKeys.security.2.1 G k a ok a1 a2).1 _ _ _ (lifted_bounds (gains hA.1 hv)) (sends hA.1)
    have r := add_le_add (le_refl (checkError G)) (mul_le_mul_of_nonneg_left
      ((chain_held a ((((v.under (2 * ·) (2 ^ 3 * (x.M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (x.M + 2) + 2)))
        (32 * (2 ^ 30 * (x.M + 2) + 2)) _).trans_le (chain_mono a1 _ _ Y)) (Real.exp_pos _ : 0 < samplerFactor G).le)
    exact ⟨close_of C.1 r (hK true y A hA).2, close_of C.2 (add_le_add r le_rfl) (hK false y A hA).2⟩
  · exact figure_mixed ok (gains hA.1 (hQ ▸ MoulinMajority.Mix.claim _ _ _ _ _ Q n d h q)) hn hd hh nb R B N (sends hA.1) m b Y' Z'
      ((add_le_add le_rfl (hK b y A hA).2).trans z) fun κ h => (Y κ h).trans (l κ h)
  · exact figure_counted ok (gains hA.1 ((Hop.tools.meets _ _ _ _ _).1 A _ q)) nb R B N (sends hA.1) m b Y' Z'
      ((add_le_add le_rfl (hK b y A hA).2).trans z) fun κ h => (Y κ h).trans (l κ h)
end MoulinHelped.Counted.Kept
