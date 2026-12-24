import MoulinHelped.Counted.Forgery
import MoulinHelped.Counted.Proof.Programs.Claims
open Common Common.Hop Cost Shared.Gauss MoulinMajority.Reduction MoulinHelped.ManyKeys
noncomputable section
set_option exponentiation.threshold 6000
namespace MoulinHelped.Counted.Forgery
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
open Common (Layer Gains Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinHelped.Counted (Prices Caps Close Given lifted lifted_bounds heldAt chain_held chain_mono figure_mixed figure_counted)
variable {G : Setup} {α : Type}

namespace Laws
theorem profile : (plain (G := G) α).Profile Call.isOra ByteMove.isOra id := by
  intro z s h
  refine ⟨z.read.via fun y => call (Sum.inl y), rfl, fun n => ?_⟩
  cases z <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | simp [Call.isOra, Call.kind] at h
theorem gains {A : Adversary G α} {v : Gains} {M : ℕ} (s : Common.Sends Call.isOra A M) (h : v.Bounds Call.isOra A) :
    v.Bounds ByteMove.isOra ((plain α).run A) := by
  have o := (tools.owns _ _ _ _ _ _ _ _ (plain (G := G) α) Call.isOra (onBelow ByteMove.isOra) A M s).1 (fun _ => True) 0
    ⟨fun _ => trivial, fun z _ h _ => by
      cases z <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | simp [Call.isOra, Call.kind] at h, fun _ _ _ => trivial⟩
  simpa only [under_id] using
    (tools.passes _ _ _ _ _ _ _ _ (plain (G := G) α) _ _ _ profile).1 ⟨()⟩ A v 0 (by simpa using o) h
theorem sends {A : Adversary G α} {M : ℕ} (s : Common.Sends Call.isOra A M) : Common.Sends ByteMove.isOra ((plain α).run A) M :=
  (tools.passes _ _ _ _ _ _ _ _ (plain (G := G) α) _ _ _ profile).2.1 A M <|
    (tools.owns _ _ _ _ _ _ _ _ (plain (G := G) α) Call.isOra _ A M s).2.1 (fun _ m => m) M
    ⟨fun _ => le_rfl, fun z _ m h => by
      cases z <;> first | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩ | simp [Call.isOra, Call.kind] at h, fun _ _ _ => trivial⟩
theorem against {A : Adversary G α} {claim : Gains → Prop} (h : ∀ v : Gains, v.Bounds Call.isOra A → claim v) : Against A claim :=
  ⟨h, fun n c => h _ ((tools.meets _ _ _ _ _).1 A n c), fun Q n d e c a => h _ (a ▸ (tools.meets _ _ _ _ _).2 Q n d e c)⟩
theorem close_of {k : Kit G} {x : Caps} {last : α → State G → Box.X Bool} {v : Gains} {A : Adversary G α} {r r' z : ℝ}
    (h : Close' (k := k) last (lifted v) x.M ((plain α).run A) r) (hr : r ≤ r')
    (hz : advantage k ((safe k false).run ((above k last).run ((plain α).run A))) ≤ z) : Close k x v (win k last A) z r' :=
  le_trans h (add_le_add (Real.sqrt_le_sqrt (add_le_add (add_le_add hr (add_le_add le_rfl hz)) le_rfl)) le_rfl)
end Laws
open MoulinHelped.Counted.Forgery.Laws

variable (c : ℕ → ℕ → ℕ)
def Kem (α : Type) [Data α] (last : ∀ G : Setup, α → State G → Box.X Bool) : Prop := Given fun G k x E => ∃ M, ∀ y (A : Adversary G α),
  let E := { E y with toll := toll y }
  Brief x A → KemFast k x y E c A M ∧
    advantage k ((safe k false).run ((above k (last G)).run ((plain α).run A))) ≤ cca k E A M
def inner (k : Kit G) (κ : ℕ) (A : Adversary G Win) : MoulinMajority.Reduction.Inner :=
  (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) ((plain Win).run A))))
def Key : Prop := Given fun G k x E => ∀ κ < G.maxKeys, ∃ M, ∀ y (A : Adversary G Win), let E := { E y with toll := toll y }
  Brief x A → Fast x y E (c 1) A M (Mat × Vec 6 Fq) Nothing Bool false ∧
    Chain.mlwe ((toMLWE G.caps).run (inner k κ A)) ≤ Chain.mlwe (runs E A M _ _ _) + 4 * x.ε * spent x y (c 1) G
def Sis : Prop := Given fun G k x E => ∀ κ < G.maxKeys, ∃ M, ∀ y (A : Adversary G Win), let E := { E y with toll := toll y }
  Brief x A → Fast x y E (c 2) A M (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true ∧
    selfTarget ((toSelfTarget G.caps).run (inner k κ A)) ≤ selfTarget (runs E A M _ _ _) + 4 * x.ε * spent x y (c 2) G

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
  refine ⟨⟨K, W, M, S⟩, fun y => ⟨fun A hA => ?_, fun A hA => ⟨(hW y A hA).1, Forgery.Laws.against fun v hv =>
    le_trans (Real.sqrt_le_sqrt (more G k _ ok)) (close_of ((ManyKeys.security.1 G k Unit (last G) ok (bare G)).1 _ _ _
      (lifted_bounds (gains hA.1 hv)) (sends hA.1)) (ideal G _ ok.1) (hW y A hA).2)⟩⟩⟩
  have Y : ∀ κ < G.maxKeys, heldAt G ((simulator G).run (reduced (k := k) ((plain Win).run A))) κ ≤
      lattice x y { Counted.library k D y with toll := toll y } c ⟨K, W, M, S⟩ A κ := fun κ h => by
    have := add_le_add (hM κ h y A hA).2 (hS κ h y A hA).2
    refine le_trans this (le_of_eq ?_)
    simp only [lattice]; ring
  refine ⟨fun b => (hK b y A hA).1, fun κ h => ⟨(hM κ h y A hA).1, (hS κ h y A hA).1⟩, fun a a1 a2 => Forgery.Laws.against fun v hv => ?_,
    fun Q n d h q hQ hn hd hh nb R B N m b Y' Z' z l => ?_, fun q nb R B N m b Y' Z' z l => ?_⟩
  · have C := (ManyKeys.security.2.1 G k a ok a1 a2).1 _ _ _ (lifted_bounds (gains hA.1 hv)) (sends hA.1)
    have r := add_le_add (le_refl (checkError G)) (mul_le_mul_of_nonneg_left
      ((chain_held a ((((v.under (2 * ·) (2 ^ 3 * (x.M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (x.M + 2) + 2)))
        (32 * (2 ^ 30 * (x.M + 2) + 2)) _).trans_le (chain_mono a1 _ _ Y)) (Real.exp_pos _ : 0 < samplerFactor G).le)
    exact ⟨close_of C.1 r (hK true y A hA).2, close_of C.2 (add_le_add r le_rfl) (hK false y A hA).2⟩
  · exact figure_mixed ok (gains hA.1 (hQ ▸ MoulinMajority.Mix.claim _ _ _ _ _ Q n d h q)) hn hd hh nb R B N (sends hA.1) m b Y' Z'
      ((add_le_add le_rfl (hK b y A hA).2).trans z) fun κ h => (Y κ h).trans (l κ h)
  · exact figure_counted ok (gains hA.1 ((tools.meets _ _ _ _ _).1 A _ q)) nb R B N (sends hA.1) m b Y' Z'
      ((add_le_add le_rfl (hK b y A hA).2).trans z) fun κ h => (Y κ h).trans (l κ h)
end MoulinHelped.Counted.Forgery
