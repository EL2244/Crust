import Glaze.Game.Quantum.Proof.OnNetwork.Lifted
import Glaze.Game.Quantum.Proof.Joined.Calls
/-! # The join on the engine's network: the classical calls of the engine's solvers -/
noncomputable section
namespace Glaze.Game.Quantum.Netting
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum OnEngine Joining
open Moulin.Engine (Setup Face After Crs Top Mid Mode inTop trapdoor)
open MoulinUnaided.Joined (Cnt cnt_mode cnt_real cnt_trapdoor ofCoins_bind')
open Sess (Costs Pays)
open Sessions (Paid.Flat Paid.Fund Paid.price Paid.Solvent)
open Sessions.Paid (pays_add)

section
variable {G : Setup} {F : Face G} {α : Type} {c : F.Q → ℕ} (ρ : Moulin.Engine.Rules G) (box : ∀ v x, Cnt (costly c) (inTop F (F.box v x)) 0)
theorem light_real (s) : Light c (Moulin.Engine.real ρ s) := fun w i a v => cnt_real (fun _ _ => rfl) ρ _ w i a v
include box
theorem light_hybrid (s π i own back) : Light c (Moulin.Engine.hybrid ρ s π i own back) := fun w j a v => by
  show Cnt _ ((if _ then _ else _ : F.W → _) v) 0
  split
  · unfold Moulin.Engine.World.finalCall
    split
    · split
      exacts [box _ _, trivial]
    · trivial
  · exact light_real ρ s w j a v
theorem costs_answer (s) {μ : Mode F} (l : Light c μ) (x w) : Costs (topCost c) (ofCoins (Moulin.Engine.answer ρ s μ x w)) (netCost c x) := by
  have mode (x : Moulin.Engine.Move F) (hx : ∀ y, x ≠ .base y) := costs_top
    (cnt_mode (e := costly c) (fun _ _ => rfl) (fun _ _ => box _ _) ρ s l x (fun y h => absurd h (hx y)) w)
  cases x
  case base y => simp only [Moulin.Engine.answer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  all_goals exact mode _ nofun
variable {K : After F α} {T : K.σ → ℕ → Prop} {a : ℕ} (u : Backed K c T a)
include u
attribute [local irreducible] trapdoor Moulin.Engine.answer Light in
theorem fund_under {ι β : Type} (pre : ι → Moulin.Engine.M β) {post : β → Mid F (Crs G × Mode F)} (accept)
    (hp : ∀ b, ∃ f : Moulin.Engine.Trapdoor G → Crs G × Mode F, post b = (trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Light c (f π).2) :
    Paid.Fund (K.under ρ pre post accept) (fun _ => 1) 1 (netCost c) (fun s m => Light c s.1.2 ∧ T s.2.2 m) a := by
  have low {γ : Type} {p : Prog K.Z K.V γ} {n} {P : γ → ℕ → Prop} (up : ∀ a m m', P a m → m ≤ m' → P a m') (h : Pays (fun _ => 1) p n P) :
      Pays (Paid.price (fun _ => 1) 1) (lower p) n P := pays_by (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) up h le_rfl
  have up := u.around.up
  refine ⟨fun i => low (fun y _ _ t le => ⟨t.1, up _ _ _ t.2 le⟩) ?_, ⟨fun s _ _ t le => ⟨t.1, up _ _ _ t.2 le⟩, fun x s m t =>
    low (fun y _ _ t le => ⟨t.1, up _ _ _ t.2 le⟩) (Pays.map ((u.around.serve (costs_answer ρ box _ t.1 x _) t.2).imp fun _ _ e => ⟨t.1, e⟩))⟩,
    fun f s m t => (low (P := fun _ _ => True) (fun _ _ _ _ _ => trivial)
      ((Pays.of_costs (b := 0) (Costs.map (u.last f _ m t.2)) le_rfl).imp fun _ _ _ => trivial)).costs⟩
  refine Pays.free_bind ((Costs.free _).via fun | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) fun b m le => ?_
  have := pays_add u.first (m - a)
  rw [Nat.add_sub_cancel' le] at this
  refine this.bind ?_
  rintro y _ ⟨m', t, rfl⟩
  obtain ⟨f, e, hf⟩ := hp b
  rw [e]
  erw [ofCoins_bind', serve_seq, LawfulMonad.bind_assoc]
  have := u.around.serve (costs_top (cnt_trapdoor (e := costly c) fun _ _ => rfl)) (up _ _ _ t (Nat.le_add_right _ (m - a)))
  rw [Nat.zero_add] at this
  exact this.bind fun r _ t => ⟨hf _, t⟩
end

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R b a : ℕ} {J : Config P.scheme → ℕ → Prop}
  {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Netted C R M V} {q d h l r : ℕ} (u : 𝒜.Counts q d h l) (t : Thrifty M C R b a J)
include u t
attribute [local irreducible] unfolded Law.Calls Sess.Costs trapdoor Light in
theorem spends_under {ι β : Type} (pre : ι → Moulin.Engine.M β) {post} (accept) (hp : ∀ y, ∃ f : Moulin.Engine.Trapdoor _ → Crs _ × Mode _,
      post y = (trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Light (F := (rest C R M).face) (callCost b) (f π).2) :
    (𝒜.through ((holding' ν).comp (((draw (C := C) (R := R) (M := M)).after layout).under (rules r) pre post accept))).Caps (fun _ => true) 1 q d
      (a + (h + b * l)) := by
  rw [← all_true]
  refine through_caps (pointwise_held ν (profile_under pre post accept) le_rfl) u.1 fun j => Costs.calls ?_
  have := costs_unfolded ((flat_holding ν _ 1).comp (fund_under (rules r) box_free (backed t).2 pre accept hp))
    (fun i => costs_of_counts (b := b) (u.1.2 i).skel (u.2 i) fun x => by
      rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> first | exact Nat.zero_le _ | exact le_rfl | exact (by simp : b ≤ 0 + b * 1)) j
  rw [Nat.zero_add] at this
  exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
attribute [local irreducible] trapdoor Light Attacker.Caps in
theorem each_spends : EachNetSolver C R M r fun L => (𝒜.through ((holding' ν).comp L)).Caps (fun _ => true) 1 q d (a + (h + b * l)) := by
  have solving {ι : Type} (i back) (pre : ι → _) : (𝒜.through ((holding' ν).comp
      (((draw (C := C) (R := R) (M := M)).after layout).solving (rules r) i back pre))).Caps (fun _ => true) 1 q d (a + (h + b * l)) :=
    spends_under ν u t pre (i ∈ ·.passed) fun _ => ⟨_, rfl, fun _ => light_hybrid _ box_free ..⟩
  exact ⟨fun _ => spends_under ν u t _ _ fun _ => ⟨_, rfl, fun _ => light_real ..⟩,
    fun i back => ⟨solving i back _, fun _ => solving i back _, solving i back _, solving i back _⟩⟩
omit u t
theorem calls_of (hF : Frugal) : NetCalls := by
  intro Γ P oneKey k C R n Qr r U j Z V _ ν 𝒜 q d h l _ u row cap
  obtain ⟨J, t⟩ := hF Γ P.draws oneKey k C R n Qr row cap
  rw [show h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (2 * l + 1) + 2 ^ 17 * n.Qa = k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 + 2 ^ 17 * n.Qa + (h + 2 ^ 22 * (2 * l)) by ring]
  exact each_spends ν u t
end Glaze.Game.Quantum.Netting
