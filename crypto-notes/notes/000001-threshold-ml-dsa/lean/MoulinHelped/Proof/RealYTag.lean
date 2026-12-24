import MoulinHelped.Model.Claims
import MoulinHelped.Proof.LinkMachActs
open MoulinHelped.Linking
noncomputable section
namespace MoulinHelped.ByteMove.YTag
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (k : Kit G) (g : Fix')

def echo (e : ℕ ⊕ Bytes) (y : List Bytes) : Stream := match e with
  | .inl c => g (.inr (.own (1, c, label "echo", encode y)))
  | .inr b => g (.inr (.pub (.prf b (label "echo") (encode y))))
def Same (σ σ' : Mach G) : Prop :=
  σ'.1.2.1.pairs = σ.1.2.1.pairs ∧ σ'.1.2.1.cts = σ.1.2.1.cts ∧ σ'.1.2.2 = σ.1.2.2 ∧ σ'.2.hit = σ.2.hit
theorem Same.refl (σ : Mach G) : Same σ σ := ⟨rfl, rfl, rfl, rfl⟩
theorem Same.trans {σ σ' σ'' : Mach G} (a : Same σ σ') (b : Same σ' σ'') : Same σ σ'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem tag_at (n : ℕ) (y : List Bytes) (h) (σ : Mach G) :
    At g (fun r => r.1 = (echo g (σ.1.2.1.pairs.getD n (.inr [])) y).read 0 32 ∧ Same σ r.2 ∧
      ∀ c, σ.1.2.1.pairs.getD n (.inr []) = .inl c → (c, encode y) ∈ r.2.1.2.1.tagged) (hostM k (.sec (.tag n y) h) σ) := by
  unfold hostM
  refine at_map ?_
  show At g _ ((safely (.tag n y)).serve (Linking.low k) σ.1)
  rw [safely, serve_one]
  unfold Linking.low
  refine at_map (at_cell g ?_)
  unfold noted
  refine at_map ?_
  dsimp only [keyAndGram, HiddenStore.answer]
  refine at_map ?_
  unfold HiddenStore.prfAt
  cases hE : σ.1.2.1.pairs.getD n (.inr []) with
  | inl c =>
    refine fun r m => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun c' e' => by cases e'; simp⟩
  | inr b =>
    refine fun r m => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun c' e' => by cases e'⟩

theorem check_at (n : ℕ) (y : List Bytes) (τ : Bytes) (h) (σ : Mach G) :
    At g (fun r => ((∀ c, σ.1.2.1.pairs.getD n (.inr []) = .inl c → (c, encode y) ∈ σ.1.2.1.tagged) →
      r.1 = decide (τ = (echo g (σ.1.2.1.pairs.getD n (.inr [])) y).read 0 32)) ∧ Same σ r.2)
      (hostM k (.sec (.check n y τ) h) σ) := by
  unfold hostM
  refine at_map ?_
  show At g _ ((safely (.check n y τ)).serve (Linking.low k) σ.1)
  rw [safely, serve_one]
  unfold Linking.low
  refine at_map (at_cell g ?_)
  unfold noted
  refine at_map ?_
  show At (onCells g) _ (HiddenStore.answer k σ.1.2.1 (.check n y τ))
  dsimp only [HiddenStore.answer]
  cases hE : σ.1.2.1.pairs.getD n (.inr []) with
  | inl c =>
    split_ifs with hc
    · obtain ⟨c', e', nm⟩ := hc
      cases e'
      exact at_pure ⟨fun t => absurd (t _ rfl) nm, ⟨rfl, rfl, rfl, rfl⟩⟩
    · refine at_map ?_
      unfold HiddenStore.prfAt
      refine fun r m => ?_
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
      exact ⟨fun _ => rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  | inr b =>
    rw [if_neg (by simp)]
    refine at_map ?_
    unfold HiddenStore.prfAt
    refine fun r m => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨fun _ => rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
end MoulinHelped.ByteMove.YTag
