import Refine.MoulinSealedBound.Proof.Transfer
import Refine.MoulinSealedBound.Proof.Loads
/-! # The bounds on the code, from the bounds on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
variable {N : Setting G V}

theorem Suits.apart (h : Suits N) : N.Apart := fun i hi j hj e => by
  have at' {k} (hk : k ∈ G.members N.home) : G.point k - 1 ∈ List.range #(G.members N.home) ∧ 1 ≤ G.point k := by
    have := mem_Icc.1 (h.laid.dense N.home ▸ mem_image_of_mem G.point hk)
    exact ⟨List.mem_range.2 (by omega), this.1⟩
  have := List.inj_on_of_nodup_map h.formed.2.2 (at' hi).1 (at' hj).1 e
  exact (h.laid.ok.2 N.home).1.injOn hi hj (by have := (at' hi).2; have := (at' hj).2; omega)
theorem passed_calls (o : Threshold.Move (onBytes N) → Bool) (o' : Call G V → Bool) (h₁ : ∀ z, o (.oracle (.inl z)) = o' (.ora z))
    (h₂ : ∀ f, o (.oracle (.inr (.inl f))) = o' (.fn f)) (h₃ : ∀ i run x, o (.step i run x) = o' (.step i run x))
    (p : Prog (Call G V) Call.Reply α) : ∀ n, Law.Calls o' p n → Law.Calls o (p.via (passed N)) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n u b m => ih b n (u b m)
  | ask x k ih =>
    intro n u
    cases x with
    | ora z => exact ⟨h₁ z ▸ u.1, fun r => h₁ z ▸ ih r _ (u.2 r)⟩
    | fn f => exact ⟨h₂ f ▸ u.1, fun r => h₂ f ▸ ih r _ (u.2 r)⟩
    | step i run x =>
      by_cases c : Short x
      · simp only [Prog.via, passed, if_pos c]; exact ⟨h₃ i run x ▸ u.1, fun r => h₃ i run x ▸ ih _ _ (u.2 _)⟩
      · simp only [Prog.via, passed, if_neg c]; exact Law.calls_mono (ih _ _ (u.2 none)) (Nat.sub_le ..)
theorem lifted_calls {A : Adversary G V α} {n} (h : ∀ i, Law.Calls Call.isOra (A i) n) (i) : Law.Calls Threshold.Move.isOracle (lifted N A i) n := by
  rw [lifted_eq]; exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) _ _ (h _)
theorem lifted_sends {A : Adversary G V α} {M} (h : Sends Call.isOra A M) : Sends Threshold.Move.isOracle (lifted N A) M := fun i => by
  rw [lifted_eq]; exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) _ _ (h _)
theorem lifted_gains {A : Adversary G V α} {M} {v : Gains} (h : Sends Call.isOra A M) (hv : v.Bounds Call.isOra A) :
    v.Bounds Threshold.Move.isOracle (lifted N A) := by
  have profile : (lift N α).Profile Call.isOra Threshold.Move.isOracle id := fun x s u => by
    cases x with
    | ora z => exact ⟨.ask (.inl (.oracle (.inl z))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | fn f => exact ⟨.ask (.inl (.oracle (.inr (.inl f)))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | step => cases u
  have steps : (lift N α).Steps Call.isOra (onBelow Threshold.Move.isOracle) (fun _ => True) 0 := ⟨fun _ => trivial, fun x s u _ => by
    cases x with
    | ora z => exact (u rfl).elim
    | fn f => exact (u rfl).elim
    | step i run x =>
      by_cases c : Short x
      · simp only [lift, if_pos c]; exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [lift, if_neg c]; trivial, fun _ _ _ => trivial⟩
  have own := (Hop.owns _ _ _ _ _ _ _ _ (lift N α) _ _ A M h).1 _ _ steps
  have := (Hop.passes _ _ _ _ _ _ _ _ (lift N α) _ _ _ profile).1 ⟨()⟩ A v _ own hv
  rwa [zero_mul, show v.under id 0 = v by cases v; simp [Gains.under]] at this
theorem unforgeable_of (t : Transfer) (b : BytesUnforgeable) : Unforgeable := fun G V N K r n₀ M₀ S₀ n M level A hN hK f a m =>
  ((t G V N K r hN hK).1 level A).trans (b G V N n₀ M₀ S₀ n M level _ f hN.apart (lifted_calls a) (lifted_sends m))
theorem secret_of (t : Transfer) (b : BytesSecret) : Secret := fun G V N K r n₀ M₀ S₀ n M pre A hN hK f a m =>
  ((t G V N K r hN hK).2 A).trans (b G V N n₀ M₀ S₀ n M pre _ f hN.apart (lifted_calls a) (lifted_sends m))
theorem near_down {a a' b x y : ℝ} (h : Near a' b x y) (u : a ≤ a') : Near a b x y := (Real.sqrt_le_sqrt u).trans h
theorem unforgeableQuantum_of (t : Transfer) (b : BytesUnforgeableBy) : UnforgeableQuantum := fun G V N K r n₀ M₀ S₀ n d h M level A hN hK f a m =>
  near_down (b G V N n₀ M₀ S₀ n d h M level _ f hN.apart (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)) (lifted_sends m))
    ((t G V N K r hN hK).1 level _)
theorem secretQuantum_of (t : Transfer) (b : BytesSecretBy) : SecretQuantum := fun G V N K r n₀ M₀ S₀ n d h M pre A hN hK f a m =>
  near_down (b G V N n₀ M₀ S₀ n d h M pre _ f hN.apart (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)) (lifted_sends m))
    ((t G V N K r hN hK).2 _)
end Refine.MoulinSealedBound
