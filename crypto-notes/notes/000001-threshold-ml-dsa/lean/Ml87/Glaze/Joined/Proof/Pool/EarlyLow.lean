import Ml87.Glaze.Joined.Proof.Pool.EarlyBase
-- A copy of `Glaze.Joined.Proof.Pool.EarlyLow` at the constants of ML-DSA-87.
/-! # The potential for early tosses under programs of the upper layer -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {C : Finset (Party Γ.ρ)} {priv split : Bool} {w : Outlines Γ}

theorem base_keeps {x : PadOp Γ ⊕ Rest Γ} {b : BaseSt Γ} (n : weight 1000 x < 1000) (J : Shows b.2.1) {r}
    (m : r ∈ (lateBase C priv true x b).support) : Shows r.2.2.1 ∧ Kept b.2.1 r.2.2.1 := by
  rcases x with x | x | x | x <;> obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exacts [⟨J, rfl, rfl⟩, ⟨J, rfl, rfl⟩, sec_keeps n J hu, ⟨J, rfl, rfl⟩]
theorem base_rise {x : PadOp Γ ⊕ Rest Γ} {b : BaseSt Γ} (n : weight 1000 x < 1000) (J : Shows b.2.1) :
    mean (lateBase C priv true x b) (fun r => risk C w r.2.2.1 r.2.2.2) ≤ risk C w b.2.1 b.2.2 + weight 1000 x * fare Γ := by
  rcases x with x | x | x | x <;> refine (mean_map ..).le.trans ?_
  exacts [mean_le _ fun _ _ => le_self_add, mean_le _ fun _ _ => le_self_add, sec_rise C n J,
    mean_le _ fun r m => toss_rise C x n m]
variable {p : Low Γ α} {n : ℕ} {u : CoinSt Γ × BaseSt Γ}
theorem low_rise (paid : Paid (weight 1000) p n) (lt : n < 1000) (J : Shows u.2.2.1) :
    mean (lawWith (lateLower C priv true split) p u) (fun r => risk C w r.2.2.2.1 r.2.2.2.2) ≤ risk C w u.2.2.1 u.2.2.2 + n * fare Γ := by
  refine (mean_lawWith_serve _ _ p u.1 u.2 fun r => risk C w r.2.2.1 r.2.2.2).symm.le.trans ?_
  refine Paid.potential (c := weight 1000) (Inv := fun n b => n < 1000 ∧ Shows b.2.1) (Ψ := fun n b => risk C w b.2.1 b.2.2 + n * fare Γ)
    (fun x s n le i r m => ⟨by omega, (base_keeps (le.trans_lt i.1) i.2 m).1⟩) (fun x s n le i => ?_) (fun _ _ _ _ => ?_)
    (paid.serve (paid_coin C split) _) ⟨lt, J⟩
  swap
  · exact le_self_add
  rw [mean_add_const]
  refine (add_le_add_left (base_rise (le.trans_lt i.1) i.2) _).trans (le_of_eq ?_)
  rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]
theorem low_keeps (paid : Paid (weight 1000) p n) (lt : n < 1000) (J : Shows u.2.2.1) {r}
    (m : r ∈ (lawWith (lateLower C priv true split) p u).support) : Shows r.2.2.2.1 ∧ Kept u.2.2.1 r.2.2.2.1 := by
  have step (x) (b : BaseSt Γ) (n) (le : weight 1000 x ≤ n) (i : n < 1000 ∧ Shows b.2.1 ∧ Kept u.2.2.1 b.2.1) (r)
      (m : r ∈ (lateBase C priv true x b).support) : n - weight 1000 x < 1000 ∧ Shows r.2.2.1 ∧ Kept u.2.2.1 r.2.2.1 := by
    have := base_keeps (by omega) i.2.1 m
    exact ⟨by omega, this.1, this.2.1.trans i.2.2.1, this.2.2.trans i.2.2.2⟩
  obtain ⟨_, -, e⟩ := Paid.inv (Inv := fun n (v : CoinSt Γ × BaseSt Γ) => n < 1000 ∧ Shows v.2.2.1 ∧ Kept u.2.2.1 v.2.2.1)
    (fun x v n le i r m => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨_, -, e⟩ := Paid.inv step ((paid_coin C split x v.1).mono le) i y hy
      exact ⟨by omega, e⟩) paid ⟨lt, J, rfl, rfl⟩ r m
  exact e

/-- Sessions keep their sets. -/
def Grows (z z' : Sid → Option (Late Γ)) : Prop := ∀ id q, z id = some q → ∃ q', z' id = some q' ∧ q'.set = q.set
section
variable {z z' z'' : Sid → Option (Late Γ)}
theorem Grows.refl (z : Sid → Option (Late Γ)) : Grows z z := fun _ q e => ⟨q, e, rfl⟩
theorem Grows.trans (a : Grows z z') (b : Grows z' z'') : Grows z z'' := fun id q e =>
  let ⟨_, e', s⟩ := a id q e; let ⟨q'', e'', s'⟩ := b id _ e'; ⟨q'', e'', s'.trans s⟩
theorem Grows.put {id o} (h : ∀ q, z id = some q → ∃ q', o = some q' ∧ q'.set = q.set) : Grows z (update z id o) := fun id' q e => by
  by_cases c : id' = id
  · subst c; rw [update_self]; exact h q e
  · rw [update_of_ne c]; exact ⟨q, e, rfl⟩
theorem Grows.map {id} {f : Late Γ → Late Γ} (h : ∀ q, (f q).set = q.set) : Grows z (update z id ((z id).map f)) :=
  .put fun q e => ⟨f q, by rw [e]; rfl, h q⟩
theorem net_grows {x r} (m : r ∈ ((late Γ).net (· ∈ C) x z).support) : Grows z r.2 := by
  cases x
  case finish id named =>
    dsimp only [late] at m
    have still (m : r ∈ (PMF.pure ((), z)).support) : Grows z r.2 := by rw [(PMF.mem_support_pure_iff ..).1 m]; exact .refl _
    rcases e : z id with _ | q <;> simp only [e, Option.bind_eq_bind, Option.bind_some] at m
    · exact still m
    rcases e₁ : q.due with _ | due <;> rcases e₂ : q.vouched q.last with _ | v <;> rw [e₁, e₂] at m <;> try exact still m
    simp only [Option.bind_some, Option.pure_def, Option.elim_some] at m
    split_ifs at m
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact .put fun q' e' => by cases e.symm.trans e'; exact ⟨_, rfl, rfl⟩
    · exact still m
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  case make => dsimp only; split_ifs with k; exacts [.put fun q e => by simp [k.1] at e, .refl _]
  case look => exact .refl _
  all_goals exact .map fun q => by first | rfl | split_ifs <;> rfl
theorem take_ends {i id S B r} (m : r ∈ ((late Γ).own (· ∈ C) i (.take id S B) z).support) :
    Grows z r.2 ∧ (r.1 ≠ none → i ∈ S ∧ ∃ q, r.2 id = some q ∧ q.set = S) := by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  rcases e : z id with _ | q
  · exact ⟨.refl _, fun n => absurd rfl n⟩
  · dsimp only [Option.elim_some]; split_ifs with k
    · exact ⟨.put fun q' e' => by cases e.symm.trans e'; exact ⟨_, rfl, rfl⟩, fun _ => ⟨k.2.2.1, _, update_self .., k.1⟩⟩
    · exact ⟨.refl _, fun n => absurd rfl n⟩
theorem own_grows {i x r} (m : r ∈ ((late Γ).own (· ∈ C) i x z).support) : Grows z r.2 := by
  cases x
  case take => exact (take_ends m).1
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  case passed => exact .refl _
  all_goals exact .map fun q => by first | rfl | split_ifs <;> rfl
end
theorem coin_grows (x : CoinOp Γ ⊕ Rest Γ) (c : CoinSt Γ) :
    Ends (fun r => Grows c.coins r.2.coins) (coinLayer (R := Rest.Ans (Γ := Γ)) C split x c) := by
  rcases x with x | x
  swap
  · exact .skip_map fun _ => .refl _
  cases x
  case net x => exact fun r m => net_grows m
  case own i x =>
    intro r m
    unfold owning at m
    split at m
    · split_ifs at m
      · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact own_grows ha
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact Grows.refl _
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact Grows.refl _
    · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact own_grows ha
  case touch => exact .skip_map fun _ => .refl _
  case tie => rw [coinLayer]; split_ifs <;> first | exact Grows.refl _ | exact .skip_map fun _ => Grows.refl _
  all_goals
    rw [coinLayer]
    rename_i id _
    generalize c.coins id = o
    rcases o with _ | q
    · exact Grows.refl _
    · dsimp only [Option.elim_some]
      try (generalize q.shares = o; cases o; exact Grows.refl _; dsimp only [Option.elim_some])
      split_ifs <;> first | exact Grows.refl _ | exact .skip_map fun _ => Grows.refl _
theorem low_grows {r} (m : r ∈ (lawWith (lateLower C priv true split) p u).support) : Grows u.1.coins r.2.1.coins :=
  lawWith_inv (Inv := fun v => Grows u.1.coins v.1.coins) (fun x v i r m => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact i.trans ((coin_grows x v.1).law _ y hy)) p (.refl _) r m
theorem low_take {i id S B r} (m : r ∈ (lateLower C priv true split (.inl (.own i (.take id S B))) u).support) (n : r.1 ≠ none) :
    i ∈ S ∧ ∃ q, r.2.1.coins id = some q ∧ q.set = S := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_lawWith_sample.1 hy).1
  dsimp only at n ⊢; rw [← e] at n ⊢
  exact (take_ends ha).2 n
theorem low_sec (x : SecOp Γ) : lateLower C priv true split (.inr (.inr (.inl x))) u =
    (lateHost x u.2.2.1).map fun r => (r.1, u.1, u.2.1, r.2, u.2.2.2) := by
  simp only [lateLower, under, coinLayer, lawWith_map, lawWith_call, lateBase, PMF.map_comp]; rfl
theorem low_toss (x : TossOp Γ) : lateLower C priv true split (.inr (.inr (.inr x))) u =
    (tossHost true x u.2.2.2).map fun r => (r.1, u.1, u.2.1, u.2.2.1, r.2) := by
  simp only [lateLower, under, coinLayer, lawWith_map, lawWith_call, lateBase, base, PMF.map_comp]; rfl

end Glaze.Game.Joined.Hybrid.Lazy
