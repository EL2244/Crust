import Ml87.Glaze.Centred.Game.Proof.Pool.EarlyBase
-- A copy of `Glaze.Centred.Game.Proof.Pool.EarlyLow` at the constants of ML-DSA-87.
/-! # The potential for early tosses under programs of the upper layer -/
noncomputable section
namespace Glaze.Game.Hybrid.Late
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {C : Finset (Party Γ.ρ)} {priv split : Bool} {w : Shapes Γ}

theorem base_keeps {x : PadOp Γ ⊕ Rest Γ} {b : BaseSt Γ} (n : weight 100 x < 100) (J : Shows b.2.1) {r}
    (m : r ∈ (lateBase C priv true x b).support) : Shows r.2.2.1 ∧ Kept b.2.1 r.2.2.1 := by
  rcases x with x | x | x | x <;> obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exacts [⟨J, fun _ => rfl, fun _ => rfl⟩, ⟨J, fun _ => rfl, fun _ => rfl⟩, sec_keeps n J hu, ⟨J, fun _ => rfl, fun _ => rfl⟩]
theorem base_rise {x : PadOp Γ ⊕ Rest Γ} {b : BaseSt Γ} (n : weight 100 x < 100) (J : Shows b.2.1) :
    mean (lateBase C priv true x b) (fun r => risk C w r.2.2.1 r.2.2.2) ≤ risk C w b.2.1 b.2.2 + weight 100 x * price Γ := by
  rcases x with x | x | x | x <;> refine (mean_map ..).le.trans ?_
  exacts [mean_le _ fun _ _ => le_self_add, mean_le _ fun _ _ => le_self_add, sec_rise C n J,
    mean_le _ fun r m => toss_rise C x n m]
variable {p : Low Γ α} {n : ℕ} {u : CoinSt Γ × BaseSt Γ}
theorem low_rise (paid : Paid (weight 100) p n) (lt : n < 100) (J : Shows u.2.2.1) :
    mean (lawWith (lateLower C priv true split) p u) (fun r => risk C w r.2.2.2.1 r.2.2.2.2) ≤ risk C w u.2.2.1 u.2.2.2 + n * price Γ := by
  refine (mean_lawWith_serve _ _ p u.1 u.2 fun r => risk C w r.2.2.1 r.2.2.2).symm.le.trans ?_
  refine Paid.potential (c := weight 100) (Inv := fun n b => n < 100 ∧ Shows b.2.1) (Ψ := fun n b => risk C w b.2.1 b.2.2 + n * price Γ)
    (fun x s n le i r m => ⟨by omega, (base_keeps (le.trans_lt i.1) i.2 m).1⟩) (fun x s n le i => ?_) (fun _ _ _ _ => ?_)
    (paid_serve (paid_coin C split) paid _) ⟨lt, J⟩
  swap
  · exact le_self_add
  rw [mean_add_const]
  refine (add_le_add_left (base_rise (le.trans_lt i.1) i.2) _).trans (le_of_eq ?_)
  rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]
theorem low_keeps (paid : Paid (weight 100) p n) (lt : n < 100) (J : Shows u.2.2.1) {r}
    (m : r ∈ (lawWith (lateLower C priv true split) p u).support) : Shows r.2.2.2.1 ∧ Kept u.2.2.1 r.2.2.2.1 := by
  have step (x) (b : BaseSt Γ) (n) (le : weight 100 x ≤ n) (i : n < 100 ∧ Shows b.2.1 ∧ Kept u.2.2.1 b.2.1) (r)
      (m : r ∈ (lateBase C priv true x b).support) : n - weight 100 x < 100 ∧ Shows r.2.2.1 ∧ Kept u.2.2.1 r.2.2.1 := by
    have := base_keeps (by omega) i.2.1 m
    exact ⟨by omega, this.1, fun h => (this.2.1 h).trans (i.2.2.1 h), fun h => (this.2.2 h).trans (i.2.2.2 h)⟩
  obtain ⟨_, -, e⟩ := Paid.inv (Inv := fun n (v : CoinSt Γ × BaseSt Γ) => n < 100 ∧ Shows v.2.2.1 ∧ Kept u.2.2.1 v.2.2.1)
    (fun x v n le i r m => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨_, -, e⟩ := Paid.inv step ((paid_coin C split x v.1).mono le) i y hy
      exact ⟨by omega, e⟩) paid ⟨lt, J, fun _ => rfl, fun _ => rfl⟩ r m
  exact e

/-- Pools keep their sets, and what was taken stays taken. -/
def Grows (c c' : CoinSt Γ) : Prop := ∀ id q, c.coins id = some q → ∃ q', c'.coins id = some q' ∧ q'.set = q.set ∧ q.taken ⊆ q'.taken
theorem Grows.refl (c : CoinSt Γ) : Grows c c := fun _ q e => ⟨q, e, rfl, Subset.rfl⟩
theorem Grows.trans {c c' c'' : CoinSt Γ} (a : Grows c c') (b : Grows c' c'') : Grows c c'' := fun id q e => by
  obtain ⟨q', e', s, t⟩ := a id q e
  obtain ⟨q'', e'', s', t'⟩ := b id q' e'
  exact ⟨q'', e'', s'.trans s, t.trans t'⟩
/-- What a call to take coins leaves. -/
def Took (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (c c' : CoinSt Γ) : Prop :=
  (∀ q, c.coins id = some q → i ∉ q.taken) ∧ i ∈ S ∧ ∃ q, c'.coins id = some q ∧ q.set = S ∧ i ∈ q.taken
theorem take_ends (i id S B) (c : CoinSt Γ) : Ends (fun r => Grows c r.2 ∧ (r.1 ≠ none → Took i id S c r.2))
    (coinLayer (R := Rest.Ans (Γ := Γ)) C split (.inl (.take i id S B)) c) := by
  intro r m
  simp only [ideal₂] at m
  split at m
  · rename_i j q e₁ e₂
    cases e₁
    split_ifs at m with k
    · obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain rfl := (PMF.mem_support_pure_iff ..).1 m
      refine ⟨fun id' q' e => ?_, fun _ => ⟨fun q' e => ?_, k.2.2.1, _, update_self .., k.1, mem_insert_self ..⟩⟩
      · by_cases d : id' = id
        · subst d; cases e₂.symm.trans e; exact ⟨_, update_self .., rfl, subset_insert ..⟩
        · exact ⟨q', (update_of_ne d ..).trans e, rfl, Subset.rfl⟩
      · cases e₂.symm.trans e; exact k.2.2.2
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨.refl _, fun n => absurd rfl n⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨.refl _, fun n => absurd rfl n⟩
theorem coin_grows (x : CoinOp Γ ⊕ Rest Γ) (c : CoinSt Γ) : Ends (fun r => Grows c r.2) (coinLayer (R := Rest.Ans (Γ := Γ)) C split x c) := by
  rcases x with x | x
  swap
  · exact .skip_map fun _ => .refl _
  cases x
  case make id S B last named =>
    intro r m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    intro id' q e
    refine ⟨q, ?_, rfl, Subset.rfl⟩
    dsimp only; split_ifs with k
    · exact (update_of_ne (by rintro rfl; simp [k.2.1] at e) ..).trans e
    · exact e
  case take i id S B => exact fun r m => (take_ends (split := split) i id S B c r m).1
  case touch => exact .skip_map fun _ => .refl _
  case named => exact Grows.refl _
  all_goals
    rw [coinLayer]
    rename_i id _
    generalize c.coins id = o
    cases o
    · exact Grows.refl c
    · dsimp only [Option.elim_some]
      split_ifs <;> first | exact Grows.refl c | exact .skip_map fun _ => Grows.refl c
theorem low_grows {r} (m : r ∈ (lawWith (lateLower C priv true split) p u).support) : Grows u.1 r.2.1 :=
  lawWith_inv (Inv := fun v => Grows u.1 v.1) (fun x v i r m => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact i.trans ((coin_grows x v.1).law _ y hy)) p (.refl _) r m
theorem low_take {i id S B r} (m : r ∈ (lateLower C priv true split (.inl (.take i id S B)) u).support) (n : r.1 ≠ none) :
    Took i id S u.1 r.2.1 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ((take_ends i id S B u.1).law _ y hy).2 n
theorem low_sec (x : SecOp Γ) : lateLower C priv true split (.inr (.inr (.inl x))) u =
    (lateHost x u.2.2.1).map fun r => (r.1, u.1, u.2.1, r.2, u.2.2.2) := by
  simp only [lateLower, under, coinLayer, lawWith_map, lawWith_call, lateBase, PMF.map_comp]; rfl
theorem low_toss (x : TossOp Γ) : lateLower C priv true split (.inr (.inr (.inr x))) u =
    (tossHost true x u.2.2.2).map fun r => (r.1, u.1, u.2.1, u.2.2.1, r.2) := by
  simp only [lateLower, under, coinLayer, lawWith_map, lawWith_call, lateBase, base, PMF.map_comp]; rfl
theorem low_named {id r} (m : r ∈ (lateLower C priv true split (.inl (.named id)) u).support) : r.2 = u := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := mem_lawWith_pure.1 hy
  rfl

end Glaze.Game.Hybrid.Late
