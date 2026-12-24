import Ml87.Glaze.Centred.Game.Proof.Fixed.FactorTools
-- A copy of `Glaze.Centred.Game.Proof.Fixed.FactorCoins` at the constants of ML-DSA-87.
/-! # Who took the coins of a pool, and the count of units that may have started -/
noncomputable section
namespace Glaze.Game.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} {z z' z'' : Ideal Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Opening}
  {C : Finset (Party Γ.ρ)} {J J' : Finset (B32 × Order Γ)} {id : B32} {S : Finset (Party Γ.ρ)} {B : Order Γ}

/-- Party `l` took its coins of the pool with this name and order. -/
def Took (z : Ideal Γ) (p : B32 × Order Γ) (l : Party Γ.ρ) : Prop := ∃ q, z.coins p.1 = some q ∧ q.order = p.2 ∧ l ∈ q.taken
def Sized (z : Ideal Γ) : Prop := ∀ id q, z.coins id = some q → #q.set = (Γ.row q.order.row).T' ∧ q.order.size < 2 ^ 16 ∧ q.taken ⊆ q.set
/-- The pool with this name serves a listed set. -/
def Listed (z : Ideal Γ) (id : B32) : Prop := ∃ q, z.coins id = some q ∧ Γ.Δ.listed q.set q.order.row
structure Grows (z z' : Ideal Γ) : Prop where
  sized : Sized z → Sized z'
  took : ∀ p l, Took z p l → Took z' p l
  listed : ∀ id, Listed z id → Listed z' id
theorem Grows.refl (z : Ideal Γ) : Grows z z := ⟨fun h => h, fun _ _ h => h, fun _ h => h⟩
theorem Grows.trans (h : Grows z z') (h' : Grows z' z'') : Grows z z'' :=
  ⟨fun s => h'.sized (h.sized s), fun p l t => h'.took p l (h.took p l t), fun p t => h'.listed p (h.listed p t)⟩
theorem Grows.of_coins (e : z'.coins = z.coins) : Grows z z' :=
  ⟨fun s id q m => s id q (e ▸ m), fun _ _ ⟨q, m, t⟩ => ⟨q, e ▸ m, t⟩, fun _ ⟨q, m, t⟩ => ⟨q, e ▸ m, t⟩⟩
theorem Grows.update {q : Coins Γ} (old : ∀ p, z.coins id = some p → q.order = p.order ∧ p.taken ⊆ q.taken ∧ q.set = p.set)
    (new : Sized z → #q.set = (Γ.row q.order.row).T' ∧ q.order.size < 2 ^ 16 ∧ q.taken ⊆ q.set) :
    Grows z { z with coins := update z.coins id (some q) } := by
  refine ⟨fun s id' q' m => ?_, fun p l ⟨q', m, b, t⟩ => ?_, fun id' ⟨q', m, t⟩ => ?_⟩
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.some_inj.1 ((update_self id' _ z.coins).symm.trans m); exact new s
    · exact s id' q' ((update_of_ne e ..).symm.trans m)
  · by_cases e : p.1 = id
    · subst e; exact ⟨q, update_self .., (old _ m).1.trans b, (old _ m).2.1 t⟩
    · exact ⟨q', (update_of_ne e ..).trans m, b, t⟩
  · by_cases e : id' = id
    · subst e; exact ⟨q, update_self .., (old _ m).2.2 ▸ (old _ m).1 ▸ t⟩
    · exact ⟨q', (update_of_ne e ..).trans m, t⟩
/-- What holds when party `i` gets its coins. -/
structure Takes (z z' : Ideal Γ) (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) : Prop where
  fits : Sized z → #S = (Γ.row B.row).T' ∧ B.size < 2 ^ 16
  member : i ∈ S
  new : ∀ B', ¬ Took z (id, B') i
  took : Took z' (id, B) i
  listed : Γ.Δ.listed S B.row → Listed z' id
theorem take_cases {c r} (hr : r ∈ (ideal₂ bad c (.take id S B) z).support) :
    Grows z r.2 ∧ (r.1 ≠ none → ∀ i ∈ c, Takes z r.2 i id S B) := by
  have still (hr : r ∈ (pure (none, z) : PMF _).support) : Grows z r.2 ∧ (r.1 ≠ none → ∀ i ∈ c, Takes z r.2 i id S B) := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨.refl _, fun h => (h rfl).elim⟩
  unfold ideal₂ at hr
  dsimp only at hr
  split at hr
  · rename_i i p e
    split at hr
    · rename_i m
      obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      obtain ⟨rfl, rfl, mem, new⟩ := m
      refine ⟨.update (fun p' e' => ?_) fun s => ⟨(s _ _ e).1, (s _ _ e).2.1, insert_subset mem (s _ _ e).2.2⟩, fun _ l hl => ?_⟩
      · obtain rfl := Option.some_inj.1 (e'.symm.trans e); exact ⟨rfl, subset_insert .., rfl⟩
      · obtain rfl := Option.some_inj.1 hl
        refine ⟨fun s => ⟨(s _ _ e).1, (s _ _ e).2.1⟩, mem, fun _ ⟨q, e', _, t⟩ => ?_, ⟨_, update_self .., rfl, mem_insert_self ..⟩,
          fun ls => ⟨_, update_self .., ls⟩⟩
        obtain rfl := Option.some_inj.1 (e'.symm.trans e); exact new t
    · exact still hr
  · exact still hr
theorem ideal_grows {c x r} (hr : r ∈ (ideal₂ bad c x z).support) : Grows z r.2 := by
  cases x with
  | take id S B => exact (take_cases hr).1
  | make id S B last named =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only; split
    · rename_i m; exact .update (fun p e => by rw [m.2.1] at e; cases e) fun _ => ⟨m.2.2.1, m.2.2.2.1, empty_subset _⟩
    · exact .refl _
  | commit id e =>
    cases c
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .refl _
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .of_coins rfl
  | prove p s radius => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; dsimp only; split <;> exact .of_coins rfl
  | _ => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .of_coins rfl

/-! ## The layers -/
theorem under_inv {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)}
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : τ → Prop} (hg : ∀ y t, Inv t → ∀ r ∈ (g y t).support, Inv r.2) (x u) (hu : Inv u.2) :
    ∀ r ∈ (under g k x u).support, Inv r.2.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact lawWith_inv hg _ hu y hy
theorem mem_ideal {x : Ask₃ Γ} {T r} (hr : r ∈ (under hashes ((scheme₃ Γ).link bad i) (.inr x) (z, T)).support) :
    (r.1, r.2.1) ∈ (ideal₂ bad (some i) x.1 z).support := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (mem_lawWith_sample.1 hy).1
theorem low_grows (y) (l : Low Γ) (h : Grows z l.2.1) : ∀ r ∈ (low bad i os y l).support, Grows z r.2.2.1 := by
  refine under_inv (Inv := fun t : Ideal Γ × Table Γ => Grows z t.1) (fun y t h r hr => h.trans ?_) y l h
  rcases y with y | y
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hy; exact .refl _
  · exact ideal_grows (mem_ideal hr)
variable {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four}
theorem mid_grows (x) (m : Mid Γ) : ∀ r ∈ (mid bad i os pair sent x m).support, Grows m.2.2.1 r.2.2.2.1 :=
  under_inv (Inv := fun l : Low Γ => Grows m.2.2.1 l.2.1) low_grows x m (.refl _)
theorem mid_join {m : Mid Γ} {r} (hr : r ∈ (mid bad i os pair sent (.inr (.join id S B)) m).support) (ok : r.1 = true) :
    Takes m.2.2.1 r.2.2.2.1 i id S B := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rw [adapt] at hy
  obtain ⟨x, hx, hy⟩ := mem_lawWith_seq.1 hy
  rw [ask₂, lawWith_call] at hx
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hw
  rw [lawWith_call] at hv
  obtain ⟨_ | u, v⟩ := v
  · obtain rfl := mem_lawWith_pure.1 hy; cases ok
  · have t := (take_cases (mem_ideal hv)).2 nofun i rfl
    have g := lawWith_inv (Inv := fun l : Low Γ => Grows v.1 l.2.1) low_grows _ (.refl _) y hy
    exact ⟨t.fits, t.member, t.new, g.took _ _ t.took, fun ls => g.listed _ (t.listed ls)⟩

/-! ## The count -/
/-- The attempts of the pools in `J` that serve a listed set, once for each honest party that took its coins. -/
def used (C : Finset (Party Γ.ρ)) (J : Finset (B32 × Order Γ)) (z : Ideal Γ) : ℕ :=
  ∑ p ∈ J, p.2.size * #{l | l ∉ C ∧ Took z p l ∧ Listed z p.1}
theorem takers_mono (h : Grows z z') (p : B32 × Order Γ) :
    ({l | l ∉ C ∧ Took z p l ∧ Listed z p.1} : Finset _) ⊆ ({l | l ∉ C ∧ Took z' p l ∧ Listed z' p.1} : Finset _) := fun _ m =>
  mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.1, h.took _ _ (mem_filter.1 m).2.2.1, h.listed _ (mem_filter.1 m).2.2.2⟩
theorem used_mono (h : Grows z z') (s : J ⊆ J') : used C J z ≤ used C J' z' :=
  (sum_le_sum fun p _ => Nat.mul_le_mul_left _ (card_le_card (takers_mono h p))).trans (sum_le_sum_of_subset s)
theorem used_take (h : Grows z z') (t : Takes z z' i id S B) (hi : i ∉ C) (ls : Γ.Δ.listed S B.row) (m : (id, B) ∈ J) :
    used C J z + B.size ≤ used C J z' := by
  rw [used, used, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m, add_right_comm, ← Nat.mul_succ]
  refine add_le_add (Nat.mul_le_mul_left _ (card_lt_card ⟨takers_mono h _, fun s => ?_⟩)) (used_mono h Subset.rfl)
  exact t.new B (mem_filter.1 (s (mem_filter.2 ⟨mem_univ _, hi, t.took, t.listed ls⟩))).2.2.1
theorem used_le {Qa : ℕ} (s : Sized z) (cap : ∑ p ∈ J, p.2.size ≤ Qa) : used C J z ≤ Qa * honest C := by
  refine le_trans (sum_le_sum fun p _ => Nat.mul_le_mul_left _ (le_min ?_ ?_)) ((sum_mul ..).symm.trans_le (Nat.mul_le_mul_right _ cap))
  · by_cases ls : Listed z p.1
    · obtain ⟨q, e, ls⟩ := ls
      refine (card_le_card fun l m => ?_).trans (le_sup (f := card) (mem_filter.2 ⟨mem_univ q.set, _, (s _ _ e).1, ls⟩))
      obtain ⟨q', e', -, t⟩ := (mem_filter.1 m).2.2.1
      obtain rfl := Option.some_inj.1 (e'.symm.trans e); exact (s _ _ e).2.2 t
    · rw [filter_eq_empty_iff.2 fun l _ m => ls m.2.2]; exact Nat.zero_le _
  · refine (card_le_card (t := Cᶜ) fun l m => mem_compl.2 (mem_filter.1 m).2.1).trans_eq ?_
    rw [card_compl, Fintype.card_fin]

end Glaze.Game.Fixed.Factor
