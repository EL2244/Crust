import Ml87.Glaze.Centred.Game.Proof.Pool.SplitGuard
import Ml87.Glaze.Centred.Game.Proof.Pool.SplitMiddle
import Ml87.Glaze.Centred.Game.Proof.Pool.Plan
-- A copy of `Glaze.Centred.Game.Proof.Pool.Split` at the constants of ML-DSA-87.
/-! # The shares in the scores may be dealt apart from the coins -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
namespace Apart
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {set split : Bool} {s s' : CoinSt Γ} {b : BaseSt Γ} {v : (B32 × ℕ → Drawn Γ) × BaseSt Γ}

theorem Veiled.put (g : Veiled C s s') (id : B32) {p : Coins Γ} (h : p.last ∈ p.set \ C ∧ ∀ i ∈ p.taken, i ∈ p.set ∧ p.shares ≠ none) :
    Veiled C { s with coins := update s.coins id (some p) } { s' with coins := update s'.coins id (some (veil C p)) } := by
  refine ⟨fun id' => ?_, g.lam, fun id' => ?_⟩ <;> by_cases c : id' = id
  · subst c; simp only [update_self, Option.map_some]
  · simp only [update_of_ne c, g.coins]
  · subst c; simpa only [update_self, Option.mem_def, Option.some.injEq, forall_eq'] using h
  · simpa only [update_of_ne c] using g.good id'
theorem dealtAt_update (coins : B32 → Option (Coins Γ)) (id : B32) (p : Coins Γ) (ℓ : B32 × ℕ) : dealtAt (update coins id (some p)) ℓ =
    if ℓ.1 = id then p.shares.bind fun u => if ℓ.2 < p.order.size then some (lotOf p ℓ.2, u ℓ.2) else none else dealtAt coins ℓ := by
  by_cases c : ℓ.1 = id
  · simp only [dealtAt, c, update_self, Option.bind_some, if_true]
  · simp only [dealtAt, update_of_ne c, if_neg c]
section
variable (g : Veiled C s s') (h : Holds s b v)
include g h
theorem tie_make (id S B last named) :
    Exact (After C) (lawWith (base C true set) (coinLayer (R := Rest.Ans) C split (.inl (.make id S B last named)) s) b)
      (lawWith (celled C set split) (guards C (.inl (.make id S B last named)) s') v) := by
  simp only [coinLayer, guards, ideal₂, lawWith_map, lawWith_sample, true_and, g.coins, Option.map_eq_none_iff]
  erw [PMF.pure_map, PMF.pure_map]
  refine Coupled.pure ⟨rfl, ?_⟩
  dsimp only
  split_ifs with a
  · refine ⟨g.put id (p := { set := S, order := B, last, named }) ⟨mem_sdiff.2 a.2.2.2, by simp⟩, fun ℓ => ?_, h.real, h.lam, h.pads⟩
    rw [h.dealt, dealtAt_update]
    by_cases c : ℓ.1 = id
    · simp only [dealtAt, c, a.1, Option.bind_none, if_true]
    · exact (if_neg c).symm
  · exact ⟨g, h⟩
theorem tie_take (i id S B) : Exact (After C) (lawWith (base C true set) (coinLayer (R := Rest.Ans) C split (.inl (.take i id S B)) s) b)
    (lawWith (celled C set split) (guards C (.inl (.take i id S B)) s') v) := by
  simp only [coinLayer, guards, ideal₂, lawWith_map, lawWith_sample, g.coins, PMF.map_comp]
  rcases hp : s.coins id with _ | p
  · erw [PMF.pure_map]; exact Coupled.pure ⟨rfl, g, h⟩
  simp only [Option.elim_some, Option.map_some, veil]
  by_cases a : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken
  swap
  · rw [if_neg a, if_neg a]; erw [PMF.pure_map]; exact Coupled.pure ⟨rfl, g, h⟩
  have good := g.good id p hp
  have g' (u) := g.put id (p := { p with taken := insert i p.taken, shares := some u }) ⟨good.1, fun j hj => ⟨by
    rcases mem_insert.1 hj with rfl | hj
    exacts [a.1 ▸ a.2.2.1, (good.2 j hj).1], nofun⟩⟩
  have ans (u : ℕ → Party Γ.ρ → Coin) : (if i ∈ C then (u · i) else 0) = fun n => if i ∈ C then u n i else 0 := by split_ifs <;> rfl
  rw [if_pos a, if_pos a, lawWith_map]
  rcases hu : p.shares with _ | u
  · have key := loop_cells (lab := Prod.fst) (fun x => base C true set (.inr x)) (drawn C split) (m := p.order.size)
      (fun n => ((id, n), .deal (lotOf p n))) (fun n n' e => Fin.ext (Prod.mk.inj e).2) (Γ.row p.order.row).values
      (fun n x => (0, { (v.1 (id, n)).1 with dealt := some (lotOf p n, (lotOf p n).shares x) }, (v.1 (id, n)).2)) v.1 v.2 fun n => by
        rw [drawn, act, if_pos ⟨by simp only [h.dealt, dealtAt, hp, hu, Option.bind_some, Option.bind_none], good.1⟩, lawWith_map,
          lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
    simp only [Option.map_none, Option.elim_none, lawWith_map, PMF.map_comp, Coins.deal, bind_pure_comp, PMF.monad_map_eq_map]
    refine key.maps fun x r e => ?_
    let u (n : ℕ) : Party Γ.ρ → Coin := if h : n < p.order.size then (lotOf p n).shares (x ⟨n, h⟩) else 0
    have hid : (fun n l => if l ∈ C then if n < p.order.size then p.named n l else 0 else 0) = fun n l => if l ∈ C then u n l else 0 := by
      funext n l
      simp only [u]
      split_ifs with c
      exacts [(update_of_ne (fun z : l = p.last => (mem_sdiff.1 good.1).2 (z ▸ c)) ..).symm, rfl, rfl]
    have cells (ℓ) : r.2.1 ℓ = ({ (v.1 ℓ).1 with dealt := dealtAt (update s.coins id
        (some { p with taken := insert i p.taken, shares := some u })) ℓ }, (v.1 ℓ).2) := by
      rw [dealtAt_update]
      by_cases c : ℓ.1 = id ∧ ℓ.2 < p.order.size
      · obtain ⟨id', n⟩ := ℓ
        obtain ⟨rfl, c⟩ := c
        simp only [if_true, Option.bind_some, if_pos c, u, dif_pos c]
        exact e.1 ⟨n, c⟩
      · rw [e.2.1 ℓ fun k z => c (by subst z; exact ⟨rfl, k.2⟩)]
        by_cases c' : ℓ.1 = id
        · have d : (v.1 ℓ).1.dealt = none := by simp only [h.dealt, dealtAt, c', hp, hu, Option.bind_some, Option.bind_none]
          simp only [if_pos c', Option.bind_some, if_neg fun z => c ⟨c', z⟩, ← d]
        · simp only [if_neg c', ← h.dealt]
    simp only [comp_apply, hid]
    refine ⟨congrArg some (ans u), g' u, fun ℓ => by rw [cells]; rfl, fun ℓ => by rw [cells]; exact h.real ℓ,
      fun ℓ => by rw [cells]; exact h.lam ℓ, ?_⟩
    rw [e.2.2, show Prod.snd ∘ r.2.1 = Prod.snd ∘ v.1 from funext fun ℓ => by rw [comp_apply, cells]; rfl]
    exact h.pads
  · simp only [Option.map_some, Option.elim_some, lawWith_pure, pure_bind, PMF.pure_map]
    erw [PMF.pure_map]
    refine Coupled.pure ⟨congrArg some (ans u), g' u, fun ℓ => ?_, h.real, h.lam, h.pads⟩
    rw [h.dealt]
    refine Eq.trans ?_ (dealtAt_update ..).symm
    by_cases c : ℓ.1 = id
    · simp only [dealtAt, c, hp, hu, Option.bind_some, if_true]; rfl
    · exact (if_neg c).symm
theorem tie (x : CoinOp Γ ⊕ Rest Γ) : Exact (After C) (lawWith (base C true set) (coinLayer (R := Rest.Ans) C split x s) b)
    (lawWith (celled C set split) (guards C x s') v) := by
  rcases x with x | x
  · cases x
    · exact tie_make g h _ _ _ _ _
    · exact tie_take g h _ _ _ _
    · exact tie_touch g h _ _ _ _
    · exact tie_share g h _ _ _
    · exact tie_link g h _ _ _
    · refine Coupled.pure ⟨?_, g, h⟩
      simp only [g.coins]; cases s.coins _ <;> rfl
  · simp only [coinLayer, guards, lawWith_map, lawWith_call]
    exact (h.other x).maps fun r r' e => ⟨e.1, g, e.2⟩
end
/-- The result and the parts of the base other than the keys have one distribution, that of the middle cells. -/
theorem law_middle {α : Type} (P : Low Γ α) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    ((lawWith (base C true set) (P.serve (coinLayer C split) {}) ({ K := K }, {}, {})).map fun e => (e.1.1, e.2.2)) =
      (Store.served (fun x => base C true set (.inr x)) (Cells.onCells Prod.fst (middle C)) (P.serve (guards C) {}) (fun _ => none)
        ({ K := K }, {}, {})).map fun e => (e.1.1, e.2.2) := by
  have run := Exact.run (h := under (base C true set) (coinLayer C split)) (h' := under (celled C set split) (guards C))
    (Inv := fun a a' => Veiled C a.1 a'.1 ∧ Holds a.1 a.2 a'.2) (fun x a a' e => (tie e.1 e.2 x).maps fun _ _ z => z) P
    (s := ({}, { K := K }, {}, {})) (t := ({}, fun _ => ({}, fun _ => none), { K := K }, {}, {}))
    ⟨⟨fun _ => rfl, rfl, nofun⟩, fun _ => rfl, fun _ => rfl, nofun, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  rw [Store.served, ← drawn_same C split, lawWith_map, lawWith_serve, lawWith_serve, lawWith_serve]
  simp only [PMF.map_comp]
  exact Exact.eq (run.weaken fun r r' e => Prod.ext e.1 e.2.2.pads.rest)
end Apart
/-- **The shares in the scores may be dealt apart from the coins.** -/
theorem split : Split := fun Γ C Qa Qr D _ _ _ _ E => by
  have : ((run C Qa Qr true true false D).map fun e => (e.1.1, e.2.2)) = (run C Qa Qr true true true D).map fun e => (e.1.1, e.2.2) := by
    simp only [run, PMF.map_bind, Apart.law_middle]
  have := congrArg (fun p => (mean p fun e => ind (E e)).toReal) this
  simpa only [mean_map, odds] using this
end Glaze.Game.Hybrid
