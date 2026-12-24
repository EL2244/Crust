import MoulinUnaided.Proof.Joined.Gives
/-! # Shares add up -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Account Secrets Results prior)
open MoulinUnaided.Layout (unlisted Lab)
variable {Z : Members} {C : Finset ℕ} {R : ℕ}

theorem sumPhi {M ι : Type} [AddCommGroup M] [LinearOrder ι] (Φ : Bool → (Layout.Out → Fp) → M)
    (h : ∀ b f g, Φ b (f + g) = Φ b f + Φ false g) (S : Finset ι) (hS : S.Nonempty) (f : ι → Layout.Out → Fp)
    (p : ι → Bool) (hp : ∀ j, p j = true ↔ ∀ i ∈ S, j ≤ i) : ∑ j ∈ S, Φ (p j) (f j) = Φ true (∑ j ∈ S, f j) := by
  have z : Φ false 0 = 0 := by have := h false 0 0; simpa using this
  have add (T : Finset ι) : Φ false (∑ j ∈ T, f j) = ∑ j ∈ T, Φ false (f j) := by
    induction T using Finset.induction_on with
    | empty => simpa using z
    | insert a T ha ih => rw [sum_insert ha, sum_insert ha, h, ih]
  have m := S.min'_mem hS
  rw [← add_sum_erase S _ m, ← add_sum_erase S f m, h, add]
  congr 1
  · rw [(hp _).2 fun i hi => S.min'_le i hi]
  · refine sum_congr rfl fun j hj => ?_
    rw [Bool.eq_false_iff.2 fun x => (mem_erase.1 hj).1 (le_antisymm ((hp j).1 x _ m) (S.min'_le j (mem_erase.1 hj).2))]

theorem on_sum {ι : Type} (f : Engine.Form) (T : Finset ι) (x : ι → Engine.Var → Fp) : f.on (∑ o ∈ T, x o) = ∑ o ∈ T, f.on (x o) := by
  simp only [Engine.Form.on, Finset.sum_apply, mul_sum]; exact sum_comm
theorem on_zero (f : Engine.Form) : f.on 0 = 0 := by simp [Engine.Form.on]
attribute [local irreducible] Engine.Form.on

theorem unlisted_sum {ι α κ : Type} [Fintype ι] (l : List α) (S : Finset κ) (g : κ → α → Fp) (G : α → Fp) (h : ∀ x, ∑ j ∈ S, g j x = G x) :
    ∑ j ∈ S, (unlisted (l.map (g j)) : ι → Fp) = unlisted (l.map G) := funext fun i => by
  simp only [Finset.sum_apply, unlisted, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[(Fintype.equivFin ι i).val]? with
  | none => simp only [Option.map_none, Option.getD_none, sum_const_zero]
  | some f => exact h f
theorem sumOne {G : Engine.Setup} (a : Account G) (u : Secrets) (hh : a.h ∈ a.t.old) (hz : ∀ j ∉ a.t.old, a.σ (some j) = 0) (h0 : a.σ none = 0)
    (f : Engine.Form) : ∑ j ∈ a.t.old, Engine.share a.t.old j (a.name u f) = f.on (a.L.exact u.1) + f.2 := by
    have e (j) : Engine.share a.t.old j (a.name u f) = f.on (if some j = some a.h then a.L.exact u.1 - ∑ o' with o' ≠ some a.h, a.σ o' else a.σ (some j)) +
      if ∀ i ∈ a.t.old, j ≤ i then f.2 else 0 := by rw [Account.name, share_mk]
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← add_sum_erase _ _ hh, if_pos rfl, on_sub, on_sum, sum_congr rfl fun j hj =>
        congrArg f.on (if_neg fun x => (mem_erase.1 hj).1 (Option.some.inj x))]
      have : ∑ o' with o' ≠ some a.h, f.on (a.σ o') = ∑ j ∈ a.t.old.erase a.h, f.on (a.σ (some j)) := by
        refine Eq.trans ?_ (sum_map (a.t.old.erase a.h) Function.Embedding.some fun o => f.on (a.σ o))
        refine (sum_subset (fun o ho => ?_) fun o ho no => ?_).symm
        · obtain ⟨j, hj, rfl⟩ := mem_map.1 ho
          exact mem_filter.2 ⟨mem_univ _, fun x => (mem_erase.1 hj).1 (Option.some.inj x)⟩
        · rcases o with _ | j
          · rw [h0, on_zero]
          · by_cases hj : j ∈ a.t.old
            · exact absurd (mem_map.2 ⟨j, mem_erase.2 ⟨fun x => (mem_filter.1 ho).2 (congrArg some x), hj⟩, rfl⟩) no
            · rw [hz j hj, on_zero]
      rw [this, sub_add_cancel]
    · have m := a.t.old.min'_mem ⟨_, hh⟩
      rw [← add_sum_erase _ _ m, if_pos fun i hi => a.t.old.min'_le i hi, sum_eq_zero fun j hj => if_neg fun x =>
        (mem_erase.1 hj).1 (le_antisymm (x _ m) (a.t.old.min'_le j (mem_erase.1 hj).2)), add_zero]
theorem sumShares (a : Account (Z.setup C R)) (u out) (ok : a.Ok out) (h0 : a.σ none = 0) :
    ∑ j ∈ a.t.old, (unlisted ((a.entry u out).shares j) : Layout.Out → Fp) = vals a u out :=
  unlisted_sum _ _ _ _ (sumOne a u (mem_sdiff.1 ok.2.2.2.1).1 (fun j hj => (ok.2.2.2.2.1 j hj).1) h0)

theorem hub_zero (v : Entry) (coins) (a : Account (Z.setup C R)) (u out) (hZ : Z.Ok C) (hc : Engine.Consistent layout coins a u out)
    (h0 : a.σ none = 0) : (names v a u out).keying none = 0 ∧ (names v a u out).batch none = 0 := by
  obtain ⟨ρ, hρ⟩ := old_on hc.2.1.2.1
  have ne : a.t.old.Nonempty := ⟨_, (mem_sdiff.1 hc.2.1.2.2.2.1).1⟩
  have inj : Set.InjOn Z.card a.t.old := (card_mono hZ ρ).injOn.mono (coe_subset.2 hρ)
  constructor
  · simp only [names]
    rw [sum_image inj, sum_congr rfl fun j hj => by rw [member_card hZ hρ hj, Option.elim_some],
      sumPhi (keyingOf · a.t _) (keyingOf_add · a.t _) _ ne _ _ (fun j => decide_eq_true_iff), sumShares a u out hc.2.1 h0, sub_self]
  · simp only [names]
    rw [sum_image inj, sum_congr rfl fun j hj => by rw [member_card hZ hρ hj, Option.elim_some],
      sumPhi (batchOf · a.t _) (batchOf_add · a.t _) _ ne _ _ (fun j => decide_eq_true_iff), sumShares a u out hc.2.1 h0, sub_self]
theorem on_curve (a : Account (Z.setup C R)) (u : Secrets) (sh) {ρ} (hρ : a.t.to = some ρ) : ∃ c : ℕ → Dealt, ∀ j, a.off j = 0 →
    let x := rank (Z.com (Z.home j)).parties (Z.card j)
    dealtOf a.t sh (a.holds u j) = dealtOf a.t sh (a.zero u) +
      ∑ e ∈ range (Z.T ρ - 1), ((x : Fp) ^ (e + 1) • (c e).1, (x : Fq) ^ (e + 1) • (c e).2) := by
  let O := insert none (a.t.old.image some)
  let c₁ (e : ℕ) : Box.Auth Fp := fun p => ∑ o ∈ O, Engine.nth (a.loose u o).1 e ((Sum.inl p : Box.Place).map Layout.spotNo id)
  let c₂ (e : ℕ) : Engine.Low → Fq := fun l => ∑ o ∈ O, Engine.nth (a.loose u o).2.1 e l
  refine ⟨fun e => (auth (c₁ e), Join.upMv (c₂ e)), fun j hj => ?_⟩
  have d (o i) : a.dealt u o i = (fun p => (a.name u (Engine.base a.L a.t p)).1 o + ∑ e ∈ range (Z.T ρ - 1),
      i.elim 0 Engine.node ^ (e + 1) * Engine.nth (a.loose u o).1 e p, fun l => ((a.loose u o).2.2 l : Fq) +
        ∑ e ∈ range (Z.T ρ - 1), i.elim 0 Engine.nodeq ^ (e + 1) * Engine.nth (a.loose u o).2.1 e l) := by rw [Account.dealt, hρ]; rfl
  generalize a.name u = nm at d
  have h1 (p) : (a.holds u j).1 p = (a.zero u).1 p + ∑ e ∈ range (Z.T ρ - 1), Engine.node j ^ (e + 1) * ∑ o ∈ O, Engine.nth (a.loose u o).1 e p := by
    simp only [Account.holds, Account.zero, hj, add_zero, Prod.fst_sum, Finset.sum_apply, d, Option.elim_some, Option.elim_none, sum_add_distrib,
      zero_pow (Nat.succ_ne_zero _), zero_mul, sum_const_zero, mul_sum]
    exact congrArg _ sum_comm
  have h2 (l) : (a.holds u j).2 l = (a.zero u).2 l + ∑ e ∈ range (Z.T ρ - 1), Engine.nodeq j ^ (e + 1) * c₂ e l := by
    simp only [Account.holds, Account.zero, hj, add_zero, Prod.snd_sum, Finset.sum_apply, d, Option.elim_some, Option.elim_none, sum_add_distrib,
      zero_pow (Nat.succ_ne_zero _), zero_mul, sum_const_zero, mul_sum, c₂]
    exact congrArg _ sum_comm
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum]
    refine Eq.trans (congrArg auth (funext fun p => ?_)) ((auth_add _ (∑ e ∈ range (Z.T ρ - 1), Engine.node j ^ (e + 1) • c₁ e)).trans
      (congrArg _ ((map_sum authEquiv _ _).trans (sum_congr rfl fun e _ => auth_smul ..))))
    simp only [Join.upPlaces, h1, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c₁]
    exact add_right_comm _ _ _
  · rw [Prod.snd_add, Prod.snd_sum]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [dealtOf, Join.upMv, h2, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; rfl
    · simp only [dealtOf, Join.upMv, h2, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; rfl
theorem addsUp : AddsUp := fun _ _ _ v coins a u out hZ hc => ⟨hub_zero v coins a u out hZ hc, fun _ hρ => on_curve a u _ hρ⟩
end MoulinUnaided.Joined
