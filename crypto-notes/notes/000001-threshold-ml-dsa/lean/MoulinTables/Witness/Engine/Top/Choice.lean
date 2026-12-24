import MoulinTables.Witness.Engine.Top.World

/-! # Functions that give wanted streams -/
noncomputable section
namespace MoulinTables.Top
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness Opened
open scoped ENNReal

theorem chooses : Chooses := by
  intro G _ V X η most x y rid t onto keys room hη hx fair small
  obtain ⟨e⟩ : Nonempty (G.Sets × Fin most ↪ G.Dg) := Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin]; exact room)
  choose w hw using fun U => onto y.prog rid U (t U, Classical.arbitrary _)
  have miss (r : ℕ) (s : G.Str) : ∃ v : G.Tail, ¬ SeedEngine.Proof.Honest.Hits y.prog r (y.prog.coins r (0, v)) := by
    by_contra! all
    have := hits_rare (Y := V.Y) hη hx fair (.inr (.chain r rid s))
    rw [mean_congr _ fun v _ => ind_pos (all v.2), mean_const] at this
    simp only [rawChain, Bool.toNat_true, Nat.cast_one, one_mul] at this
    exact absurd this (not_le.2 small)
  choose tail ht using miss
  let R (U : G.Sets) := V.S.reach (.inl (.seed rid U))
  let key (U : G.Sets) (k : Fin (R U).keys) : G.Dg := e (U, k.castLE (keys _))
  let page (κ : G.Dg) (n : V.Y.No) : V.Y.Page :=
    if h : ∃ z : (U : G.Sets) × (k : Fin (R U).keys) × Fin ((R U).count k), κ = key z.1 z.2.1 ∧ n = (R z.1).number z.2.1 z.2.2 then
      (w h.choose.1).1 h.choose.2.1 h.choose.2.2 else Classical.arbitrary _
  have at' (U k i) : page (key U k) ((R U).number k i) = (w U).1 k i := by
    have h : ∃ z : (U : G.Sets) × (k : Fin (R U).keys) × Fin ((R U).count k), key U k = key z.1 z.2.1 ∧ (R U).number k i = (R z.1).number z.2.1 z.2.2 :=
      ⟨⟨U, k, i⟩, rfl, rfl⟩
    have same (z : (U : G.Sets) × (k : Fin (R U).keys) × Fin ((R U).count k))
        (hz : key U k = key z.1 z.2.1 ∧ (R U).number k i = (R z.1).number z.2.1 z.2.2) : (w z.1).1 z.2.1 z.2.2 = (w U).1 k i := by
      obtain ⟨U', k', i'⟩ := z
      obtain ⟨rfl, b⟩ := Prod.mk.inj (e.injective hz.1)
      obtain rfl : k = k' := Fin.ext (congrArg Fin.val b :)
      obtain rfl := ((R U).number k).injective hz.2
      rfl
    exact (dif_pos h).trans (same _ h.choose_spec)
  refine ⟨fun
    | .inl _ => rid | .inr (.chain r d s) => (d, tail r s) | .inr (.page κ n) => page κ n
    | .inr z => (V.Y.law (.inr z)).support_nonempty.some,
    update (fun _ _ => Classical.arbitrary _) rid fun U => (key U, (w U).2), fun _ => rfl, fun r _ s => ht r s, fun val hv => funext fun U => ?_⟩
  have e₁ : val (.inl (.seed rid U)) = (key U, (w U).2) := by rw [hv]; erw [update_self]
  have e₂ (τ : V.Y.Book) (hτ : ∀ κ n, τ (κ, n) = page κ n) : V.S.lengthened τ (.inl (.seed rid U)) (val _) = w U := by
    rw [e₁]; exact Prod.ext (funext fun k => funext fun i => (hτ ..).trans (at' U k i)) rfl
  exact (congrArg (fun s => (V.S.read y.prog (.seed rid U) s).1) (e₂ _ fun _ _ => rfl)).trans (congrArg Prod.fst (hw U))

end MoulinTables.Top
