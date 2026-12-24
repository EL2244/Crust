import LowerBounds.Rounds.Proof.OneOracleListing
import LowerBounds.Rounds.Proof.OneOracleTables
/-! # The search on one oracle, run against the search of the family

On a table with the drawn digests planted, the real search finds the digests of its messages, lists what the family's
lister lists, and hashes the targets that the family's forger hashes. So it picks the same request and target, as long as
no list reads the digest input of another drawn message. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

theorem chalCall_run (hℓ : 48 ≤ ℓ) (X₀ : Xof) (b : Bound) (c₀ : Chal) (O : Input ℓ → Answer nb) (y : Str 48) :
    (Signer.chalCall X₀ b c₀ y).run O = chalOf (withStream X₀ (streamsOf O)) b c₀ y := by
  have hy : y.1.length ≤ ℓ := by rw [y.2]; exact hℓ
  simp only [Signer.chalCall, Tree.run_map, run_call O _ hy]
  unfold chalOf
  rw [sib_congr (X' := withStream X₀ (streamsOf O)) b y.1 fun k => ?_]
  simp [Xof.h, withStream, y.2, streamsOf, hℓ]

theorem digestCall_run (hℓ : 130 ≤ ℓ) (O : Input ℓ → Answer nb) (tr M : Str 64) :
    (Signer.digestCall tr M).run O = (O ⟨dInB tr M, by rw [dInB_length]; exact hℓ⟩).first 64 := by
  simp only [Signer.digestCall, Tree.run_map]
  rw [run_call O _ (by rw [show tr.1 ++ [0, 0] ++ M.1 = dInB tr M from rfl, dInB_length]; exact hℓ)]
  rfl

/-- Away from the digest inputs of the other messages, planting all digests is planting one. -/
theorem plant_one {ι : Type} (Bk : Input ℓ → Answer nb) (pk : Pk) (Ms ν : ι → Str 64) (hM : Injective Ms) (i : ι)
    (x : Input ℓ) (hx : ∀ k, k ≠ i → x.1 ≠ dInB (trOf Bk pk) (Ms k)) :
    plant Bk pk Ms ν x = plant Bk pk (fun _ : Unit => Ms i) (fun _ => ν i) x := by
  by_cases h : x.1 = dInB (trOf Bk pk) (Ms i)
  · rw [plant_at Bk pk Ms ν hM i x h, plant_at Bk pk (fun _ : Unit => Ms i) (fun _ => ν i) (fun _ _ _ => rfl) () x h]
  · unfold plant
    rw [dif_neg, dif_neg]
    · rintro ⟨_, e⟩; exact h e.symm
    · rintro ⟨k, e⟩
      by_cases hk : k = i
      · exact h (hk ▸ e.symm)
      · exact hx k hk e.symm

theorem merge_plant_one {ι : Type} (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk : Pk) (Ms ν : ι → Str 64)
    (hM : Injective Ms) (i : ι) (x : Input ℓ) (hx : ∀ k, k ≠ i → x.1 ≠ dInB (trOf Bk pk) (Ms k)) :
    merge (plant Bk pk Ms ν) H x = merge (plant Bk pk (fun _ : Unit => Ms i) (fun _ => ν i)) H x := by
  unfold merge
  rw [plant_one Bk pk Ms ν hM i x hx]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D : ℕ)

theorem list_run (hℓ : 130 ≤ ℓ) (F : Finset (Fin n)) (v : Pk × (Fin n → St)) (tr M : Str 64) (O : Input ℓ → Answer nb) :
    (S.list X₀ b c₀ T D F v tr M).run O = ((S.rawList T D F v M ((digestCall tr M).run O)).run O).map
      fun e => (e.1, chalOf (withStream X₀ (streamsOf O)) b c₀ e.2) := by
  simp only [list, rawList, Tree.run_bind, Tree.run_map, Tree.run_all, chalCall_run (show 48 ≤ ℓ by omega)]
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem trOf_real (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk pk' : Pk) {ι : Type} (Ms ν : ι → Str 64) :
    trOf (merge (plant Bk pk Ms ν) H) pk' = trOf Bk pk' := by
  rw [← plant_merge, trOf_plant]
  unfold trOf call
  split_ifs with h
  · simp only [Tree.run, merge]
    rw [asPoint_none (by simp [pk'.2, w1Len65])]
  · rfl

theorem digest_real (hℓ : 130 ≤ ℓ) (h64 : 64 ≤ nb) (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk : Pk)
    {ι : Type} (Ms ν : ι → Str 64) (hM : Injective Ms) (k : ι) :
    (digestCall (trOf Bk pk) (Ms k)).run (merge (plant Bk pk Ms ν) H) = ν k := by
  rw [digestCall_run hℓ]
  have hx : asPoint (ℓ := ℓ) ⟨dInB (trOf Bk pk) (Ms k), by rw [dInB_length]; exact hℓ⟩ = none :=
    asPoint_none (by rw [dInB_length, w1Len65]; decide)
  simp only [merge, hx]
  rw [plant_at Bk pk Ms ν hM k _ rfl]
  exact first_splice _ _ h64

theorem streamsOf_real (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk : Pk) {ι : Type} (Ms ν : ι → Str 64) :
    streamsOf (merge (plant Bk pk Ms ν) H) = streamsOf Bk := by
  rw [streamsOf_merge, streamsOf_plant]

theorem points_real (h832 : 832 ≤ ℓ) (h48 : 48 ≤ nb) (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (μ : Str 64)
    (w : W1) : ((merge Bk H) ⟨μ.1 ++ w.1, by simp [μ.2, w.2, w1Len65]; omega⟩).first 48 = H μ w := by
  have := congrFun (congrFun (points_merge h832 h48 Bk H) μ) w
  rw [← this]
  simp only [points]
  rw [run_call _ _ (by simp [μ.2, w.2, w1Len65]; omega)]

variable {D}

/-- The lists agree: the real list of a request is the family's list, each entry with its challenge. -/
theorem list_agrees (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb)
    (F : Finset (Fin n)) (hF : F ∈ S.sets f) {ι : Type} (ν : ι → Str 64) (hM : Injective (r.2 ∘ ν))
    (v : Pk × (Fin n → St)) (H : Str 64 → W1 → Str 48) (i : ι)
    (hL : ∀ e ∈ (S.rawList T D F v (r.2 (ν i)) (ν i)).tr (merge (plant r.1 v.1 (r.2 ∘ ν) ν) H), ∀ k, k ≠ i →
      e.1.1 ≠ dInB (trOf r.1 v.1) (r.2 (ν k))) :
    (S.list X₀ b c₀ T D F v (trOf r.1 v.1) (r.2 (ν i))).run (merge (plant r.1 v.1 (r.2 ∘ ν) ν) H) =
      (((S.famΛ b c₀ hℓ hnb hB r F hF).prog v (ν i)).run (uncurry H)).map
        fun e => (e.1, chalOf (withStream X₀ (streamsOf r.1)) b c₀ e.2) := by
  have hd := digest_real (by omega) hnb r.1 H v.1 (r.2 ∘ ν) ν hM i
  simp only [comp_apply] at hd
  rw [list_run S X₀ b c₀ T D (by omega), hd, streamsOf_real]
  congr 1
  change _ = (expose (famTable r v.1 (ν i)) (S.rawList T D F v (r.2 (ν i)) (ν i))).run (uncurry H)
  rw [run_expose]
  refine (Tree.run_congr _ _ _ fun e he => ?_).1
  -- the two tables differ only at the digest inputs of the other drawn messages
  exact merge_plant_one r.1 H v.1 (r.2 ∘ ν) ν hM i e.1 (hL e he)


/-- **The search picks as the family's forger picks.** -/
theorem search_of_pick (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb)
    (F : Finset (Fin n)) (hF : F ∈ S.sets f) {m m' : ℕ} (ν : Fin m ⊕ Fin m' → Str 64) (hM : Injective (r.2 ∘ ν))
    (π : Fin m' → Cl) (v : Pk × (Fin n → St)) (H : Str 64 → W1 → Str 48)
    (hL : ∀ i, ∀ e ∈ (S.rawList T D F v (r.2 (ν (.inl i))) (ν (.inl i))).tr (merge (plant r.1 v.1 (r.2 ∘ ν) ν) H),
      ∀ k, k ≠ .inl i → e.1.1 ≠ dInB (trOf r.1 v.1) (r.2 (ν k)))
    {μ : Str 64} {note : Str 64 × Str 48}
    (h : ((Whole.birthday (S.famΛ b c₀ hℓ hnb hB r F hF) T ν π).pick v).run (uncurry H) = some (μ, note)) :
    ∃ i u, (S.search X₀ b c₀ T D F (r.2 ∘ ν) π v).run (merge (plant r.1 v.1 (r.2 ∘ ν) ν) H) = some (i, u, note.2) ∧
      μ = ν (.inl i) ∧ note.1 = ν (.inr u) ∧ note.2 = H (ν (.inr u)) (T.target v (π u)) := by
  simp only [Whole.birthday, Tree.run_bind, Tree.run_map, Tree.run_all] at h
  simp only [search, Tree.run_bind, Tree.run_map, Tree.run_all]
  set O := merge (plant r.1 v.1 (r.2 ∘ ν) ν) H with hO
  have htr : ((Tree.run O (call v.1.1)).first 64 : Str 64) = trOf r.1 v.1 := trOf_real r.1 H v.1 v.1 (r.2 ∘ ν) ν
  have hl : ∀ i, Tree.run O (S.list X₀ b c₀ T D F v (trOf r.1 v.1) ((r.2 ∘ ν) (.inl i))) =
      (((S.famΛ b c₀ hℓ hnb hB r F hF).prog v (ν (.inl i))).run (uncurry H)).map
        fun e => (e.1, chalOf (withStream X₀ (streamsOf r.1)) b c₀ e.2) := fun i =>
    list_agrees S X₀ b c₀ T hℓ hnb hB r F hF ν hM v H (.inl i) (hL i)
  have hd : ∀ u, Tree.run O (digestCall (trOf r.1 v.1) ((r.2 ∘ ν) (.inr u))) = ν (.inr u) := fun u =>
    digest_real (by omega) hnb r.1 H v.1 (r.2 ∘ ν) ν hM (.inr u)
  have hy : ∀ u, (Tree.run O (call ((ν (.inr u)).1 ++ (T.target v (π u)).1))).first 48 =
      H (ν (.inr u)) (T.target v (π u)) := fun u => by
    rw [run_call _ _ (by simp [(ν (.inr u)).2, (T.target v (π u)).2, w1Len65]; omega)]
    exact points_real (by omega) (by omega) _ H _ _
  have hc : ∀ y, Tree.run O (chalCall X₀ b c₀ y) = chalOf (withStream X₀ (streamsOf r.1)) b c₀ y := fun y => by
    rw [chalCall_run (by omega), hO, streamsOf_real]
  simp only [htr, hl, hd, hy, hc]
  have hask : ∀ u, Tree.run (uncurry H) (Tree.ask () (ν (.inr u), T.target v (π u)) Tree.ret) =
      H (ν (.inr u)) (T.target v (π u)) := fun u => rfl
  have hchal : ((famA b c₀ hB r F).fmt v).chal = chalOf (withStream X₀ (streamsOf r.1)) b c₀ := rfl
  simp only [hask, hchal, Convert.Meets] at h
  simp only [List.mem_map, exists_exists_and_eq_and]
  split at h
  · rename_i p hp
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    refine ⟨(ofLex p).2, (ofLex p).1, ?_, rfl, by rw [← h2], by rw [← h2]⟩
    split
    · rename_i p' hp'
      have e : p' = p := Option.some_injective _ (hp'.symm.trans (Eq.trans (by congr 1) hp))
      subst e
      rw [← h2]
    · rename_i hp'
      exfalso
      have : (some p : WithTop (Fin m' ×ₗ Fin m)) = none := hp.symm.trans (Eq.trans (by congr 1) hp')
      exact Option.some_ne_none _ this
  · simp at h
end Signer
end LowerBounds.Rounds
