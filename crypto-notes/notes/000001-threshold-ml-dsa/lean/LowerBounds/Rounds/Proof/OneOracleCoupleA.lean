import LowerBounds.Rounds.Proof.OneOracleSearchRun
/-! # The birthday forger on one oracle wins where the family's forger wins

On a member `r = (Bk, Fm)` of the family, with drawn digests `ν` and messages `Fm ∘ ν`, the real table plants each digest.
Where the set-up, the lists and the sessions read no digest input of another drawn message, no session was held on a
target message, and the target's stream suffices, a win of the family's forger is a win on the standard's verifier. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D : ℕ)

/-- The event of `success`. -/
def realWin (F : Finset (Fin n)) {m m' : ℕ} (Ms : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl) (ω : Ω)
    (O : Input ℓ → Answer nb) : Prop :=
  let s := (S.setup ω).run O
  let v := S.view F s.1
  ∃ i u y σ, (S.search X₀ b c₀ T D F Ms π v).run O = some (i, u, y) ∧
    (S.session (Ms (.inl i)) (fun _ _ => True) s.1.2 D).run O = some σ ∧
    Ms (.inr u) ≠ Ms (.inl i) ∧ Ms (.inr u) ∉ s.2 ∧
    Accepts (shake X₀ O) b s.1.1 (Ms (.inr u)) (y, T.conv v ((chalCall X₀ b c₀ σ.1).run O, σ.2))

theorem success_eq [Fintype Ω] [Fintype Cl] (F : Finset (Fin n)) (m m' : ℕ) :
    S.success X₀ b c₀ T D F m m' = pr fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Input ℓ → Answer nb) =>
      S.realWin X₀ b c₀ T D F x.1 x.2.1 x.2.2.1 x.2.2.2 := rfl

/-- The set-up reads no digest input of the drawn messages. -/
def setupClear (r : Fam ℓ nb) (ω : Ω) (H : Str 64 → W1 → Str 48) {ι : Type} (Ms : ι → Str 64) : Prop :=
  ∀ x ∈ ((S.setup ω).tr (merge r.1 H)).map Prod.fst, ∀ k, x.1 ≠ dInB (trOf r.1 (S.famSetup r ω H).1.1) (Ms k)

/-- No list and no session on a request reads the digest input of another drawn message, on the family's table. -/
def runsClear (F : Finset (Fin n)) (r : Fam ℓ nb) (ω : Ω) (H : Str 64 → W1 → Str 48) {m m' : ℕ}
    (ν : Fin m ⊕ Fin m' → Str 64) : Prop :=
  let s := S.famSetup r ω H
  ∀ i, ∀ k, k ≠ .inl i →
    (∀ e ∈ (S.rawList T D F (S.view F s.1) (r.2 (ν (.inl i))) (ν (.inl i))).tr (merge (famTable r s.1.1 (ν (.inl i))) H),
      e.1.1 ≠ dInB (trOf r.1 s.1.1) (r.2 (ν k))) ∧
    ∀ e ∈ (S.session (r.2 (ν (.inl i))) (fun _ _ => True) s.1.2 D).tr (merge (famTable r s.1.1 (ν (.inl i))) H),
      e.1.1 ≠ dInB (trOf r.1 s.1.1) (r.2 (ν k))

/-- No session was held on a target message, and each target's stream suffices. -/
def targetsClear (F : Finset (Fin n)) (r : Fam ℓ nb) (ω : Ω) (H : Str 64 → W1 → Str 48) {m m' : ℕ}
    (ν : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl) : Prop :=
  let s := S.famSetup r ω H
  ∀ u, r.2 (ν (.inr u)) ∉ s.2 ∧
    sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b (H (ν (.inr u)) (T.target (S.view F s.1) (π u))).1 ≠ none

theorem trOf_merge (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk : Pk) : trOf (merge Bk H) pk = trOf Bk pk := by
  unfold trOf call
  split_ifs with h
  · simp only [Tree.run, merge]
    rw [asPoint_none (by simp [pk.2, w1Len65])]
  · rfl

variable {D}

theorem plant_off {ι : Type} (Bk : Input ℓ → Answer nb) (pk : Pk) (Ms ν : ι → Str 64) (x : Input ℓ)
    (h : ∀ k, x.1 ≠ dInB (trOf Bk pk) (Ms k)) : plant Bk pk Ms ν x = Bk x := by
  unfold plant
  rw [dif_neg]
  rintro ⟨k, hk⟩
  exact h k hk.symm

theorem merge_plant_off {ι : Type} (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk : Pk) (Ms ν : ι → Str 64)
    (x : Input ℓ) (h : ∀ k, x.1 ≠ dInB (trOf Bk pk) (Ms k)) : merge (plant Bk pk Ms ν) H x = merge Bk H x := by
  unfold merge
  rw [plant_off Bk pk Ms ν x h]

/-- **A win of the family's forger is a real win.** -/
theorem real_of_fam (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb)
    (F : Finset (Fin n)) (hF : F ∈ S.sets f) {m m' : ℕ} (ν : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl) (ω : Ω)
    (H : Str 64 → W1 → Str 48) (hM : Injective (r.2 ∘ ν)) (hs : S.setupClear r ω H (r.2 ∘ ν))
    (hr : S.runsClear T D F r ω H ν) (ht : S.targetsClear X₀ b T F r ω H ν π)
    (hw : (famA b c₀ hB r F).Wins (Whole.birthday (S.famΛ b c₀ hℓ hnb hB r F hF) T ν π) ω H) :
    S.realWin X₀ b c₀ T D F (r.2 ∘ ν) π ω (merge (plant r.1 (S.famSetup r ω H).1.1 (r.2 ∘ ν) ν) H) := by
  set s := S.famSetup r ω H with hsdef
  set pk := s.1.1 with hpk
  set O := merge (plant r.1 pk (r.2 ∘ ν) ν) H with hO
  -- the set-up runs as on the family's table
  have hset := Tree.run_congr (merge r.1 H) O (S.setup ω) fun x hx =>
    (merge_plant_off r.1 H pk (r.2 ∘ ν) ν x.1 (hs x.1 (List.mem_map.2 ⟨x, hx, rfl⟩))).symm
  have hs' : (S.setup ω).run O = s := hset.1.symm
  obtain ⟨μ, note, σ, hp, hσ, hne, hun, hv⟩ := hw
  have hA : ((famA b c₀ hB r F).setup ω).run (uncurry H) = s := run_expose _ _ _
  simp only [hA] at hp hσ hne hun hv
  change ((Whole.birthday (S.famΛ b c₀ hℓ hnb hB r F hF) T ν π).pick (S.view F s.1)).run (uncurry H) = some (μ, note)
    at hp
  -- the lists read as on the family's tables, so the search picks as the family's forger picks
  have hL : ∀ i, ∀ e ∈ (S.rawList T D F (S.view F s.1) (r.2 (ν (.inl i))) (ν (.inl i))).tr O, ∀ k, k ≠ .inl i →
      e.1.1 ≠ dInB (trOf r.1 (S.view F s.1).1) (r.2 (ν k)) := by
    intro i e he k hk
    have same := Tree.run_congr (merge (famTable r pk (ν (.inl i))) H) O
      (S.rawList T D F (S.view F s.1) (r.2 (ν (.inl i))) (ν (.inl i))) fun x hx =>
        (merge_plant_one r.1 H pk (r.2 ∘ ν) ν hM (.inl i) x.1 fun k' hk' => (hr i k' hk').1 x hx).symm
    rw [← same.2] at he
    exact (hr i k hk).1 e he
  obtain ⟨i, u, hsearch, rfl, hn1, hn2⟩ := S.search_of_pick X₀ b c₀ T hℓ hnb hB r F hF ν hM π (S.view F s.1) H hL hp
  have hstr : streamsOf O = streamsOf r.1 := streamsOf_real r.1 H pk (r.2 ∘ ν) ν
  have hpts : points O = H := points_merge (by omega) (by omega) _ H
  have hdig : digest (shake X₀ O) pk ((r.2 ∘ ν) (.inr u)) = ν (.inr u) := by
    rw [hO, ← plant_merge]; exact digest_plant hℓ hnb X₀ _ pk _ ν hM (.inr u)
  have hc : (chalCall X₀ b c₀ σ.1).run O = chalOf (withStream X₀ (streamsOf r.1)) b c₀ σ.1 := by
    rw [chalCall_run (by omega), hstr]
  unfold realWin
  simp only [hs']
  refine ⟨i, u, note.2, σ, hsearch, ?_, hM.ne (by simp), (ht u).1, ?_⟩
  · -- the session runs as on the family's table
    have h1 : ((famA b c₀ hB r F).session s (ν (.inl i))).run (uncurry H) =
        (S.session (r.2 (ν (.inl i))) (fun _ _ => True) s.1.2 D).run (merge (famTable r s.1.1 (ν (.inl i))) H) := by
      simp only [famA, Tree.run_relabel, comp_id]; exact run_expose _ _ _
    rw [h1] at hσ
    rw [← hσ]
    exact (Tree.run_congr (merge (famTable r s.1.1 (ν (.inl i))) H) O _ fun x hx =>
      (merge_plant_one r.1 H pk (r.2 ∘ ν) ν hM (.inl i) x.1 fun k hk => (hr i k hk).2 x hx).symm).1.symm
  · refine accept_of_valid X₀ O hℓ b c₀ pk _ _ ?_ ?_
    · rw [ballFmt_shake X₀ O (by omega), hstr, hpts, hdig, hc, ← hn1]
      exact hv
    · rw [sib_shake X₀ O (by omega), hstr, hn2]
      exact (ht u).2

end Signer
end LowerBounds.Rounds
