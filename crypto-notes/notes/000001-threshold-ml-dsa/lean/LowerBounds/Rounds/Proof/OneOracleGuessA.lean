import LowerBounds.Rounds.Proof.OneOracleEvents
import LowerBounds.Rounds.Proof.Omitted
import LowerBounds.Rounds.Proof.FreshOmitted
/-! The omitted query on the one oracle, pointwise. A session of the family signs at `w`, and only the coordinator queries
`(μ, w)`. Plant the digests of two messages, and exchange the hash values of the rows `μ` and `μ'` at `w`. On that table
some forger with a guess, as `Signer.guess` defines it, signs the second message, unless a run on one table reads what
the planting or the exchange changed. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {ℓ nb : ℕ} {L A : Type}

theorem expose_merge (B : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) :
    ∀ P : Tree L (Input ℓ) (Answer nb) A, expose (merge B H) P = expose B P
  | .ret _ => rfl
  | .ask l x k => by
    cases hx : asPoint x with
    | some p =>
      rw [expose, expose, hx]
      simp only
      congr 1
      funext y
      rw [expose_merge]
      simp [merge, hx, splice_splice]
    | none =>
      rw [expose, expose, hx]
      simp only
      rw [expose_merge]
      simp [merge, hx]

/-- The hash values of the rows `μ` and `μ'` exchanged at `w`. -/
def xch (w : W1) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48) : Str 64 → W1 → Str 48 := fun ν x =>
  if ν = μ ∧ x = w then H μ' w else if ν = μ' ∧ x = w then H μ w else H ν x

theorem xch_invol (w : W1) (μ μ' : Str 64) : Involutive (xch w μ μ') := by
  intro H
  funext ν x
  unfold xch
  split_ifs <;> simp_all

theorem xch_off (w : W1) (μ μ' : Str 64) (H : Str 64 → W1 → Str 48) (ν : Str 64) (x : W1)
    (h : ¬(ν = μ ∧ x = w) ∧ ¬(ν = μ' ∧ x = w)) : xch w μ μ' H ν x = H ν x := by
  simp [xch, h.1, h.2]

theorem pair_inj {α : Type} {a a' : α} (h : a ≠ a') : Injective ![a, a'] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem point_len_ne {x : Input ℓ} {p : Str 64 × W1} (h : asPoint x = some p) : x.1.length ≠ 130 := by
  rw [asPoint_some h, List.length_append, p.1.2, p.2.2, w1Len65]; decide

/-- Two planted messages agree with one away from the digest input of the second. -/
theorem plant_two (Bk : Input ℓ → Answer nb) (pk : Pk) (M M' μ μ' : Str 64) (hM : M ≠ M') (x : Input ℓ)
    (hx : x.1 ≠ dInB (trOf Bk pk) M') :
    plant Bk pk ![M, M'] ![μ, μ'] x = plant Bk pk (fun _ : Unit => M) (fun _ => μ) x := by
  have inj : Injective ![M, M'] := pair_inj hM
  by_cases h : x.1 = dInB (trOf Bk pk) M
  · rw [plant_at Bk pk ![M, M'] ![μ, μ'] inj 0 x h, plant_at Bk pk (fun _ : Unit => M) (fun _ => μ)
      (fun _ _ _ => rfl) () x h]
    rfl
  · unfold plant
    rw [dif_neg, dif_neg]
    · rintro ⟨i, hi⟩; exact h hi.symm
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact h hi.symm
      · exact hx hi.symm

namespace Signer
variable {n : ℕ} {Ω St Msg Cl : Type} [Inhabited St] (S : Signer n ℓ nb Ω St Msg)

/-- The output of the session depends on useful steps alone. -/
theorem guess_useful_out (D : ℕ) (M : Str 64) (st : Fin n → St) (O : Input ℓ → Answer nb) :
    (S.session M (S.net.Useful D) st D).run O = (S.session M (fun _ _ => True) st D).run O := by
  have hc : S.net.Useful D D S.net.coord := by simp [Network.Useful]
  have t := ((S.net.cone M O (A' := fun _ _ => True) (st := st) (st' := st) (J := fun _ => False)
    (S.net.closed_useful D) (fun _ _ _ => trivial) (fun _ _ => rfl) (fun _ _ h => h.elim) D _ hc).turn S.net M O
    (fun _ _ _ => trivial) (fun _ _ h => h.elim) hc).2.1 not_false
  simp only [session, Tree.run_map]
  change S.out ((S.net.cfg M O _ st (D + 1)).st _) = S.out ((S.net.cfg M O _ st (D + 1)).st _)
  rw [Network.cfg_succ, Network.cfg_succ]
  exact congrArg S.out t

variable (X₀ : Xof) (b : Bound) (c₀ : Chal) (D : ℕ)

/-- The forger with guess `t` wins on `(M, M', ω, O)`, as in `Signer.guess`, and its signature lands at `w`. -/
def guessAt (t : ℕ) (w : W1) (M M' : Str 64) (ω : Ω) (O : Input ℓ → Answer nb) : Prop :=
  let X := shake X₀ O
  let s := (S.setup ω).run O
  let μ := digest X s.1.1 M
  ∃ σ, redirect (· ≠ S.coord) (points O μ) (points O (digest X s.1.1 M')) t
      (onRow μ (points O) (expose O (S.session M (S.net.Useful D) s.1.2 D))) = some σ ∧
    M' ≠ M ∧ M' ∉ s.2 ∧ Accepts X b s.1.1 M' σ ∧
    (ballFmt (shake X₀ O) b c₀ s.1.1.1).Lands (points O (digest X s.1.1 M')) (some σ) w

variable {X₀ b c₀ D}

/-- **Pointwise omitted query.** Let the family's session on `M`, with the digest of `M` planted as `μ`, sign at `w`, with
a stream that suffices, and let only the coordinator query `(μ, w)` in useful steps. Let neither the set-up nor that run
read the points of the row `μ'` or the digest input of `M'`, nor the set-up those of the row `μ` or the digest input of
`M`, and let `M'` not be held. Then on the table with both digests planted and the rows `μ` and `μ'` exchanged at `w`,
some forger with a guess signs `M'` at `w`. -/
theorem real_of_lone (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {Cl : Type} {T : Move (Pk × (Fin n → St)) Cl} {f Q q K : ℕ}
    (hB : S.Bounded X₀ T D f Q q K) (Bk : Input ℓ → Answer nb) (M M' μ μ' : Str 64) (ω : Ω)
    (H : Str 64 → W1 → Str 48) (w : W1) (σ : Str 48 × Bytes) (s : (Pk × (Fin n → St)) × List (Str 64))
    (hs : (S.setup ω).run (merge Bk H) = s) (hμ : μ ≠ μ') (hM : M ≠ M')
    (hset : ∀ e ∈ (S.setup ω).tr (merge Bk H), (∀ p, asPoint e.1 = some p → p.1 ≠ μ ∧ p.1 ≠ μ') ∧
      e.1.1 ≠ dInB (trOf Bk s.1.1) M ∧ e.1.1 ≠ dInB (trOf Bk s.1.1) M')
    (hsess : ∀ e ∈ (S.session M (S.net.Useful D) s.1.2 D).tr
        (merge (plant Bk s.1.1 (fun _ : Unit => M) (fun _ => μ)) H),
      (∀ p, asPoint e.1 = some p → p.1 ≠ μ') ∧ e.1.1 ≠ dInB (trOf Bk s.1.1) M')
    (hheld : M' ∉ s.2)
    (hrun : (S.session M (S.net.Useful D) s.1.2 D).run (merge (plant Bk s.1.1 (fun _ : Unit => M) (fun _ => μ)) H) =
      some σ)
    (hl : (ballFmt (withStream X₀ (streamsOf Bk)) b c₀ s.1.1.1).Lands (H μ) (some σ) w)
    (hsib : sampleInBall ml65 (withStream X₀ (streamsOf Bk)) b σ.1.1 ≠ none)
    (hhon : ∀ e ∈ (S.session M (S.net.Useful D) s.1.2 D).tr
        (merge (plant Bk s.1.1 (fun _ : Unit => M) (fun _ => μ)) H), asPoint e.1 = some (μ, w) → e.2 = S.coord) :
    ∃ t ≤ q, S.guessAt X₀ b c₀ D t w M M' ω (merge (plant Bk s.1.1 ![M, M'] ![μ, μ']) (xch w μ μ' H)) := by
  have inj : Injective ![M, M'] := pair_inj hM
  have h832 : 832 ≤ ℓ := by omega
  have h48 : 48 ≤ nb := by omega
  set pk := s.1.1 with hpk
  set B := plant Bk pk (fun _ : Unit => M) (fun _ => μ) with hBdef
  set B₂ := plant Bk pk ![M, M'] ![μ, μ'] with hB₂def
  set H₁ := xch w μ μ' H with hH₁
  set O := merge B₂ H₁ with hO
  set P₀ := S.session M (S.net.Useful D) s.1.2 D with hP₀
  -- The set-up runs as before.
  have hsetup : ∀ e ∈ (S.setup ω).tr (merge Bk H), merge Bk H e.1 = O e.1 := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hset e he
    cases hx : asPoint e.1 with
    | some p =>
      obtain ⟨hp1, hp2⟩ := h1 p hx
      have hlen : e.1.1.length ≠ 130 := point_len_ne hx
      simp only [O, merge, hx, B₂, plant_of_ne _ _ _ _ _ hlen]
      rw [hH₁, xch_off w μ μ' H p.1 p.2 ⟨fun h => hp1 h.1, fun h => hp2 h.1⟩]
    | none =>
      simp only [O, merge, hx, B₂, plant]
      rw [dif_neg]
      rintro ⟨i, hi⟩
      fin_cases i
      · exact h2 hi.symm
      · exact h3 hi.symm
  obtain ⟨hsr, -⟩ := Tree.run_congr _ _ (S.setup ω) hsetup
  rw [hs] at hsr
  -- Digests and points of the real table.
  have hOp : O = plant (merge Bk H₁) pk ![M, M'] ![μ, μ'] := (plant_merge Bk H₁ pk _ _).symm
  have hdμ : digest (shake X₀ O) pk M = μ := by
    rw [hOp]; exact digest_plant hℓ hnb X₀ (merge Bk H₁) pk ![M, M'] ![μ, μ'] inj 0
  have hdμ' : digest (shake X₀ O) pk M' = μ' := by
    rw [hOp]; exact digest_plant hℓ hnb X₀ (merge Bk H₁) pk ![M, M'] ![μ, μ'] inj 1
  have hpts : points O = H₁ := points_merge h832 h48 B₂ H₁
  have hexp : expose O P₀ = expose B₂ P₀ := expose_merge B₂ H₁ P₀
  -- The run on one table that the exchange leaves alone.
  set H' := @Function.update (Str 64) (fun _ => W1 → Str 48) (fun a b => Classical.propDecidable (a = b)) H₁ μ (H μ)
    with hH'
  have hcong : ∀ e ∈ P₀.tr (merge B H), merge B H e.1 = merge B₂ H' e.1 := by
    intro e he
    obtain ⟨h1, h2⟩ := hsess e he
    cases hx : asPoint e.1 with
    | some p =>
      have hlen : e.1.1.length ≠ 130 := point_len_ne hx
      simp only [merge, hx, B, B₂, plant_of_ne _ _ _ _ _ hlen]
      congr 1
      by_cases hp : p.1 = μ
      · rw [hp, hH', @Function.update_self _ _ (fun a b => Classical.propDecidable (a = b))]
      · rw [hH', @Function.update_of_ne _ _ (fun a b => Classical.propDecidable (a = b)) _ _ hp, hH₁, xch_off w μ μ' H p.1 p.2 ⟨fun h => hp h.1, fun h => h1 p hx h.1⟩]
    | none =>
      simp only [merge, hx, B, B₂]
      exact (plant_two Bk pk M M' μ μ' hM e.1 h2).symm
  obtain ⟨hrun2, htr2⟩ := Tree.run_congr _ _ P₀ hcong
  set P' := onRow μ H₁ (expose B₂ P₀) with hP'
  have hq : (P'.tr (H μ)).length ≤ q := by
    rw [hP', tr_onRow, List.length_map]
    refine (List.length_filter_le _ _).trans ((tr_expose_length B₂ _ P₀).trans ?_)
    exact (hB.2 s.1 M _).2.1
  have hh : ∀ l, l ≠ S.coord → (w, l) ∉ P'.tr (H μ) := by
    intro l hl hm
    rw [hP', tr_onRow] at hm
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    rw [tr_expose] at he1
    obtain ⟨e₀, he₀, hmap⟩ := List.mem_filterMap.1 he1
    rw [← htr2] at he₀
    cases hx : asPoint e₀.1 with
    | none => simp [hx] at hmap
    | some p =>
      simp only [hx, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      simp only [decide_eq_true_eq] at he2
      obtain ⟨hw1, hw2⟩ := Prod.mk.inj hee
      have : p = (μ, w) := Prod.ext he2 hw1
      exact hl (hw2 ▸ hhon e₀ he₀ (hx.trans (congrArg some this)))
  obtain ⟨t, ht, Hred⟩ := redirect_eq (· ≠ S.coord) (H μ) w P' q (List.countP_le_length.trans hq) hh
  have h1 : ∀ x, x ≠ w → H₁ μ x = H μ x := fun x hx =>
    xch_off w μ μ' H μ x ⟨fun h => hx h.2, fun h => hμ h.1⟩
  have h2 : H₁ μ' w = H μ w := by simp [hH₁, xch, hμ.symm]
  have hred : redirect (· ≠ S.coord) (H₁ μ) (H₁ μ') t P' = some σ := by
    rw [Hred (H₁ μ) (H₁ μ') h1 h2, hP', run_onRow, run_expose, ← hrun2]
    exact hrun
  -- The signature lands at w in the row of μ', and is accepted.
  have hstr : streamsOf O = streamsOf Bk := by
    rw [hO, streamsOf_merge, hB₂def, streamsOf_plant]
  have hland : (ballFmt (shake X₀ O) b c₀ pk.1).Lands (points O (digest (shake X₀ O) pk M')) (some σ) w := by
    rw [ballFmt_shake X₀ O (by omega), hstr, hdμ', hpts]
    obtain ⟨z, hσ, hc⟩ := hl
    exact ⟨z, by rw [h2]; exact hσ, by rw [h2]; exact hc⟩
  have hacc : Accepts (shake X₀ O) b pk M' σ := by
    refine accept_of_valid X₀ O hℓ b c₀ pk M' σ ⟨w, hland⟩ ?_
    rw [sib_shake X₀ O (by omega), hstr]
    exact hsib
  refine ⟨t, ht, ?_⟩
  simp only [guessAt]
  rw [← hsr]
  refine ⟨σ, ?_, hM.symm, hheld, hacc, hland⟩
  rw [← hpk, hdμ, hdμ', hpts, hexp]
  exact hred

end Signer
end LowerBounds.Rounds
