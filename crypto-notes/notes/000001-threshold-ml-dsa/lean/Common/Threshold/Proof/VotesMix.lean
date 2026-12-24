import Common.Threshold.Statement.VotesForge
import Common.Threshold.Proof.VotesFail
import Common.Threshold.Proof.AverageFrom
import Common.Threshold.Proof.Hierarchy
/-! # Proof that the list of votes fails level 2 -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common
open scoped ENNReal

variable {Q : Type} {R : Q → Type} {Γ : SigScheme Q R} {g : (x : Q) → R x}

/-- One less the chance of a true result is the chance of a false one. -/
theorem one_sub_pr (p : Prog Q R Prop) : 1 - (Env.fixed g).Pr p = ((fixed g p).toOuterMeasure {b | ¬ b}).toReal := by
  have sp := prop_split (fixed g p)
  have hne : (fixed g p).toOuterMeasure {b | ¬ b} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sp ▸ le_add_self)
  have := congrArg ENNReal.toReal sp
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne, ENNReal.toReal_one] at this
  rw [Env.Pr_fixed]; linarith
/-- A game that fails at most `n` times as often as one signature under a fresh key, in real numbers. -/
theorem fails_le_of_bnd {p : Prog Q R Prop} {m : Bytes} (n : ℕ)
    (h : Bnd (fixed g p) (fun b => b) (n * ∑' k, fixed g Γ.keygen k * failKey Γ g m k)) :
    1 - (Env.fixed g).Pr p ≤ n * (1 - (Env.fixed g).Pr (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)) := by
  have e : ∑' k, fixed g Γ.keygen k * failKey Γ g m k =
      (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)).toOuterMeasure {b | ¬ b} := by
    rw [fixed_bind, PMF.toOuterMeasure_bind_apply]; rfl
  rw [e] at h
  have fin : ((fixed g (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)).toOuterMeasure {b | ¬ b}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (bnd_le_one _ _)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← one_sub_pr, ← one_sub_pr] at this

section Step
variable {N : ℕ} {code : Ballot N → Bytes} {π : Policy N Γ} {pub : Fin N → Γ.PK} {sk : Fin N → Γ.SK} {C : Finset (Fin N)}
/-- A signing step that may run gives a valid vote and adds that one event, except with the signer's chance to fail. -/
theorem sign_step_bnd (hD : DetVerifier Γ) {r : Request (VoteTypes N Γ)} {c : Config (votes code π)}
    (I : VoteInv g code π pub sk C c) {j : Fin N} {run : ℕ} (hm : May code π pub c.log.events j run (.inl (.sign r)))
    (hj : j ∈ r.signers) (hr : Sound r) :
    Bnd (fixed g ((voteModel code π).answer (.step j run (.inl (.sign r))) c))
      (fun y => VoteInv g code π pub sk C y.2 ∧ ∃ s, Valid g code pub (j, ballotOf r, s) ∧
        y.1 = some (some (r.aux, j, ballotOf r, s), [.release ()]) ∧ y.2.log.events =
          .step j run (.inl (.sign r)) (some (r.aux, j, ballotOf r, s)) [.release ()] :: c.log.events)
      (failKey Γ g (code (ballotOf r)) (pub j, sk j)) := by
  refine (sign_answer_bnd hD I hm hj hr).mono (fun y hy ⟨s, hv, he⟩ => ?_) le_rfl
  obtain ⟨I', o, n, e, l, -⟩ := runs hD I hm hy
  rw [l] at he
  rcases List.mem_cons.1 he with e' | e'
  · cases e'; exact ⟨I', s, hv, e, l⟩
  · exact absurd ⟨_, _, e'⟩ (hm.2.2 rfl _)
end Step

variable {code : Ballot 2 → Bytes} {m : Bytes}
theorem pair_sound (k : ℕ) : Sound (pairRequest (Γ := Γ) m k) := ⟨rfl, subset_rfl⟩

/-- Two valid votes for two different requests are a forgery at level 2. -/
theorem mix_leaf {pub : Fin 2 → Γ.PK} {s₀ s₁ : Γ.Sig} (c : Config (votes (Γ := Γ) code fair)) (hp : c.log.pub = pub)
    {o₀ o₁ n₀ n₁} (l : c.log.events = [.step 1 0 (.inl (.sign (pairRequest m 1))) o₁ n₁,
      .step 0 0 (.inl (.sign (pairRequest m 0))) o₀ n₀])
    (v₀ : Valid g code pub (0, ((2, univ), m), s₀)) (v₁ : Valid g code pub (1, ((2, univ), m), s₁)) :
    Sure g ((voteModel (Γ := Γ) code fair).unapproved 2
      ⟨(pairRequest m 0).share, m, fun i => if i = 0 then some s₀ else some s₁⟩ c) := by
  intro b hb
  have hon : ∀ h x, (voteModel (Γ := Γ) code fair).Honest c.log h x := fun h x =>
    ⟨⟨x, rfl, trivial⟩, fun ⟨i, _, hi, _⟩ => by simp [Log.Corrupt, l] at hi⟩
  have nore : ∀ i run h new aux, ¬ c.log.Started i run (.reshare h new aux) := by
    intro i run h new aux ⟨o, n, e⟩; simp [l] at e
  simp only [Model.unapproved, Model.forged, Model.valid] at hb
  rw [mem_support_fixed_bind] at hb
  obtain ⟨b1, hb1, hb⟩ := hb
  rw [mem_support_fixed_bind] at hb1
  obtain ⟨b2, hb2, hb1⟩ := hb1
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb hb1
  subst hb hb1
  have hv := votes_verify (g := g) (code := code) (π := fair) (pub := pub) (2, univ) m
    (fun i => if i = 0 then some s₀ else some s₁)
    (fun x s h => by fin_cases x <;> simp at h <;> subst h <;> assumption) (D := univ) subset_rfl
    (by rw [Finset.filter_true_of_mem]; · simp
        intro x _; split_ifs <;> rfl)
  refine ⟨⟨hv b2 (by rw [hp] at hb2; exact hb2), .inl rfl, fun h hh => ?_⟩, fun h hh => ?_⟩
  · have : h = (pairRequest (Γ := Γ) m 0).share := by
      induction hh with
      | first => rfl
      | next _ ag ih =>
        subst ih
        obtain ⟨aux, ag⟩ := ag
        simp only [strictAt, ne_eq, Fin.reduceEq, not_false_eq_true, decide_true, if_true, Model.Enough] at ag
        rw [Finset.filter_false_of_mem (fun x _ hc => hc.elim (fun ⟨i, _, run, e⟩ => nore _ _ _ _ _ e)
          (fun hc => hc (hon _ _)))] at ag
        simp [pairRequest] at ag
    subst this
    show #(Finset.filter _ _) < _ ∧ #(Finset.filter _ _) ≤ _
    rw [Finset.filter_false_of_mem fun x _ => not_not_intro (hon _ x)]
    simp [pairRequest]
  · have : h = (pairRequest (Γ := Γ) m 0).share := by
      cases hh with
      | first => rfl
      | next _ _ _ hp => obtain ⟨i, _, run, aux, e, _⟩ := hp; exact absurd e (nore _ _ _ _ _)
    subst this
    rintro ⟨r, -, hr⟩
    have all : ∀ x : Fin 2, c.log.Approved x r := by
      have hu := Finset.eq_univ_of_card _ (le_antisymm (card_le_univ _) (show Fintype.card (Fin 2) ≤ _ from hr))
      intro x
      exact ((Finset.mem_filter.1 (hu ▸ mem_univ x)).2).resolve_right (not_not_intro (hon _ _))
    obtain ⟨i, hi, run, o, n, a0⟩ := all 0
    obtain ⟨j, hj, run', o', n', a1⟩ := all 1
    have hi : i = 0 := hi
    have hj : j = 1 := hj
    subst hi hj
    simp [l] at a0 a1
    have := a0.2.1.symm.trans a1.2.1
    simp [pairRequest] at this

/-- At fixed oracles the joined votes win level 2, unless one of the two signatures fails. -/
theorem mix_bnd (hD : DetVerifier Γ) :
    Bnd (fixed g ((voteModel (Γ := Γ) code fair).game ∅ ((voteModel code fair).unapproved 2) (mix code m))) (fun b => b)
      ((2 : ℕ) * ∑' k, fixed g Γ.keygen k * failKey Γ g (code ((2, univ), m)) k) := by
  rw [Model.game, fixed_bind, play_fixed, PMF.bind_bind]
  refine (Bnd.bind_mean (ε := fun ks => failKey Γ g (code ((2, univ), m)) (ks 0) + failKey Γ g (code ((2, univ), m)) (ks 1))
    fun ks hks => ?_).mono (fun _ _ h => h) ?_
  · have I := start_inv (code := code) (π := fair) (C := ∅) ks hks
    simp only [Finset.toList_empty, List.map_nil] at I ⊢
    rw [mix, Pg.serve_bind, Pg.serve_call, fixed_bind, PMF.bind_bind]
    refine (sign_step_bnd hD I (j := 0) (run := 0) (r := pairRequest m 0)
      ⟨by simp [Log.Corrupt], ⟨nofun, nofun⟩, by simp [Log.Started]⟩ (mem_univ _) (pair_sound 0)).bind
      fun y₀ _ ⟨I₀, s₀, v₀, e₀, l₀⟩ => ?_
    rw [Pg.serve_bind, Pg.serve_call, fixed_bind, PMF.bind_bind]
    refine Bnd.then (sign_step_bnd hD I₀ (j := 1) (run := 0) (r := pairRequest m 1)
      ⟨by simp [l₀, Log.Corrupt], ⟨nofun, nofun⟩, by simp [l₀, Log.Started]⟩ (mem_univ _) (pair_sound 1))
      fun y₁ _ ⟨I₁, s₁, v₁, e₁, l₁⟩ b hb => ?_
    rw [Pg.serve_pure, fixed_ret, PMF.pure_bind] at hb
    rw [l₀] at l₁
    refine mix_leaf y₁.2 I₁.pub_eq l₁ v₀ v₁ b ?_
    convert hb using 5
    funext i
    split_ifs
    · rw [e₀]; rfl
    · rw [e₁]; rfl
  · simp only [mul_add]
    rw [ENNReal.tsum_add, mean_each g _ 0 fun k => failKey Γ g (code ((2, univ), m)) k,
      mean_each g _ 1 fun k => failKey Γ g (code ((2, univ), m)) k, Nat.cast_ofNat, two_mul]

theorem votes_fail_level_two : VotesFailLevelTwo := by
  intro Q R Γ code m δ level hl hD M
  refine (fixedAndRandom_fails 2 (M.game ∅ (M.unapproved 2) (mix code m)) _
    fun g => fails_le_of_bnd 2 (mix_bnd hD)).imp fun E h hδ => ?_
  have H := Proof.hierarchy _ _ _ _ M E ∅ (mix code m) ⟨fun _ _ _ _ => pure (), Eq⟩ fun _ _ h => h.1
  have a := H.1 2 level hl
  have b := (H.2.2 level).1
  unfold SignsExceptIn at hδ
  have c : 1 - 2 * δ ≤ M.adv E ∅ (M.unapproved 2) (mix code m) := by
    unfold Model.adv; push_cast at h; linarith
  exact ⟨c.trans a, c.trans (a.trans b)⟩
end Common.Threshold.Witness
