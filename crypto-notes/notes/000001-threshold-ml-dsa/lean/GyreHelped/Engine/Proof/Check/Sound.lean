import GyreHelped.Engine.Proof.Check.Follow
/-! # The check is sound: `Check.Sound`

The bad sets of a batch are those of its check, read after the program's inputs. A run that passes has followed the circuit
to its end and then passed the check, so every pair of a show and its lanes in the circuit's log is true; the circuit then
followed its run in the clear, and each show before the first echo was one of the circuit's. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {κ : ℕ} {α : Type}

theorem Pre.append {c : Plan κ (Fin κ → Fq) α} {bad} {V W : List (Input κ)} (h : Pre c bad (V ++ W)) :
    Pre (c.run V) (fun W₀ => bad (V ++ W₀)) W :=
  ⟨fun W₀ ps hp => by
      have := h.1 (V ++ W₀) ps (by rw [List.append_assoc]; exact (List.prefix_append_right_inj V).2 hp)
      rwa [Plan.run_append] at this,
   fun W₀ r hp => h.2 (V ++ W₀) r (by rw [List.append_assoc]; exact (List.prefix_append_right_inj V).2 hp)⟩

theorem prefix_append_cases {β : Type} {V₂ A B : List β} {x : β} (h : V₂ ++ [x] <+: A ++ B) :
    V₂ ++ [x] <+: A ∨ ∃ B₁, V₂ = A ++ B₁ ∧ B₁ ++ [x] <+: B := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.1 ht with ⟨a', hA, -⟩ | ⟨c', hc, hB⟩
  · exact Or.inl ⟨a', hA.symm⟩
  · rcases List.eq_nil_or_concat c' with rfl | ⟨c'', y, rfl⟩
    · exact Or.inl ⟨[], by simpa using hc⟩
    · rw [List.concat_eq_append] at hc hB
      rw [← List.append_assoc] at hc
      obtain ⟨h1, h2⟩ := List.append_inj' hc rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      exact Or.inr ⟨c'', h1, ⟨t, by rw [hB, List.append_assoc]⟩⟩

theorem zip_true {v : List (Show (Fin κ → Fq))} {o : List (Fin κ → Fq)} {L : List (Show (Fin κ → Fq) × (Fin κ → Fq))}
    (ho : o.length = v.length) (hz : ∀ p ∈ v.zip o, p ∈ L) (hL : ∀ x ∈ L, x.2 = x.1.value) : o = v.map Show.value := by
  refine List.ext_get (by simp [ho]) fun i h1 h2 => ?_
  have hm : (v.get ⟨i, by simpa [ho] using h1⟩, o.get ⟨i, h1⟩) ∈ L := by
    apply hz
    rw [List.mem_iff_get]
    exact ⟨⟨i, by simp [List.length_zip, ho]; omega⟩, by simp [List.get_eq_getElem, List.getElem_zip]⟩
  simpa [List.get_eq_getElem] using hL _ hm

theorem check_pass_head {g : Geometry} {n : ℕ} {τ τ' : ℕ → Fin g.κ → Fq} {L : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq))}
    {a b : α} {W : List (Input g.κ)} (h : (check g LinearMap.id n τ τ' L (.pass a)).run W = .pass b) :
    ∃ W', W = .dealt :: .echoed :: W' := by
  simp only [check_to] at h
  unfold checkTo at h
  dsimp only at h
  split_ifs at h
  · simp at h
  · rcases W with _ | ⟨e1, _ | ⟨e2, W'⟩⟩
    · simp at h
    · cases e1 <;> simp [Plan.after] at h
    · cases e1 <;> simp [Plan.after] at h
      cases e2 <;> simp [Plan.after] at h
      exact ⟨W', rfl⟩

theorem Check.sound : Check.Sound := by
  intro g n nC τ τ' α c
  have hc : ∀ (L : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq))) (a : α),
      Safe L.length (fun a' => a' = a ∧ ∀ x ∈ L, x.2 = x.1.value) (check g LinearMap.id n τ τ' L (.pass a)) :=
    fun L a => safe_check g n τ τ' L (.pass a) (· = a) (fun off => safe_pass off rfl)
  choose badC hbC hpC using hc
  let K : α → List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq)) → Plan g.κ (Fin g.κ → Fq) α :=
    fun a log => check g LinearMap.id n τ τ' log (.pass a)
  let bad : List (Input g.κ) → Finset (Ext Fq) := fun V =>
    if 2 ^ 24 < n + nC then ∅ else match V with
      | .dealt :: .taken :: V' => match c.follow [] V' with
        | some (a, L, W) => badC L a W
        | none => ∅
      | _ => ∅
  have hbad : ∀ (os : List (List (Fin g.κ → Fq))) (a : α) (L : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq))),
      (∀ W₀, c.follow [] (os.map Input.shown ++ W₀) = some (a, L, W₀)) → ¬ 2 ^ 24 < n + nC →
      (fun W₀ => bad (.dealt :: .taken :: (os.map Input.shown ++ W₀))) = badC L a := by
    intro os a L h hcap
    funext W₀
    show (if 2 ^ 24 < n + nC then ∅ else _) = _
    rw [if_neg hcap]
    dsimp only
    rw [h W₀]
  have hrun : ¬ 2 ^ 24 < n + nC → ∀ V', (batch g LinearMap.id n nC τ τ' c).run (.dealt :: .taken :: V') =
      (c.plan K []).run V' := fun hcap V' => by
    simp only [batch, if_neg hcap, Plan.run_cons, Plan.after_deal_dealt, Plan.after_take_taken]; rfl
  refine ⟨bad, fun V => ?_, fun V a hr hL hco => ?_⟩
  · show #(if 2 ^ 24 < n + nC then ∅ else _) ≤ _
    by_cases hcap : 2 ^ 24 < n + nC
    · rw [if_pos hcap, card_empty]; exact Nat.zero_le _
    · rw [if_neg hcap]
      rcases V with _ | ⟨e1, _ | ⟨e2, V'⟩⟩
      · simp
      · cases e1 <;> simp
      · cases e1 <;> cases e2 <;> simp only [card_empty, zero_le]
        rcases hf : c.follow [] V' with _ | ⟨a, L, W⟩
        · simp
        · simp only
          rw [hrun hcap, run_plan_follow K c [] V' a L W hf]
          have e2 := follow_showCount c [] V' a L W hf
          simp only [List.length_nil, add_zero] at e2
          rw [showCount_cons, showCount_cons, e2]
          simpa [Input.shows, add_comm] using hbC L a W
  · by_cases hcap : 2 ^ 24 < n + nC
    · unfold batch at hr
      rw [if_pos hcap, Plan.run_stop] at hr
      exact absurd hr Plan.stop_ne_pass
    have hV : ∃ V', V = .dealt :: .taken :: V' := by
      unfold batch at hr
      rw [if_neg hcap] at hr
      rcases V with _ | ⟨e1, _ | ⟨e2, V'⟩⟩
      · simp at hr
      · cases e1 <;> simp [Plan.after] at hr
      · cases e1 <;> simp [Plan.after] at hr
        cases e2 <;> simp [Plan.after] at hr
        exact ⟨V', rfl⟩
    obtain ⟨V', rfl⟩ := hV
    rw [hrun hcap] at hr
    rcases hf : c.follow [] V' with _ | ⟨a', L, W⟩
    · exact absurd hr ((run_plan_none K c [] V' hf).ne_pass a)
    rw [run_plan_follow K c [] V' a' L W hf] at hr
    obtain ⟨os, rfl, hos⟩ := follow_split c [] _ a' L W hf
    have hpre : Pre (K a' L) (badC L a') W := by
      have := (show Pre (batch g LinearMap.id n nC τ τ' c) bad ([.dealt, .taken] ++ os.map Input.shown ++ W) from
        ⟨hL, hco⟩).append
      rw [Plan.run_append, Plan.run_cons, Plan.run_cons, Plan.run_nil, ← Plan.run_cons, ← Plan.run_cons, hrun hcap,
        run_plan_follow K c [] _ a' L [] (by simpa using hos [])] at this
      simp only [List.cons_append, List.nil_append] at this
      rwa [hbad os a' L hos hcap] at this
    obtain ⟨rfl, hLt⟩ := hpC L a' W a hr hpre
    refine ⟨follow_result c [] _ a L W hf hLt, fun V₀ o hp he => ?_⟩
    rw [prefix_cons_iff] at hp
    rcases hp with ⟨rfl, h⟩ | ⟨V₁, rfl, hp⟩
    · cases h
    rw [prefix_cons_iff] at hp
    rcases hp with ⟨rfl, h⟩ | ⟨V₂, rfl, hp⟩
    · cases h
    rw [hrun hcap]
    rcases prefix_append_cases hp with hp | ⟨W₁, rfl, hW⟩
    · obtain ⟨v, k', h1, h2, h3⟩ := follow_shows K a L c [] os hos V₂ o hp
      rw [h1]
      exact zip_true h2 h3 hLt
    · exfalso
      obtain ⟨W', rfl⟩ := check_pass_head hr
      apply he
      rw [prefix_cons_iff] at hW
      rcases hW with ⟨-, h⟩ | ⟨V₁, rfl, hW⟩
      · cases h
      rw [prefix_cons_iff] at hW
      rcases hW with ⟨-, h⟩ | ⟨V₃, rfl, -⟩
      · cases h
      simp
end GyreHelped.Engine
