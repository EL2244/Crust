import Gyre.Engine.Proof.After
import Gyre.Engine.Proof.Chain
/-! # The places of the sets along a true transcript -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (w : ℕ)

include G in
theorem spend_some_kind (n : ℕ) (m : Bytes) (rs : List (Γ.Ready Fq)) :
    spend Γ H pk t s1 w n (some m) rs = .stop ∨ ∃ n', n = n' + 1 ∧ rs ≠ [] ∧ (spend Γ H pk t s1 w n (some m) rs).front.1 = 3 ∧
      (spend Γ H pk t s1 w n (some m) rs).front.2.2 ≠ [] := by
  cases n with
  | zero => exact .inl (spend_zero ..)
  | succ n =>
    by_cases he : rs = []
    · subst he; exact .inl (spend_nil ..)
    · obtain ⟨h1, h2⟩ := spend_front G H pk t s1 w n m he
      refine .inr ⟨n, rfl, he, h1, ?_⟩
      rw [h2]; cases rs with | nil => exact absurd rfl he | cons => simp
include G in
/-- The chain from the first node of a set. -/
theorem mem_chain_set (n : ℕ) (m : Bytes) {rs : List (Γ.Ready Fq)} (h : rs ≠ []) (e : View p × List Fq) :
    e ∈ chain (fun V => ((spend Γ H pk t s1 w (n + 1) (some m) rs).run V).1) Γ.joint [] ↔
      (∃ i < Γ.joint, e = (joined (setRuns Γ H pk t s1 w m rs) i, (setRuns Γ H pk t s1 w m rs).flatMap (·.getD i []))) ∨
      ∃ o ∈ (setRuns Γ H pk t s1 w m rs).find? (Γ.joint < ·.length),
        e = (joined (setRuns Γ H pk t s1 w m rs) Γ.joint, o.getD Γ.joint []) := by
  obtain ⟨h1, h2⟩ := set_true (p := p) G H pk t s1 w n m h
  generalize setRuns Γ H pk t s1 w m rs = os at h1 h2 ⊢
  suffices ∀ k ≤ Γ.joint, e ∈ chain (fun V => ((spend Γ H pk t s1 w (n + 1) (some m) rs).run V).1) k (joined os (Γ.joint - k)) ↔
      (∃ i < Γ.joint, Γ.joint - k ≤ i ∧ e = (joined os i, os.flatMap (·.getD i []))) ∨
      ∃ o ∈ os.find? (Γ.joint < ·.length), e = (joined os Γ.joint, o.getD Γ.joint []) by
    simpa [joined] using this _ le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have : ¬ ∃ i < Γ.joint, Γ.joint - 0 ≤ i ∧ e = (joined os i, os.flatMap (·.getD i [])) := by rintro ⟨i, h1, h2, _⟩; omega
    rw [or_iff_right this, chain, Nat.sub_zero, h2]
    cases os.find? (Γ.joint < ·.length) with
    | some o => simp [Plan.front]
    | none =>
      rcases spend_some_kind G H pk t s1 w n m (rs.drop (w + 1)) with h3 | ⟨_, _, _, h3, _⟩
      · simp [h3, Plan.front]
      · simp [h3]
  | succ k ih =>
    intro hk
    have e1 : Γ.joint - k = Γ.joint - (k + 1) + 1 := by omega
    rw [chain, (h1 _ (by omega)).2, ← joined_succ, ← e1, List.mem_cons, ih (by omega)]
    constructor
    · rintro (h | ⟨i, h1, h2, h⟩ | h)
      exacts [.inl ⟨_, by omega, le_rfl, h⟩, .inl ⟨i, h1, by omega, h⟩, .inr h]
    · rintro (⟨i, h1, h2, h⟩ | h)
      · rcases eq_or_lt_of_le h2 with rfl | h3
        exacts [.inl h, .inr (.inl ⟨i, h1, by omega, h⟩)]
      · exact .inr (.inr h)
include G in
/-- Along a true transcript a node waits for a message, echoes it, lies within a set, or is the end. -/
theorem spend_place (n : ℕ) (rs : List (Γ.Ready Fq)) (U : View p) (ht : (spend Γ H pk t s1 w n none rs).True U) :
    let c := spend Γ H pk t s1 w n none rs
    (∃ n' rs', (c.run U).1 = spend Γ H pk t s1 w n' none rs') ∨
    (∃ n' m rs', (c.run U).1 = .echo (spend Γ H pk t s1 w n' (some m) rs')) ∨
    (∃ U₀ n' m rs' i, rs' ≠ [] ∧ (c.run U₀).1 = spend Γ H pk t s1 w (n' + 1) (some m) rs' ∧ i ≤ Γ.joint ∧
      U = U₀ ++ joined (setRuns Γ H pk t s1 w m rs') i ∧
      (i = Γ.joint → ((setRuns Γ H pk t s1 w m rs').find? (Γ.joint < ·.length)).isSome)) ∨ (c.run U).1 = .stop := by
  intro c
  have fresh : ∀ (U : View p) n' m rs', (c.run U).1 = spend Γ H pk t s1 w n' (some m) rs' →
      (∃ U₀ n' m rs' i, rs' ≠ [] ∧ (c.run U₀).1 = spend Γ H pk t s1 w (n' + 1) (some m) rs' ∧ i ≤ Γ.joint ∧
        U = U₀ ++ joined (setRuns Γ H pk t s1 w m rs') i ∧
        (i = Γ.joint → ((setRuns Γ H pk t s1 w m rs').find? (Γ.joint < ·.length)).isSome)) ∨ (c.run U).1 = .stop := by
    intro U n' m rs' e
    rcases spend_some_kind G H pk t s1 w n' m rs' with h | ⟨n', rfl, h, _⟩
    · exact .inr (e.trans h)
    · exact .inl ⟨U, n', m, rs', 0, h, e, by omega, by simp [joined], fun h0 => absurd G.joint_pos (by omega)⟩
  induction U using List.reverseRecOn with
  | nil => exact .inl ⟨n, rs, rfl⟩
  | append_singleton U e ih =>
    obtain ⟨ht1, ht2⟩ := (Plan.true_append _ _ _).1 ht
    have step : (c.run (U ++ [e])).1 = ((c.run U).1.pre e).settle.1 := by rw [Plan.run_snoc, Plan.after_eq]
    rcases ih ht1 with ⟨n', rs', h⟩ | ⟨n', m, rs', h⟩ | ⟨U₀, n', m, rs', i, hne, h, hi, rfl, hs⟩ | h
    · rw [h] at step
      cases n' with
      | zero => rw [spend_zero] at step; exact .inr (.inr (.inr (step.trans (by cases e <;> rfl))))
      | succ n' =>
        by_cases he : rs' = []
        · rw [he, spend_nil] at step; exact .inr (.inr (.inr (step.trans (by cases e <;> rfl))))
        · rw [spend_none _ _ _ _ _ _ _ he] at step
          cases e <;> first | exact .inr (.inr (.inr step)) | exact .inr (.inl ⟨_, _, _, step⟩)
    · rw [h] at step
      cases e <;> try exact .inr (.inr (.inr step))
      rw [Plan.pre, spend_settle] at step
      exact .inr (.inr (fresh _ _ _ _ step))
    · obtain ⟨h1, h2⟩ := set_true (p := p) G H pk t s1 w n' m hne
      have at' : ∀ X, (c.run (U₀ ++ X)).1 = ((spend Γ H pk t s1 w (n' + 1) (some m) rs').run X).1 := fun X => by
        rw [Plan.run_append, h]
      rcases eq_or_lt_of_le hi with rfl | hi
      · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hs rfl)
        rw [at', h2, ho, Option.elim] at step
        cases e <;> try exact .inr (.inr (.inr step))
        rw [Plan.pre, spend_settle] at step
        exact .inl ⟨_, _, step⟩
      · have k3 := (h1 i hi).2
        have k2 : ((c.run (U₀ ++ joined (setRuns Γ H pk t s1 w m rs') i)).1).True [e] := ht2
        rw [← at'] at k3
        have : e = .shown ((setRuns Γ H pk t s1 w m rs').flatMap (·.getD i [])) ∨
            (c.run (U₀ ++ joined (setRuns Γ H pk t s1 w m rs') i ++ [e])).1 = .stop := by
          generalize (c.run (U₀ ++ joined (setRuns Γ H pk t s1 w m rs') i)).1 = c' at step k2 k3
          cases c' <;> simp only [Plan.front, Prod.mk.injEq] at k3 <;> try omega
          cases e <;> try exact .inr step
          exact .inl (by rw [← k3.2.1, show _ = _ from k2.1])
        rcases this with rfl | hstop
        · rw [List.append_assoc, ← joined_succ]
          by_cases hl : i + 1 = Γ.joint → ((setRuns Γ H pk t s1 w m rs').find? (Γ.joint < ·.length)).isSome
          · exact .inr (.inr (.inl ⟨U₀, n', m, rs', i + 1, hne, h, hi, rfl, hl⟩))
          · obtain ⟨hl1, hl2⟩ := Classical.not_imp.1 hl
            refine .inr (.inr (fresh _ n' m (rs'.drop (w + 1)) ?_))
            rw [at', hl1, h2, Option.not_isSome_iff_eq_none.1 hl2]; rfl
        · exact .inr (.inr (.inr hstop))
    · rw [h] at step; exact .inr (.inr (.inr (step.trans (by cases e <;> rfl))))

theorem spendFacts : SpendFacts := by
  intro p Γ G H pk t s1 w n rs U nd
  have chain_at : ∀ (U₀ : View p) n' m rs', nd U₀ = spend Γ H pk t s1 w (n' + 1) (some m) rs' → chain nd Γ.joint U₀ =
      (chain (fun V => ((spend Γ H pk t s1 w (n' + 1) (some m) rs').run V).1) Γ.joint []).map fun e => (U₀ ++ e.1, e.2) := by
    intro U₀ n' m rs' h
    have := chain_append nd U₀ Γ.joint []
    rw [List.append_nil] at this
    rw [this]; congr 2; funext V
    show ((spend Γ H pk t s1 w n none rs).run (U₀ ++ V)).1 = _
    rw [Plan.run_append, show ((spend Γ H pk t s1 w n none rs).run U₀).1 = _ from h]
  refine ⟨fun hn => ?_, fun ht hk hn => ?_⟩
  · obtain ⟨n', m, hm, hne, hrun⟩ := spend_set G H pk t s1 w n none rs U hn
    have hc : consumed nd U = notesBefore (spend Γ H pk t s1 w n none rs) U := (notesBefore_eq_sum _ _).symm
    rw [← hc] at hne hrun
    have hU : nd U = _ := congrArg Prod.fst hrun
    obtain ⟨f1, f2⟩ := spend_front G H pk t s1 w n' m hne
    obtain ⟨h1, h2⟩ := set_true (p := p) G H pk t s1 w n' m hne
    rcases hm with ⟨hm, _⟩ | ⟨W₁, W₂, hW, _⟩
    · cases hm
    refine ⟨by rw [hU]; exact f1, ⟨m, W₁, ⟨W₂, hW.symm⟩, by rw [hU]; exact f2, fun sid z W y => ?_⟩, fun e he hne' => ?_⟩
    · refine (mem_script Γ sid (setRuns Γ H pk t s1 w m _) z _ y).trans (or_congr_right ?_)
      rw [chain_at U n' m _ hU]
      simp only [List.mem_map, mem_chain_set G H pk t s1 w n' m hne]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩)
        · exact ⟨_, ⟨_, .inl ⟨i, hi, rfl⟩, rfl⟩, by simp only [List.append_assoc]⟩
        · exact ⟨_, ⟨_, .inr ⟨o, ho, rfl⟩, rfl⟩, by simp only [List.append_assoc]⟩
      · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩, rfl⟩, rfl⟩
        · exact .inl ⟨i, hi, by simp only [List.append_assoc]⟩
        · exact .inr ⟨o, ho, by simp only [List.append_assoc]⟩
    · rw [chain_at U n' m _ hU] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      have at' : nd (U ++ e'.1) = ((spend Γ H pk t s1 w (n' + 1) (some m) (rs.drop (consumed nd U))).run e'.1).1 := by
        show ((spend Γ H pk t s1 w n none rs).run (U ++ e'.1)).1 = _
        rw [Plan.run_append, hrun]
      show (nd (U ++ e'.1)).front.2.2 = []
      rw [at']
      rcases (mem_chain_set G H pk t s1 w n' m hne e').1 he' with ⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩
      · rw [(h1 i hi).2]; exact if_neg (by rintro rfl; exact hne' (by simp [joined]))
      · rw [h2, Option.mem_def.1 ho]; rfl
  · rcases spend_place G H pk t s1 w n rs U ht with ⟨n', rs', h⟩ | ⟨n', m, rs', h⟩ | ⟨U₀, n', m, rs', i, hne, h, hi, rfl, hs⟩ | h
    · have := spend_none_kind H pk t w n' s1 rs'
      rw [← h] at this
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, nd] at hk this; omega
    · simp [nd, h, Plan.front] at hk
    · obtain ⟨h1, h2⟩ := set_true (p := p) G H pk t s1 w n' m hne
      have hn0 : (nd U₀).front.2.2 ≠ [] := by
        rcases spend_some_kind G H pk t s1 w (n' + 1) m rs' with h3 | ⟨_, _, _, _, h3⟩
        · have := (spend_front G H pk t s1 w n' m hne).1; rw [h3] at this; cases this
        · exact (show nd U₀ = _ from h) ▸ h3
      have at' : ∀ X, nd (U₀ ++ X) = ((spend Γ H pk t s1 w (n' + 1) (some m) rs').run X).1 := fun X => by
        show ((spend Γ H pk t s1 w n none rs).run (U₀ ++ X)).1 = _
        rw [Plan.run_append, h]
      cases i with
      | zero => exact absurd (by simpa [joined] using hn) hn0
      | succ i =>
        refine ⟨U₀, (setRuns Γ H pk t s1 w m rs').flatMap (·.getD 0 []), ?_, hn0, ?_⟩
        · rw [joined_succ']; exact (List.prefix_append_right_inj _).2 (by simp)
        · rw [chain_at U₀ n' m rs' h]
          refine List.mem_map.2 ⟨(_, _), (mem_chain_set G H pk t s1 w n' m hne _).2 ?_, rfl⟩
          rw [at']
          rcases eq_or_lt_of_le hi with hi | hi
          · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hs hi)
            exact .inr ⟨o, ho, by rw [hi, h2, ho]; rfl⟩
          · exact .inl ⟨i + 1, hi, by rw [(h1 _ hi).2]; rfl⟩
    · simp [nd, h, Plan.front] at hk
end Gyre.Engine
