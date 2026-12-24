import MoulinHelped.Proof.CallFlowLists
import MoulinHelped.Proof.Packed.FlowCalm
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core
variable {G : Setup} {β : Type} {t : Task G}

def Results {γ : Type} (P : γ → Prop) : Program Affine γ → Prop | .done b => P b | .fail => True | .step _ f => ∀ r, Results P (f r)
theorem results_bind {γ δ : Type} {P : γ → Prop} {Q : δ → Prop} {p : Program Affine γ} {f : γ → Program Affine δ}
    (h : Results P p) (u : ∀ a, P a → Results Q (f a)) : Results Q (p >>= f) := by
  induction p with
  | done a => exact u a h
  | fail => trivial
  | step c f' ih => exact fun r => ih r (h r)
theorem results_true {γ : Type} (p : Program Affine γ) : Results (fun _ => True) p := by
  induction p with
  | step c f ih => exact ih
  | _ => trivial
theorem results_par {γ δ : Type} {Q : δ → Prop} (p : Program Affine γ) {q : Program Affine δ} (h : Results Q q) :
    Results (fun y => Q y.2) (p.par q) := by
  induction p generalizing q with
  | done a => rw [Program.par]; exact results_bind h fun _ u => u
  | fail => cases q <;> trivial
  | step c f ih =>
    cases q with
    | done b => rw [Program.par]; exact results_bind (results_true _) fun _ _ => h
    | fail => trivial
    | step c' f' => exact fun r => ih _ (h _)
theorem results_reach {γ : Type} {P : γ → Prop} {p : Program Affine γ} {n seen b l} {u u' : List (Got G)} (hp : Results P p)
    (h : reach p n seen u = some (.inl (b, l, u'))) : P b := by
  induction u generalizing p n seen with
  | nil => cases p <;> simp_all [reach, Results]
  | cons y u ih =>
    cases p with
    | done b' => cases h; exact hp
    | fail => cases h
    | step c f => exact ih (hp _) h
theorem told_lt {S key K w T} {γ} {κ : PrepResult G}
    (h : (Task.batch S key ⟨K, 0, w, T⟩).plan.stage (.batch S key ⟨K, 0, w, T⟩) γ = some (.inr κ)) {τ} (u : κ.revealed τ ≠ none) : τ < K := by
  have all (r kept e live) : Results (fun out => ∀ τ, out.revealed τ ≠ none → τ < K) (batchProgram r kept e K live) := by
    have co (b) : Results (fun o => ∀ τ, o τ ≠ none → τ < K) (noiseAndMasks K b) :=
      results_bind (results_true _) fun _ _ => results_bind (results_true _) fun _ _ => results_bind (results_true _) fun _ _ τ u =>
        by_contra fun n => u (if_neg n)
    refine results_bind (results_par _ (co _)) ?_
    rintro ⟨⟨shown, nx, u⟩, coin⟩ hy τ u
    exact hy τ fun e => u (Option.map_eq_none_iff.2 e)
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage, Task.receivers, Plan.engineStage] at h
  simp only [Plan.stage, Task.receivers, if_true, Plan.engineStage] at h
  split_ifs at h
  split at h
  · cases h
  · cases h
  · rename_i e'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := checkStage_inr h
    refine results_reach (P := fun out => ∀ τ, out.revealed τ ≠ none → τ < K) ?_ e' τ u
    dsimp only [Task.plan]
    exact all _ _ _ _

theorem reach_short {Q : β → Prop} {p : Program Affine β} {n : ℕ} (h : Deep Q p n) : ∀ {cur seen} {γ : List (Got G)} {x},
    reach p cur seen γ = some (.inr x) → γ.length < n := by
  induction h with
  | done u => intro _ _ _ _ e; cases e
  | fail => intro _ _ _ _ e; cases e
  | step _ ih =>
    intro _ _ γ _ e
    rcases γ with _ | ⟨x, γ⟩
    exacts [Nat.succ_pos _, Nat.succ_lt_succ (ih _ e)]
theorem stage_len {S key K w T} {γ : List (Got G)} {σ} (ok : (Task.batch S key ⟨K, 0, w, T⟩ : Task G).Ok)
    (st : (Task.batch S key ⟨K, 0, w, T⟩).plan.stage (.batch S key ⟨K, 0, w, T⟩) γ = some (.inl σ)) :
    if σ matches .lock .. then γ.length = 16 else γ.length < 16 := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · cases st; simp
  · cases st; simp
  · cases st; simp
  have deep : ∀ e live, Deep Short ((Task.batch S key ⟨K, 0, w, T⟩ : Task G).plan.program e live) 7 := fun _ _ => deep_batching _ _ _ ok.2.2.2.1 _
  simp only [Plan.stage, Task.receivers, if_true, Plan.engineStage] at st
  split_ifs at st
  split at st
  · cases st
  · rename_i e'
    cases st; have := reach_short (deep _ _) e'
    simp only [List.length_cons]; rw [if_neg (by simp)]; omega
  · rename_i out seen γ' e'
    have := reach_deep (deep _ _) e'
    simp only [List.length_cons]
    rcases lt_or_ge γ'.length 6 with lt | ge
    · rw [if_neg, this]; · omega
      intro u
      cases σ <;> try cases u
      obtain ⟨⟨_, _, _, _, _, _, rfl, -⟩, -⟩ := checkStage_lock st
      simp at lt
    · obtain ⟨g₄, g₅, g₆, g₇, g₈, g₉, δ, rfl⟩ : ∃ a b c d e f δ, γ' = a :: b :: c :: d :: e :: f :: δ := by
        rcases γ' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, δ⟩⟩⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | simp at ge
      rw [checkStage_long] at st
      split_ifs at st with _ e <;> cases st
      subst e; simpa using this
theorem flows_plain {S key K w T} (ok : (Task.batch S key ⟨K, 0, w, T⟩ : Task G).Ok) : Flows (Task.batch S key ⟨K, 0, w, T⟩ : Task G) := by
  have len (γ : List (Broadcast G)) : (heardOf γ).length = γ.length := List.length_map ..
  refine ⟨fun i j γ s f e => ?_, fun i γ s f e => ?_, fun γ n => ?_, fun i γ κ e => ?_, fun i γ e => ?_⟩
  · obtain ⟨σ, st, -⟩ := (member_fly rfl).1 ⟨f, e⟩
    exact ⟨_, (member_fly (i := j) rfl).2 ⟨σ, st, rfl⟩⟩
  · obtain ⟨σ, st, rfl⟩ := (member_fly rfl).1 ⟨f, e⟩
    have := stage_len ok st
    rw [len] at this
    refine ⟨sentAt_spread .., by change _ ≤ 16; split_ifs at this <;> omega, ?_, fun _ n o => ?_⟩
    · change _ ↔ _ = 16
      cases σ <;> simp only [Plan.sentAt, listSent] <;> simp at this ⊢ <;> omega
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 n
      cases st; rfl
  · rcases st : (Task.batch S key ⟨K, 0, w, T⟩).plan.stage (.batch S key ⟨K, 0, w, T⟩) (heardOf γ) with _ | σ | κ
    · exact ⟨⟨fun _ => none, 0⟩, fun j s f e => by cases ((member_fail rfl).2 st).symm.trans e⟩
    swap
    · exact ⟨κ, fun j s f e => by cases ((member_done rfl).2 st).symm.trans e⟩
    have := stage_len ok st
    rw [len, n] at this
    cases σ <;> try (simp [lockAt] at this; done)
    refine ⟨_, fun j s f e => ⟨?_, fun τ u => told_lt ((stage_lock st).2 ({}, 0)) u, fun _ r => member_lock rfl st e _ _⟩⟩
    obtain ⟨σ, st', rfl⟩ := (member_fly rfl).1 ⟨f, e⟩
    cases st.symm.trans st'; rfl
  · obtain ⟨n, echo, lt, sn⟩ := stage_done ((member_done rfl).1 e)
    have := stage_len ok sn
    rw [if_pos rfl, List.length_take] at this
    change 16 < _
    rw [len] at lt this; omega
  · by_contra n
    obtain ⟨s, f, u, -⟩ := member_short (P := (Task.batch S key ⟨K, 0, w, T⟩).plan) (t := .batch S key ⟨K, 0, w, T⟩) (i := i)
      (γ := heardOf γ) (by rw [len]; omega)
    cases e.symm.trans u
theorem flows_packed (ok : Ok t) : Flows t := by
  have at' : lockAt t = 17 := if_neg ok.packed
  refine ⟨fun i j γ s f e => ?_, fun i γ s f e => ?_, fun γ n => ⟨ended t (Call.replyOf γ), fun j s f e => ?_⟩,
    fun i γ κ e => ?_, fun i γ e => ?_⟩
  · obtain ⟨a, b, -⟩ := Call.stage_fly stages ok e
    rcases Call.stage_cases stages ok t.plan j γ with ⟨-, -, k, c⟩ | ⟨c, -⟩ | ⟨c, -⟩
    exacts [⟨_, k, c⟩, by omega, (c (by rwa [min_eq_left (by omega)])).elim]
  · obtain ⟨a, -, rfl⟩ := Call.stage_fly stages ok e
    refine ⟨Call.sentAt_spread a, by omega, ?_, fun u => absurd u ok.packed⟩
    rw [sentAt_step, at']; split_ifs <;> simp <;> omega
  · obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ok e
    rw [at'] at n
    refine ⟨by rw [n]; rfl, fun τ u => by_contra fun h => u ?_, fun hj r => Call.lock_done stages ok e n hj r⟩
    simp [ended, outs, coinOf, h]
  · rcases Call.stage_cases stages ok t.plan i γ with ⟨-, -, k, c⟩ | ⟨c, -⟩ | ⟨-, c⟩
    exacts [(nomatch e.symm.trans c), by omega, (nomatch e.symm.trans c)]
  · rcases Call.stage_cases stages ok t.plan i γ with ⟨-, -, k, c⟩ | ⟨c, -⟩ | ⟨c, -⟩
    exacts [(nomatch e.symm.trans c), by omega, by_contra fun n => c (Call.goes_short (by omega))]
theorem staged : Staged := fun G t hG b => by
  by_cases k0 : t.slots = 0
  swap; · exact flows_packed ⟨hG, b.1, k0⟩
  obtain ⟨ok, hb⟩ := b
  rcases t with _ | ⟨S, key, K, k, w, T⟩ | _
  · cases hb
  swap; · cases hb
  obtain rfl : k = 0 := k0
  exact flows_plain ok
end MoulinHelped.ByteBlame.Road
