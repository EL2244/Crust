import SeedEngine.Keyed.Proof.Base
import SeedEngine.Keyed.Proof.Eager
import SeedEngine.Keyed.Proof.EachKey
/-! From keys to streams. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

theorem sameGame : SameGame := by
  intro G _ X α A
  simp only [Env.law_serve]
  simp only [Env.law, real, Env.served, PMF.bind_bind]
  rfl

omit [G.Chosen] in
theorem seed_mem_hidden {U : G.Sets} : (.inl U : G.KeyName) ∈ hiddenKeys S ↔ U ∈ S := mem_filter.trans (by simp)

omit [G.Chosen] in
theorem pair_mem_hidden {a : Sym2 G.H} : (.inr (.inl a) : G.KeyName) ∈ hiddenKeys S ↔ Quiet a ∧ ¬ a.IsDiag :=
  mem_filter.trans (by simp)

omit [G.Chosen] in
theorem cover_mem_hidden {B : Finset G.H} : (.inr (.inr B) : G.KeyName) ∈ hiddenKeys S ↔ Disjoint B G.corrupt ∧ B ∈ G.family :=
  mem_filter.trans (by simp)

theorem termCount : Terms := by
  intro G S
  have e : hiddenKeys S = S.disjSum (((univ \ G.corrupt).offDiag.image (Function.uncurry Sym2.mk)).disjSum
      {B ∈ G.family | Disjoint B G.corrupt}) := by
    ext a
    rcases a with U | a | B
    · simp [seed_mem_hidden]
    · induction a using Sym2.ind with
      | _ j l =>
        simp only [pair_mem_hidden, mem_univ, true_and, inr_mem_disjSum, inl_mem_disjSum, mem_image, mem_offDiag, mem_sdiff, Quiet,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.mk_isDiag_iff, Prod.exists, uncurry_apply_pair]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨j, l, ⟨h1, h2, h3⟩, rfl⟩
        · rintro ⟨a, b, ⟨h1, h2, h3⟩, e⟩
          rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨⟨h1, h2⟩, h3⟩, ⟨⟨h2, h1⟩, Ne.symm h3⟩]
    · simp only [cover_mem_hidden, inr_mem_disjSum, mem_filter, and_comm]
  rw [e, card_disjSum, card_disjSum, Sym2.card_image_offDiag, card_univ_sdiff]

theorem route_congr (F : K.Fn) {g g' : K.Streams} (e : ∀ l, K.keyOf l ∈ hiddenKeys S → g l = g' l) (k : K.Named) :
    (fun c => (route S F k c).via (answering g)) = fun c => (route S F k c).via (answering g') := by
  funext c
  rcases c with z | ⟨j, P, u⟩
  · rfl
  · simp only [route, via_map]
    split_ifs with h
    · simp only [via_call, answering, e (.inl u) h]
    · rfl

theorem opened_congr (F : K.Fn) {g g' : K.Streams} (e : ∀ l, K.keyOf l ∈ hiddenKeys S → g l = g' l) (c : KCall K)
    (s : G.Real × Option K.Named) : (opened X S F c s).via (answering g) = (opened X S F c s).via (answering g') := by
  cases c with
  | run c => cases c <;> first | rfl | simp only [opened, via_map, via_via, route_congr F e]
  | fix k => rfl
  | read a x =>
    simp only [opened]
    split_ifs with h
    · simp only [via_map, via_call, answering, e (.inr (a, x)) h]
    · rfl

/-- The exposed run asks for labels of hidden keys only. -/
theorem exposed_congr (F : K.Fn) {g g' : K.Streams} (e : ∀ l, K.keyOf l ∈ hiddenKeys S → g l = g' l) (A : K.Holder α) :
    (exposed X S F A).via (answering g) = (exposed X S F A).via (answering g') := by
  simp only [exposed, via_map, via_serve, opened_congr F e]

theorem route_fn {F F' : K.Fn} (e : ∀ κ l, K.keyOf l ∉ hiddenKeys S → F κ l = F' κ l) : route S F = route S F' := by
  funext k c
  rcases c with z | ⟨j, P, u⟩
  · rfl
  · simp only [route]
    split_ifs with h
    · rfl
    · have : k.at F (.inl u) = k.at F' (.inl u) := by
        unfold Keying.Named.at
        split
        exacts [e _ (.inl u) h, rfl]
      rw [this]

theorem opened_fn {F F' : K.Fn} (e : ∀ κ l, K.keyOf l ∉ hiddenKeys S → F κ l = F' κ l) : opened X S F = opened X S F' := by
  funext c s
  cases c with
  | run c => cases c <;> simp only [opened, route_fn e]
  | fix k => rfl
  | read a x => rfl

/-- It computes the function at labels of known keys only. -/
theorem exposed_fn {F F' : K.Fn} (e : ∀ κ l, K.keyOf l ∉ hiddenKeys S → F κ l = F' κ l) (A : K.Holder α) :
    exposed X S F A = exposed X S F' A := by
  rw [exposed, exposed, opened_fn e]

theorem keyed_partly (F : K.Fn) (A : K.Holder α) : keyed X S F A = partly X S F ∅ A := by
  simp only [keyed, partly, notMem_empty, if_false, PMF.bind_const]

theorem unif_irrel {β : Type} (i i' : Fintype β) (n n' : Nonempty β) : @unif β i n = @unif β i' n' := by
  cases Subsingleton.elim i i'; rfl

theorem partly_mixed (F : K.Fn) (T : Finset G.KeyName) (A : K.Holder α) :
    partly X S F T A = G.oracle.law (mixed F K.keyOf T (exposed X S F A)) := by
  rw [(mixed_eager F K.keyOf T (exposed X S F A)).env_law]
  simp only [Env.law_sample_seq, partly, runOn]
  refine congr (congrArg PMF.bind (unif_irrel _ _ _ _)) (funext fun k => congrArg _ (funext fun r => ?_))
  refine congrArg (fun g => G.oracle.law ((exposed X S F A).via (answering g))) (funext fun l => ?_)
  split_ifs <;> rfl

theorem partly_all (F : K.Fn) (A : K.Holder α) : partly X S F (hiddenKeys S) A = unkeyed X S F A := by
  have e (k : K.Keys) (r : K.Streams) :
      runOn X S F (fun l => if K.keyOf l ∈ hiddenKeys S then r l else F (k (K.keyOf l)) l) A = runOn X S F r A := by
    rw [runOn, runOn, exposed_congr F fun l h => if_pos h]
  simp only [partly, unkeyed, e, PMF.bind_const]

theorem toStreams : ToStreams := by
  intro G _ X K F S A
  have part (T : Finset G.KeyName) (hT : T ⊆ hiddenKeys S) :
      (partly X S F T A True).toReal - (unkeyed X S F A True).toReal = terms X S F T A := by
    rw [← partly_all, partly_mixed, partly_mixed]
    refine (eachKey _ _ _ _ _ _ G.oracle F K.keyOf T (hiddenKeys S) (exposed X S F A) hT).trans ?_
    exact sum_congr (by ext; simp only [mem_sdiff]) fun _ _ => rfl
  exact ⟨keyed_partly F A ▸ part ∅ (empty_subset _), part⟩

end SeedEngine.Keyed.Proof
