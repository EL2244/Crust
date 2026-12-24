import LowerBounds.Rounds.Proof.OneOracleSearchRun
/-! # The calls of the search on one oracle

One call for the key's hash. For each request a digest, the useful and clean steps (at most `q` calls) and one stream for
each listed point (at most `K`). For each target a digest, the hash value and its stream. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

theorem tr_all_le {L X Y O : Type} (H : X → Y) (k c : ℕ) (P : Fin k → Tree L X Y O) (h : ∀ i, ((P i).tr H).length ≤ c) :
    ((Tree.all k P).tr H).length ≤ k * c := by
  rw [Tree.tr_all, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc _ ≤ ∑ _i : Fin k, c := Finset.sum_le_sum fun i _ => h i
    _ = k * c := by simp

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl)

theorem list_calls (hℓ : 1952 ≤ ℓ) {D f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (F : Finset (Fin n))
    (hF : F ∈ S.sets f) (s : Pk × (Fin n → St)) (M : Str 64) (O : Input ℓ → Answer nb) :
    ((S.list X₀ b c₀ T D F (S.view F s) (trOf O s.1) M).tr O).length ≤ 1 + q + K := by
  simp only [list, Tree.tr_bind, List.length_append, Tree.tr_map]
  have h1 := tr_call_length O (dInB (trOf O s.1) M)
  have h2 : ((((S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) (S.view F s).2 D).logged.relabel
      (fun _ => ()) id)).tr O).length ≤ q := by
    rw [Tree.tr_relabel, List.length_map, comp_id, Tree.tr_logged]
    exact ((hB.2 s M O).2 F hF).1
  have hdig : (digestCall (trOf O s.1) M).run O = digest (shake X₀ O) s.1 M := by
    rw [digest_shake hℓ, digestCall_run (by omega), run_call]
  set μ := (digestCall (trOf O s.1) M).run O
  set r := ((S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) (S.view F s).2 D).logged.relabel
      (fun _ => ()) id).run O
  set l := r.2.filterMap fun e => (asPoint e.1).bind fun p =>
    if p.1 = μ ∧ e.2.1 ∈ F ∧ T.cls (S.view F s) p.2 ≠ none then some (p.2, e.2.2.first 48) else none
  have h3 : l.length ≤ K := by
    have e : l = (S.rawList T D F (S.view F s) M μ).run O := by simp [l, r, rawList, Tree.run_map]
    rw [e, rawList_run, List.length_filterMap_eq_countP]
    refine le_trans (List.countP_mono_left ?_) ((hB.2 s M O).2 F hF).2
    intro e _ he
    simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff] at he
    obtain ⟨y, p, hp, hy⟩ := he
    split_ifs at hy with hc
    simp only [decide_eq_true_eq]
    refine ⟨hc.2.1, p.2, ?_, hc.2.2⟩
    rw [hp, ← hdig, ← hc.1]
  have h4 := tr_all_le O l.length 1 (fun k => chalCall X₀ b c₀ l[k].2) fun k => by
    simp only [chalCall, Tree.tr_map]; exact tr_call_length O _
  simp only [digestCall, Tree.tr_map] at h1 ⊢
  have h5 : (Tree.tr O (Tree.all l.length fun k => chalCall X₀ b c₀ l[k].2)).length ≤ K := h4.trans (by simpa using h3)
  calc _ ≤ 1 + (q + K) := add_le_add h1 (add_le_add h2 h5)
    _ = 1 + q + K := by ring

theorem search_calls (hℓ : 1952 ≤ ℓ) {D f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (F : Finset (Fin n))
    (hF : F ∈ S.sets f) {m m' : ℕ} (Ms : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl) (s : Pk × (Fin n → St))
    (O : Input ℓ → Answer nb) : ((S.search X₀ b c₀ T D F Ms π (S.view F s)).tr O).length ≤ 1 + m * (q + K + 1) + 3 * m' := by
  simp only [search, Tree.tr_bind, Tree.tr_map, List.length_append]
  have h1 := tr_call_length O (S.view F s).1.1
  have htr : ((call (S.view F s).1.1).run O).first 64 = trOf O s.1 := rfl
  rw [htr]
  have h2 := tr_all_le O m (1 + q + K) (fun i => S.list X₀ b c₀ T D F (S.view F s) (trOf O s.1) (Ms (.inl i)))
    fun i => S.list_calls X₀ b c₀ T hℓ hB F hF s _ O
  have h3 := tr_all_le O m' 3 (fun u => (digestCall (trOf O s.1) (Ms (.inr u))).bind fun μ' =>
    (call (μ'.1 ++ (T.target (S.view F s) (π u)).1)).bind fun y => (chalCall X₀ b c₀ (y.first 48)).map (y.first 48, ·))
    fun u => by
      simp only [digestCall, chalCall, Tree.tr_bind, Tree.tr_map, List.length_append]
      have a := tr_call_length O (dInB (trOf O s.1) (Ms (.inr u)))
      have c := tr_call_length O ((((call (dInB (trOf O s.1) (Ms (.inr u)))).run O).first 64).1 ++
        (T.target (S.view F s) (π u)).1)
      have d := tr_call_length O (((call ((((call (dInB (trOf O s.1) (Ms (.inr u)))).run O).first 64).1 ++
        (T.target (S.view F s) (π u)).1)).run O).first 48).1
      simp only [Tree.run_map] at c d ⊢
      exact le_trans (add_le_add a (add_le_add c d)) (by norm_num)
  calc _ ≤ 1 + (m * (1 + q + K) + m' * 3) := add_le_add h1 (add_le_add h2 h3)
    _ = 1 + m * (q + K + 1) + 3 * m' := by ring

end Signer
end LowerBounds.Rounds
