import Refine.GlazeProof.Proof.Exact.Recover
import Glaze.Game.Argument.Main
/-! # The verifier accepts the game's prover -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust
open Common (Bytes Seed Dig fixed)
open Common.Hop (eval_bind eval_pure fixed_eval)
open _root_.Glaze.Game hiding Proof entry digit slack
open _root_.Glaze.Game.Argument _root_.Glaze.Game.Argument.Honest
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans)

theorem work_le (t : Start Γ) (q v) : ∀ k n, (Common.Hop.eval g (work t q v k n)).1 ≤ n + k
  | 0, _ => by rw [work]; exact le_rfl
  | k + 1, n => by
    have e : Common.Hop.eval g (work t q v (k + 1) n) = if (g (.finish t q v n)).1 = 0 then (n, (g (.finish t q v n)).2)
        else Common.Hop.eval g (work t q v k (n + 1)) := by
      rw [work, eval_bind, eval_ora]; split_ifs <;> rfl
    rw [e]
    split
    · exact Nat.le_add_right ..
    · exact (work_le t q v k _).trans (by omega)
theorem card_places {t : Start Γ} {q v n w} (h : w ∈ (Ora₃.finish t q v n).law.support) : w.2.card = 27 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8192))) (n := 27) (by simp)
  have ex : ∃ x ∈ {x : Fin 4096 × Finset (Fin 8192) | x.2.card = 27}, x ∈ (Common.unif _).support :=
    ⟨(0, S), hS, PMF.mem_support_uniformOfFintype _⟩
  rw [Ora₃.law, Common.given, dif_pos ex] at h
  exact ((PMF.mem_support_filter_iff _).1 h).1

attribute [local irreducible] HashTree.grow Common.each Common.NoDraw pointAt work in
theorem nonce_lt {x : Sealed} {f : Front} {b : Name Γ} {s leaf w} {π : Glaze.Game.Proof}
    (hπ : π ∈ (fixed g (x.prove f b s leaf w)).support) : π.nonce < 2 ^ 64 := by
  unfold Sealed.prove at hπ
  have h₁ := mem_after (noDraw_ora _) hπ
  have h₂ := mem_after (noDraw_ora _) h₁
  obtain ⟨start, -, h₃⟩ := mem_bind h₂
  have h₄ := mem_after (noDraw_work _ _ _ (2 ^ 20) start) h₃
  generalize hy : Common.Hop.eval g (work _ _ _ (2 ^ 20) start) = y at h₄
  have le : y.1 < 2 ^ 63 + 2 ^ 20 := hy ▸ (work_le g _ _ _ (2 ^ 20) start).trans_lt (Nat.add_lt_add_right start.2 _)
  obtain ⟨a, S⟩ := y
  obtain rfl := mem_pure h₄
  exact le.trans (by norm_num)

attribute [local irreducible] HashTree.grow HashTree.climb Common.each pointAt work in
theorem welcomes : Welcomes := by
  intro Γ H K g b s x y z f π more h reads
  obtain ⟨hb, hn, hter, small⟩ := h.formed
  have hf := h.commits
  rw [fixed_eval g (noDraw_commit _ _)] at hf
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hf
  obtain ⟨hπ, shown⟩ := h.proves
  have pass := block_complete g honestGaps points h.drawn z h.solves.1 b s _ _ hter ((witness_eq h.solves.1 y).symm ▸ h.solves.2) hπ shown
  have nonce := nonce_lt g hπ
  rw [verdict Γ H K g b s _ _ more _ h.row reads hb hn small]
  refine congrArg some (decide_eq_true ⟨π, ?_, by rw [fixed_eval g (noDraw_check _ _ _ _ _)]; exact congrArg _ (eq_true pass)⟩)
  obtain ⟨tree, test, -⟩ := eval_commit g z b
  generalize Common.Hop.eval g (z.commit b) = f at *
  obtain ⟨tr, te, dg⟩ := f
  dsimp only at tree test
  obtain ⟨t, ht⟩ : ∃ t, Honest.startOf z ⟨tr, te, dg⟩ b s (fun c => x.entries c - held z.col c) (x.witness y) = t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, quotientsOf g z t = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, g (.points t q) = e := ⟨_, rfl⟩
  obtain ⟨n, u, hu, hn⟩ := mem_prove g hπ ht hq he
  have done := work_done g t q (valuesOf z e) (2 ^ 20) n
  rw [hu] at done
  obtain ⟨p₀, hp₀⟩ := shown
  obtain ⟨inj, ne⟩ := points_ok (he ▸ h.drawn (.points t q))
  replace done := done (Finset.ne_empty_of_mem (a := p₀) (by_contra fun c => hp₀ (by rw [hn]; exact if_neg c)))
  dsimp only at hn
  subst hn
  have g₁ : (b, s, dg, fun c => x.entries c - held z.col c, tr.top, te, t.2.2.2.2.2.2) = t := by subst ht; rfl
  refine recovers.2 Γ g b s dg _ _ _ tr (by rw [fixed_eval g (noDraw_grow noDraw_node _ _), ← tree]) rfl nonce ?_ (fun p => ?_) fun p v hv => ?_
  · exact card_places (h.drawn _)
  · dsimp only
    rw [g₁, done]
    split <;> simp [*]
  · dsimp only at hv ⊢
    split at hv
    swap; · cases hv
    cases hv
    have vals := Honest.leafValues_true z h.solves.1.2.2 (g (.degree b tr.top)) inj ne p
    rw [← test] at vals
    rw [g₁, he, show Fin.ofNat 8192 p = p from Fin.ext (Nat.mod_eq_of_lt p.2)]
    exact ⟨rfl, congrArg (fun l => g (.leaf b p l (z.salt p))) vals⟩

end Refine.Glaze.Argument
