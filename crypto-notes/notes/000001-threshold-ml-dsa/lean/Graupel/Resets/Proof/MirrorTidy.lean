import Graupel.Resets.Proof.MirrorLink
/-! # Graupel under copies: the requests that fix w and open commitments on a view -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (go go_bind go_forM)
open Graupel.Resets.Wide (Memory Live Content Fixed Grows)
variable {E : Evaluator} {G : Scene E} {s : Real E} {m m₁ : Memory E} {p : Process E} {q : Thin E} {r : ℕ} {x : Input}

theorem settle_asked (W : Content E) (a) : (G.ask (.settle W a) m).2.asked = m.asked := by
  simp only [ask_settle]; split_ifs <;> rfl
theorem unseal_asked (j) (W : Content E) (a) : (G.ask (.unseal j W a) m).2.asked = m.asked := by
  rcases e : m.at' j W.toFixed a with _ | ⟨u, h, c⟩
  · simp only [ask, Wide.Code.serve, e]; rfl
  · rw [ask_unseal G m e]; dsimp only; split_ifs <;> rfl
/-- After these requests, w is fixed and all honest commitments are opened on W, if all honest signers took W. -/
theorem Starts.tidy (S : G.Starts s m p q r x) (low : G.Low s m₁) (W : Content E) (ne : (G.P.honest W.t.signers).Nonempty) :
    ∃ m₂, go G.below (tidy W) m₁ = ((), m₂) ∧ G.Low s m₂ ∧ Grows m₁ m₂ ∧ m₂.asked = m₁.asked ∧
      ((∀ k ∈ G.P.honest W.t.signers, (m₁.asked (k, W)).isSome) → m₂.Shown G.P W) := by
  let All := ∀ k ∈ G.P.honest W.t.signers, (m₁.asked (k, W)).isSome
  have one := go_forM G.below (f := fun a => wide (.settle W a)) (fun rest t => G.Low s t ∧ Grows m₁ t ∧ t.asked = m₁.asked ∧
      (∀ a ∈ rest, a ∈ W.I) ∧ (All → ∀ a ∈ W.I, a ∈ rest ∨ t.settled (W.toFixed, a) = some W))
    (fun a rest t ⟨h1, h2, h3, h4, h5⟩ => by
      obtain ⟨c1, c2⟩ := S.ask h1 (c := .settle W a) trivial
      refine ⟨c1, h2.trans c2, (settle_asked W a).trans h3, fun _ u => h4 _ (List.mem_cons_of_mem _ u), fun all b u => ?_⟩
      rcases h5 all b u with v | v
      swap; · exact .inr (c2.settled _ _ v)
      rcases List.mem_cons.1 v with rfl | v
      exacts [.inr (reply_settle u ne (h3 ▸ all) c1.calm), .inl v]) W.I.sort (s := m₁)
    ⟨low, .refl _, rfl, fun _ => (mem_sort _).1, fun _ a u => .inl ((mem_sort _).2 u)⟩
  rw [Resets.tidy, go_bind]
  generalize (go G.below (W.I.sort.forM fun a => wide (.settle W a)) m₁).2 = t at one ⊢
  obtain ⟨h1, h2, h3, -, h4⟩ := one
  have fixed (all : All) (a) (u : a ∈ W.I) : t.settled (W.toFixed, a) = some W := (h4 all a u).resolve_left nofun
  have two := go_forM G.below (f := fun a => (W.t.signers.sort (· ≤ ·)).forM fun k => wide (.unseal k W a))
    (fun rest t' => G.Low s t' ∧ Grows t t' ∧ t'.asked = m₁.asked ∧ (All → ∀ a ∈ W.I, ∀ k ∈ W.t.signers, ∀ u ∈ t.at' k W.toFixed a,
      a ∈ rest ∨ t'.opened u.2.1))
    (fun a rest t' ⟨g1, g2, g3, g4⟩ => by
      have := go_forM G.below (f := fun k => wide (.unseal k W a)) (fun left v => G.Low s v ∧ Grows t v ∧ v.asked = m₁.asked ∧
          (All → ∀ b ∈ W.I, ∀ k ∈ W.t.signers, ∀ u ∈ t.at' k W.toFixed b, (b ∈ rest ∨ b = a ∧ k ∈ left) ∨ v.opened u.2.1))
        (fun k left v ⟨f1, f2, f3, f4⟩ => by
          obtain ⟨c1, c2⟩ := S.ask f1 (c := .unseal k W a) trivial
          refine ⟨c1, f2.trans c2, (unseal_asked k W a).trans f3, fun all b hb j hj u hu => ?_⟩
          rcases f4 all b hb j hj u hu with (w | ⟨rfl, w⟩) | w
          · exact .inl (.inl w)
          · rcases List.mem_cons.1 w with rfl | w
            exacts [.inr (reply_unseal (f2.at' hu) (f2.settled _ _ (fixed all b hb))), .inl (.inr ⟨rfl, w⟩)]
          · exact .inr (c2.opened _ w)) W.t.signers.sort (s := t')
        ⟨g1, g2, g3, fun all b hb k hk u hu => (g4 all b hb k hk u hu).imp_left fun w =>
          (List.mem_cons.1 w).symm.imp_right fun d => ⟨d, (mem_sort _).2 hk⟩⟩
      exact ⟨this.1, this.2.1, this.2.2.1, fun all b hb k hk u hu =>
        (this.2.2.2 all b hb k hk u hu).imp_left fun w => w.resolve_right fun d => nomatch d.2⟩)
    W.I.sort (s := t) ⟨h1, .refl _, h3, fun _ a u _ _ _ _ => .inl ((mem_sort _).2 u)⟩
  obtain ⟨g1, g2, g3, g4⟩ := two
  refine ⟨_, rfl, g1, h2.trans g2, g3, fun all a u => ⟨g2.settled _ _ (fixed all a u), fun k hk => ?_⟩⟩
  obtain ⟨-, y, e, -⟩ := (low.good.chain.asked (all k hk)).2.2 a u
  exact ⟨y, g2.at' (h2.at' e), (g4 all a u k (mem_sdiff.1 hk).1 y (h2.at' e)).resolve_left nofun⟩
end Graupel.Resets.Mirror.Scene
