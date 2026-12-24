import Rime.Mldsa87.Proof.BoxJoinEasy
import Rime.Mldsa87.Proof.BoxJoinFacts
import Rime.Mldsa87.Proof.BoxJoinMoreBase
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  (g : (z : Sp W) → SV W Cn z)
theorem ih_deal (img : PieceSet (Gs ρ W) → Vec 8 Fq) (k : Relay ρ W) : ih C' O (.deal img) k =
    if k.asked then (·, { k with dealt := true }) <$> below (.deal (∑ C ∈ univ.erase C', img C)) else pure (none, k) := rfl
theorem ans_deal_new {t : Ideal.State ρ W.qC} (rest : Vec 8 Fq) (hd : t.dealt = none) : RH C' O g (.inl (.deal rest)) t =
    PMF.pure (some (t.star rest), { t with dealt := some (t.star rest, t.star rest + rest) }) := congrArg PMF.pure (if_pos hd)
theorem ans_deal_old {t : Ideal.State ρ W.qC} (rest : Vec 8 Fq) (hd : t.dealt ≠ none) : RH C' O g (.inl (.deal rest)) t =
    PMF.pure (none, t) := congrArg PMF.pure (if_neg hd)
theorem step_deal (hf : Facts C' O) (img : PieceSet (Gs ρ W) → Vec 8 Fq) : StepOk C' O g (.deal img) := by
  intro s u F F' h _ le
  rw [mean_left_pure C' O g _ s F (s.deal C' img).1 (s.deal C' img).2 rfl, mean_rightHost, ih_deal]
  by_cases ha : s.asked = true
  · rw [if_pos (h.asked.trans ha)]
    rcases e : s.img with _ | im
    · have star (v) : u.2.star v = image s.k.A s.k.s := congrFun h.star v
      rw [Front.deal, if_pos ⟨ha, e⟩, law_below C' O g _ _ (ans_deal_new C' O g _ (by rw [h.dealt, e]; rfl)), mean_pure, star]
      refine le _ _ _ { h with
        dealt := ?_
        dealt' := rfl
        had := nofun }
      show some (_, _ + _) = some (_, ∑ C, update img C' (image s.k.A s.k.s) C)
      rw [sum_update_of_mem (mem_univ C'), sdiff_singleton_eq_erase]
    · rw [Front.deal, if_neg (fun k => by rw [k.2] at e; cases e),
        law_below C' O g _ _ (ans_deal_old C' O g _ (by rw [h.dealt, e]; nofun)), mean_pure]
      exact le _ _ _ { h with dealt' := by rw [e]; rfl }
  · rw [if_neg (h.asked ▸ ha), Front.deal, if_neg fun k => ha k.1, law_pure]
    exact le _ _ _ h
theorem ih_load (i : Fin ρ.n) (E : Pieces ρ W) (k : Relay ρ W) : ih C' O (.load i E) k =
    pure (if k.dealt ∧ i ∉ W.C ∧ k.shares i = none then (true, { k with shares := update k.shares i (some E) }) else (false, k)) := rfl
theorem step_load (hf : Facts C' O) (i : Fin ρ.n) (E : Pieces ρ W) : StepOk C' O g (.load i E) := by
  intro s u F F' h dead le
  have hn : s.shares i = none ↔ u.1.shares i = none := by rw [h.shares]; exact Option.map_eq_none_iff
  rw [mean_left_pure C' O g _ s F (s.load C' i E).1 (s.load C' i E).2 rfl]
  by_cases c : u.1.dealt = true ∧ i ∉ W.C ∧ u.1.shares i = none
  · rw [mean_right_pure C' O g _ u F' true ({ u.1 with shares := update u.1.shares i (some E) }, u.2)
      (by rw [ih_load, if_pos c]; rfl)]
    obtain ⟨im, e⟩ := Option.isSome_iff_exists.1 (h.dealt'.symm.trans c.1)
    have no {n x} (e' : s.book.toks n = some x) : False := by have := h.loaded e' i c.2.1; rw [c.2.2] at this; cases this
    have no' {tk a} (e' : s.book.slots tk = some a) : False := let ⟨_, p, _⟩ := h.ok.slot tk a e'; no p
    have two : s.load C' i E = (true, { s with shares := update s.shares i (some (cover C' s.k.s i E)) }) ∨
        s.load C' i E = (false, { s with lost := true }) := by
      unfold Front.load; rw [e]; dsimp only; rw [if_pos ⟨c.2.1, hn.2 c.2.2⟩]; exact ite_eq_or_eq _ _ _
    rcases two with q | q <;> rw [q]
    · refine le _ _ _ { h with
        shares := funext fun j => ?_
        had := fun z => by rw [show s.img = none from z] at e; cases e
        full := fun z j hj => ?_
        slots := fun tk a e' => (no' e').elim
        plans := fun _ _ e' => let ⟨_, _, p, _⟩ := h.plans _ _ e'; (no' p).elim }
      · by_cases k : j = i
        · subst k; simp
        · simp [update_of_ne k, h.shares]
      · by_cases k : j = i
        · subst k; simp
        · simpa [update_of_ne k] using h.full z j hj
    · exact (dead false { s with lost := true } rfl).trans_le zero_le'
  · rw [mean_right_pure C' O g _ u F' false u (by rw [ih_load, if_neg c]; rfl)]
    have q : s.load C' i E = (false, s) := by
      unfold Front.load; split
      · rename_i im e
        exact if_neg fun k => c ⟨by rw [h.dealt', e]; rfl, k.1, hn.1 k.2⟩
      · rfl
    rw [q]; exact le _ _ _ h
end Rime.Mldsa87.Box.Join
