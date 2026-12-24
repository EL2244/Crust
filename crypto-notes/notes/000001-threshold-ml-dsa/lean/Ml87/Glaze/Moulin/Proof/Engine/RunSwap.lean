import Ml87.Glaze.Moulin.Proof.Engine.RunSwapParts
-- A copy of `Moulin.Proof.Engine.RunSwap`, cut to what is used here, with no constant changed.
open Common Common.Coin Shared.Circuit Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type}
variable {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G} {i : ℕ} {x : FirstDraws G} {k k' : Cont G} {a : Run G}
theorem bind_on_leaves {Q β γ : Type} {R : Q → Type} {p : Coin.Prog Q R β} {f g : β → Coin.Prog Q R γ} (h : ∀ b, Leaf p b → f b = g b) :
    p >>= f = p >>= g := by
  induction p with
  | ret b => exact h b (.ret b)
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun c => ih c fun b hb => h b (.coin c hb))
  | ask y k ih => exact congrArg (Coin.Prog.ask y) (funext fun c => ih c fun b hb => h b (.ask c hb))
theorem fourFor_runs {e d y} (h : Leaf (w.fourFor μ e d) y) : y.2.runs = w.runs := by
  unfold World.fourFor World.four at h
  split at h
  · split at h
    · cases h; rfl
    · obtain ⟨_, -, rfl⟩ := leaf_map.1 h; rfl
  · cases h; rfl
theorem settle_swap {c : ℕ} (h : c ≠ i) (p) :
    (w.swap i x k).settle μ c a p = (fun r => (r.1, r.2.swap i x k)) <$> w.settle μ c a p := by
  rw [settle_eq, settle_eq, Functor.map_map]
  exact congrArg (· <$> _) (funext fun y => after_swap_other h y)
theorem answer_swap (hμ : μ.Hides) (ha : w.runs[i]? = some a) (hl : a.Leads) (y : Move F)
    (hy : y.Touches i → a.wait = none ∧ a.kept.isSome) :
    answer ρ s μ y (w.swap i x k) = (fun r => (r.1, r.2.swap i x k)) <$> answer ρ s μ y w := by
  have hi : i < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have hl' : ∀ b ∈ w.runs[i]?, b.Leads := fun b hb => by cases ha.symm.trans hb; exact hl
  cases y with
  | base y => simp only [answer]; split; exacts [by rw [Functor.map_map], rfl]
  | start j t =>
    have hs : (w.swap i x k).Starts ρ j t ↔ w.Starts ρ j t := by
      unfold World.Starts; rw [swap_length, countP_swap fun _ => rfl]
    by_cases h : w.Starts ρ j t
    · rw [answer_start ρ s μ h, answer_start ρ s μ (hs.2 h), swap_length, map_bind]
      refine congrArg _ (funext fun z => ?_)
      rcases z with z | z
      · have hp (b : Run G) : (w.swap i x k).push b = (w.push b).swap i x k := by
          simp only [World.swap, World.push]
          congr 1
          refine List.ext_getElem? fun c => ?_
          rw [List.getElem?_modify, List.getElem?_append, List.getElem?_append, List.length_modify, List.getElem?_modify]
          split
          · rfl
          · rw [show (fun a : Run G => if i = c then a.swap x k else a) = id from funext fun _ => if_neg (by omega), id_map]
        dsimp only
        rw [hp, settle_swap hi.ne']
      · rfl
    · rw [answer_start_not ρ s μ h, answer_start_not ρ s μ (mt hs.1 h)]; rfl
  | audit c =>
    by_cases h : c = i
    · subst h
      have hk := (hy rfl).2
      have h1 : a.kept.isNone = false := by simpa using hk
      have h2 : (a.swap x k).kept.isNone = false := h1
      simp only [answer, ha, swap_get ha, Option.filter, h1, h2]; rfl
    · simp only [answer, swap_other h]
      cases w.runs[c]?.filter (·.kept.isNone) with
      | none => rfl
      | some b => simp only [Option.elim_some, map_pure, World.swap, set_modify_other _ h]
  | coin e d =>
    have h1 (e d j) : (w.swap i x k).tag e d j = w.tag e d j := rfl
    have h2 (e d) : (w.swap i x k).Tagged e d = w.Tagged e d := rfl
    have h3 (e d) : (w.swap i x k).coin e d = w.coin e d := rfl
    have h4 (e d) : (w.swap i x k).NearTagged e d = w.NearTagged e d := rfl
    simp only [answer, h1, h2, h3, h4, four_swap hμ]
    split
    · split
      · rw [Functor.map_map, Functor.map_map]
      · rfl
    · rfl
  | pass c v =>
    have h2 (e d) : (w.swap i x k).Tagged e d = w.Tagged e d := rfl
    have h3 : (w.swap i x k).passed = w.passed := rfl
    simp only [answer, swap_at, h2, h3, hμ.gate]
    cases w.runs[c]? with
    | none => rfl
    | some b =>
      have h4 : μ.pass w c (if i = c then b.swap x k else b) v = μ.pass w c b v := by split; exacts [hμ.gate_own .., rfl]
      have h5 : (if i = c then b.swap x k else b).Leads = b.Leads := by split <;> rfl
      have h6 : (if i = c then b.swap x k else b).kept = b.kept := by split <;> rfl
      have h7 : (if i = c then b.swap x k else b).dg = b.dg := by split <;> rfl
      simp only [Option.map_some, h4, h5, h6, h7]
      split
      · rw [Functor.map_map]; exact congrArg (· <$> _) (funext fun r => by split <;> rfl)
      · rfl
  | reply c r held off =>
    by_cases h : c = i
    · subst h
      rw [answer_reply_idle ρ s μ (w := w) r held off fun b hb => by cases ha.symm.trans hb; exact (hy rfl).1,
        answer_reply_idle ρ s μ (w := w.swap c x k) r held off fun b hb => by
          cases (swap_get ha).symm.trans hb; simp [Run.swap, (hy rfl).1]]
      rfl
    by_cases hb : ∀ b ∈ w.runs[c]?, b.wait = none
    · rw [answer_reply_idle ρ s μ r held off hb, answer_reply_idle ρ s μ r held off (by rwa [swap_other h])]; rfl
    push Not at hb
    obtain ⟨b, hb, hw⟩ := hb
    obtain ⟨⟨e, k₁⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ s μ r held off hb hw, answer_reply ρ s μ r held off ((swap_other h).trans hb) hw]
    by_cases hA : w.Admits c b e r
    · rw [if_pos hA, if_pos (admits_swap'.2 hA), fourFor_swap hμ, bind_map_left, map_bind]
      refine bind_on_leaves fun z hz => ?_
      have := fourFor_runs hz ▸ hl'
      rw [heard_swap' hμ this, got_swap' hμ this, settle_swap h]
    · rw [if_neg hA, if_neg (mt admits_swap'.1 hA), map_pure]
      simp only [World.drop, World.swap, set_modify_other _ h]
  | look =>
    simp only [answer, map_pure]
    congr 2
    refine List.ext_getElem? fun c => ?_
    rw [List.getElem?_map, List.getElem?_map, swap_at, Option.map_map]
    refine congrArg (Option.map · _) (funext fun b => ?_)
    simp only [Function.comp]
    split
    · simp only [Run.swap]; cases b.wait <;> rfl
    · rfl
theorem earns_swap {H : Bytes → Out} {U : Upper F} {φ : Payoff U α} (hμ : μ.Hides)
    (hφ : ∀ f (w : World G) u x k, φ f (w.swap i x k) u = φ f w u) (ha : w.runs[i]? = some a) (hl : a.Leads)
    (hw : a.wait = none) (hk : a.kept.isSome) (A : Att F α) (u) :
    earns H U ρ s μ φ A (w.swap i x k) u = earns H U ρ s μ φ A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, earns_ret, hφ]
  | coin n f ih => rw [earns_coin, earns_coin]; exact congrArg _ (funext fun c => ih c ha u)
  | ask y K ih =>
    rw [earns_ask, earns_ask, lawMove, answer_swap hμ ha hl y fun _ => ⟨hw, hk⟩, lawU_map, mean_map]
    refine mean_congr _ fun r hr => ih _ ?_ _
    obtain ⟨b, hb, h⟩ := (moves_of_law hr).grows.runs i a ha
    rw [hb, h.done hw]
def Mode.at (μ : Mode F) (i : ℕ) (own : Code G) : Mode F := { μ with code := fun c => if c = i then own else μ.code c }
theorem answer_at (own : Code G) (y : Move F)
    (hy : ∀ j t, y = .start j t → w.runs.length = i → w.Starts ρ j t → (honest t.old).head? ≠ some j) :
    answer ρ s (μ.at i own) y w = answer ρ s μ y w := by
  cases y with
  | start j t =>
    by_cases h : w.Starts ρ j t
    · rw [answer_start ρ s _ h, answer_start ρ s μ h]
      have hc (x : FirstDraws G) : (μ.at i own).steps ρ s w.runs.length j t x = μ.steps ρ s w.runs.length j t x := by
        unfold Mode.steps
        split
        next hh => simp only [Mode.at, if_neg fun hi => hy j t rfl hi h hh]
        next => rfl
      simp only [hc]; rfl
    · rw [answer_start_not ρ s _ h, answer_start_not ρ s μ h]
  | _ => rfl
theorem earns_at {H : Bytes → Out} {U : Upper F} {φ : Payoff U α} (own : Code G) (hi : i < w.runs.length) (A : Att F α) (u) :
    earns H U ρ s (μ.at i own) φ A w u = earns H U ρ s μ φ A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, earns_ret]
  | coin n f ih => rw [earns_coin, earns_coin]; exact congrArg _ (funext fun c => ih c hi u)
  | ask y K ih =>
    rw [earns_ask, earns_ask, lawMove, answer_at own y fun _ _ _ h => (hi.ne' h).elim]
    exact mean_congr _ fun r hr => ih _ (hi.trans_le (moves_of_law hr).length) _
end Moulin.Engine
