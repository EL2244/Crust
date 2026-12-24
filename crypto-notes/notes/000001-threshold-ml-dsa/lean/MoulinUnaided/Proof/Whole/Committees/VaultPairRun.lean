import MoulinUnaided.Proof.Whole.Committees.VaultPairStep
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pair
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {H : Bytes → Out} {K : Kem} {f : Prf G T} {sk : Host N → Bytes}
  {tab : Slot N → Bytes} {v v' : Vault N T} {F F' : Table N T} {κ : Known G T → Option Block}

theorem Rel.sent (h : Rel K f sk tab v F v' F' κ) (l : List (Known G T × Heard G T)) :
    Rel K f sk tab v F { v' with sent := l } F' κ :=
  ⟨h.keys, h.drawn, h.lost, h.host, h.bound, h.agree, h.fresh, h.settled⟩
theorem Rel.read (h : Rel K f sk tab v F v' F' κ) (i : ℕ) :
    (v.keys[i]?.filter (·.1)).bind (·.2.getLeft?) = (v'.keys[i]?.filter (·.1)).bind (·.2.getLeft?) := by
  rw [h.keys, List.getElem?_map]
  cases e : v'.keys[i]? with
  | none => rfl
  | some y =>
    obtain ⟨b, k | n⟩ := y
    · cases b <;> rfl
    · have := (h.drawn _ (List.mem_of_getElem? e) n rfl).1
      simp only at this; subst this; rfl
theorem le_add {γ : Type} {g : (γ × Vault N T) × Table N T → ℝ≥0∞} {g' : (γ × Vault N T) × Table N T × (Known G T → Option Block) → ℝ≥0∞}
    (hg : ∀ r v F v' F' κ, Rel K f sk tab v F v' F' κ → g ((r, v), F) ≤ g' ((r, v'), F', κ)) (hl : v.keys.length = v'.keys.length)
    {b b' : Bool} {e e' : Block ⊕ Known G T} {F₁ F₁' κ'} (hr : Rel K f sk tab (v.add b e).2 F₁ (v'.add b' e').2 F₁' κ')
    (r : ℕ → γ) : g ((r (v.add b e).1, (v.add b e).2), F₁) ≤ g' ((r (v'.add b' e').1, (v'.add b' e').2), F₁', κ') := by
  have := hg (r v.keys.length) _ _ _ _ _ hr
  simpa only [Vault.add, hl] using this
theorem Rel.call (h : Rel K f sk tab v F v' F' κ) (hA : Apart tab) (y : Svc N T) {g : (y.Reply × Vault N T) × Table N T → ℝ≥0∞}
    {g' : (y.Reply × Vault N T) × Table N T × (Known G T → Option Block) → ℝ≥0∞}
    (hg : ∀ r v F v' F' κ, Rel K f sk tab v F v' F' κ → g ((r, v), F) ≤ g' ((r, v'), F', κ))
    (ht : ∀ r F' κ n, κ n = none → g' (r, F', κ) = mean (unif Block) fun u => g' (r, F', update κ n (some u))) :
    mean (distM H ((vault f 1 tab y v).serve (random K sk) F)) g ≤
      mean (distM H ((vault f 2 tab y v').serve (drawing K f sk) (F', κ))) g' := by
  cases y with
  | pair u L ct =>
    cases hb : v'.host u.sender with
    | none =>
      have hb1 : v.host u.sender = none := h.host ▸ hb
      simp only [vault, hb, hb1]
      rw [mean_serve_pure, mean_serve_pure]
      exact le_add hg h.length (h.add true 0) id
    | some b =>
      have hb1 : v.host u.sender = some b := h.host ▸ hb
      by_cases hr : v'.host u.receiver = some u.slot.1
      · refine le_trans (h.pair (H := H) hA u b L ct hr hb (g' := fun r κ => g' (r, F', κ))
          (fun r v F v' κ hr => hg _ _ _ _ _ _ hr) fun r κ n hn => ht r F' κ n hn) (le_of_eq ?_)
        simp only [vault, hb, hr, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
        rw [mean_serve_pure]
        rfl
      · have hr1 : ¬ v.host u.receiver = some u.slot.1 := h.host ▸ hr
        simp only [vault, hb, hb1, hr, hr1, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [mean_serve_pure, mean_serve_pure]
        exact le_add hg h.length (h.add true 0) id
  | pairC j i own L ct =>
    cases hb : v'.host j with
    | none =>
      have hb1 : v.host j = none := h.host ▸ hb
      simp only [vault, hb, hb1]
      rw [mean_serve_pure, mean_serve_pure]
      exact le_add hg h.length (h.add true 0) id
    | some b =>
      have hb1 : v.host j = some b := h.host ▸ hb
      simp only [vault, hb, hb1]
      rw [mean_serve_bind, mean_serve_bind]
      refine h.opened _ _ (fun a b L c e => by cases e; exact i.2) fun w F₁ F₁' hr => ?_
      rw [mean_serve_pure, mean_serve_pure]
      exact le_add hg hr.length (hr.add true _) id
  | bind g₀ =>
    simp only [vault]
    rw [mean_serve_pure, mean_serve_pure]
    exact hg _ _ _ _ _ _ (h.bind g₀)
  | outside a ct z =>
    simp only [vault]
    rw [mean_serve_map, mean_serve_map]
    exact h.opened _ _ (fun a b L c e => by cases e) fun w F₁ F₁' hr => hg _ _ _ _ _ _ hr
  | eval i x =>
    simp only [vault]
    rw [mean_serve_map, mean_serve_map, h.value, h.value']
    refine hg _ _ _ _ _ _ ?_
    have e : v.key i = .inl _ := h.key i
    split
    · rename_i e' ; rw [e] at e'; cases e'
    · split
      · exact h.sent _
      · exact h
  | test i e t =>
    simp only [vault, Vault.Unsent, show ¬ 3 ≤ 1 by omega, show ¬ 3 ≤ 2 by omega, false_and, if_false]
    rw [mean_serve_map, mean_serve_map, h.value, h.value']
    exact hg _ _ _ _ _ _ h
  | agree i i' =>
    simp only [vault]
    rw [mean_serve_pure, mean_serve_pure]
    refine hg _ _ _ _ _ _ (h.flag fun ne e => ne ?_)
    rw [h.key, h.key, e]
  | lose =>
    simp only [vault]
    rw [mean_serve_pure, mean_serve_pure]
    exact hg _ _ _ _ _ _ (h.flag id)
  | read i =>
    simp only [vault]
    rw [mean_serve_pure, mean_serve_pure, h.read]
    exact hg _ _ _ _ _ _ h
theorem wins_rel (hA : Apart tab) (p : Over (Svc.Reply (N := N) (T := T)) Bool) :
    ∀ {v F v' F' κ}, Rel K f sk tab v F v' F' κ → wins H f tab (random K sk) 1 p v F ≤ wins H f tab (drawing K f sk) 2 p v' (F', κ) := by
  induction p with
  | ret b =>
    intro v F v' F' κ h
    rw [wins_ret, wins_ret]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      simp only [Bool.or_eq_true] at h1 h2
      push Not at h2
      rcases h1 with h1 | h1
      · simp_all
      · exact absurd (h.lost h1) (by simpa using h2.2)
    · exact bot_le
    · exact le_rfl
  | coin n k ih =>
    intro v F v' F' κ h
    rw [wins_coin, wins_coin]; exact mean_mono _ fun i _ => ih i h
  | ask x k ih =>
    intro v F v' F' κ h
    cases x with
    | base a => rw [wins_base, wins_base]; exact mean_mono _ fun r _ => ih r h
    | ora y =>
      rw [wins_ora, wins_ora]
      exact h.call hA y (fun r v F v' F' κ hr => ih r hr) fun r F' κ n hn => wins_touch H K f sk tab _ _ n F' κ hn
end MoulinUnaided.Whole.Pairwise.OnHosts.Pair
