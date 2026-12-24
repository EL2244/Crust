import Model.Skel.Multi
import Model.Skel.First
/-! Programs under an oracle function, and simulations that complete a lazy state. -/
namespace Skel.U
open Skel Skel.Prog Skel.Dist
variable {X A B Q α β τ : Type}

def fixed (O : X → A) : Step Unit X A := fun _ x => Dist.pure (O x, ())
/-- The law of the output under the oracle function O. -/
def under (O : X → A) (T : Prog X A α) : Dist α := (T.run (fixed O) ()).map Prod.fst

theorem E_under (O : X → A) (T : Prog X A α) (g : α → Rat) : (under O T).E g = (T.run (fixed O) ()).E fun r => g r.1 := E_map ..
theorem under_ret (O : X → A) (a : α) (g : α → Rat) : (under O (.ret a)).E g = g a := by simp [under, run]
theorem under_ask (O : X → A) (x : X) (k : A → Prog X A α) (g : α → Rat) : (under O (.ask x k)).E g = (under O (k (O x))).E g := by
  simp [under, run, fixed]
theorem under_coin (O : X → A) (d : Dist β) (k : β → Prog X A α) (g : α → Rat) :
    (under O (.coin d k)).E g = d.E fun b => (under O (k b)).E g := by simp [under, run]
theorem under_bind (O : X → A) (T : Prog X A α) (f : α → Prog X A β) (g : β → Rat) :
    (under O (T.bind f)).E g = (under O T).E fun a => (under O (f a)).E g := by simp only [E_under, E_run_bind]
theorem under_map (O : X → A) (T : Prog X A α) (f : α → β) (g : β → Rat) :
    (under O (T.map f)).E g = (under O T).E fun a => g (f a) := by simp only [E_under, E_run_map]
theorem under_fail (O : X → A) (g : α → Rat) : (under O (Prog.fail : Prog X A α)).E g = 0 := by simp [E_under]
/-- A game of a program T with a wrapper, under O, is the run of T against the steps of the wrapper under O. -/
theorem under_via (O : X → A) (impl : τ → Q → Prog X A (B × τ)) (T : Prog Q B α) (t : τ) (g : α × τ → Rat) :
    (under O (T.via impl t)).E g = (T.run (fun t q => under O (impl t q)) t).E g := by
  induction T generalizing t with
  | ret a => simp [via, under_ret, run]
  | ask q k ih => simp only [via, under_bind, run, E_bind, ih]
  | coin d k ih => simp only [via, under_coin, run, E_bind, ih]
/-- On paths with answers in V, all points lie in xs. -/
def Within (V : List A) (xs : List X) : Prog X A α → Prop
  | .ret _ => True
  | .ask x k => x ∈ xs ∧ ∀ y ∈ V, Within V xs (k y)
  | .coin d k => ∀ b, d.Supp b → Within V xs (k b)
theorem Within.mono {V : List A} {xs xs' : List X} (hx : ∀ x ∈ xs, x ∈ xs') {T : Prog X A α} (h : Within V xs T) :
    Within V xs' T := by
  induction T with
  | ret a => trivial
  | ask x k ih => exact ⟨hx x h.1, fun y hy => ih y (h.2 y hy)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem exists_within (V : List A) (T : Prog X A α) : ∃ xs, Within V xs T := by
  induction T with
  | ret a => exact ⟨[], trivial⟩
  | ask x k ih =>
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice ih
    exact ⟨x :: V.flatMap F, by simp, fun y hy => (hF y).mono fun z hz => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨y, hy, hz⟩)⟩
  | coin d k ih =>
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice ih
    exact ⟨d.atoms.flatMap fun a => F a.1, fun b ⟨w, hw, _⟩ => (hF b).mono fun z hz => List.mem_flatMap.2 ⟨(b, w), hw, hz⟩⟩
theorem unif_supp {u : List A} {y : A} (h : (unif u).Supp y) : y ∈ u := by
  obtain ⟨w, hw, _⟩ := h
  obtain ⟨z, hz, e⟩ := List.mem_map.1 hw
  cases e; exact hz

variable [DecidableEq X] {uY : List A}
theorem look_snd {τ : Table X A} {x : X} {y : A} (h : look τ x = some y) : y ∈ τ.map Prod.snd := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨x', y'⟩ := e
    simp only [look] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (ih h)
theorem fill_keeps (xs : List X) (τ : Table X A) {τ' : Table X A} (h : (fill uY xs τ).Supp τ') :
    (∀ x y, look τ x = some y → look τ' x = some y) ∧ ∀ x y, look τ' x = some y → y ∈ uY ∨ look τ x = some y := by
  induction xs generalizing τ with
  | nil => rw [supp_pure h]; exact ⟨fun _ _ h => h, fun _ _ h => .inr h⟩
  | cons x xs ih =>
    obtain ⟨r, hr, h⟩ := supp_bind h
    obtain ⟨a, b⟩ := ih r.2 h
    unfold lazy at hr
    split at hr
    · rw [supp_pure hr] at a b; exact ⟨a, b⟩
    · next hn =>
      obtain ⟨y, hy, rfl⟩ := supp_map hr
      refine ⟨fun z w hz => a z w ?_, fun z w hz => ?_⟩
      · simp only [look]; split
        · next e => rw [← e, hn] at hz; cases hz
        · exact hz
      · rcases b z w hz with c | c
        · exact .inl c
        · simp only [look] at c; split at c
          · cases c; exact .inl (unif_supp hy)
          · exact .inr c
theorem run_full {V : List A} {xs : List X} {τ : Table X A} {O : X → A} (hO : ∀ x ∈ xs, look τ x = some (O x) ∧ O x ∈ V)
    (T : Prog X A α) (h : Within V xs T) (g : α → Rat) : (T.run (lazy uY) τ).E (fun r => g r.1) = (under O T).E g := by
  induction T with
  | ret a => simp [run, under_ret]
  | ask x k ih => simp only [run, E_bind]; rw [E_lazy_some (hO x h.1).1, under_ask]; exact ih _ (h.2 _ (hO x h.1).2)
  | coin d k ih => simp only [run, E_bind, under_coin]; exact E_congr_supp fun b hb => ih b (h b hb)
/-- **What holds under every oracle function that extends the table holds under the lazy oracle.** -/
theorem lazy_le_of_under (hY : uY ≠ []) (T : Prog X A α) (T' : Prog X A β) (τ : Table X A) (g : α → Rat) (g' : β → Rat)
    (h : ∀ O : X → A, (∀ x y, look τ x = some y → O x = y) → (under O T).E g ≤ (under O T').E g') :
    (T.run (lazy uY) τ).E (fun r => g r.1) ≤ (T'.run (lazy uY) τ).E fun r => g' r.1 := by
  obtain ⟨y₀, -⟩ := List.exists_mem_of_ne_nil uY hY
  obtain ⟨xs, h1⟩ := exists_within (uY ++ τ.map Prod.snd) T
  obtain ⟨xs', h2⟩ := exists_within (uY ++ τ.map Prod.snd) T'
  rw [lazy_eq_eager hY T (xs ++ xs'), lazy_eq_eager hY T' (xs ++ xs')]
  refine E_mono_supp fun τ' hτ => ?_
  obtain ⟨a, b⟩ := fill_keeps _ _ hτ
  have hO : ∀ x ∈ xs ++ xs', look τ' x = some ((look τ' x).getD y₀) ∧ (look τ' x).getD y₀ ∈ uY ++ τ.map Prod.snd := fun x hx => by
    cases e : look τ' x with
    | none => exact absurd e ((fill_total _ _ hτ).1 x hx)
    | some y => exact ⟨rfl, List.mem_append.2 ((b x y e).imp id look_snd)⟩
  rw [run_full hO T (h1.mono fun _ => List.mem_append_left _), run_full hO T' (h2.mono fun _ => List.mem_append_right _)]
  exact h _ fun x y e => by rw [a x y e]; rfl
section
variable {σ σ' : Type} {st : Step σ Q B} {st' : Step σ' Q B} (cmp : σ → Dist σ') (Inv : σ → Prop)
/-- The eager system, on the completion of a lazy state, does no better than the lazy one. -/
theorem ksim_down (keep : ∀ s q r, Inv s → (st s q).Supp r → Inv r.2)
    (step : ∀ s q, Inv s → ∀ G : B × σ' → Rat, (∀ r, 0 ≤ G r) →
      (cmp s).E (fun s' => (st' s' q).E G) ≤ (st s q).E fun r => (cmp r.2).E fun t => G (r.1, t))
    (T : Prog Q B α) (s : σ) (hs : Inv s) (g : α × σ' → Rat) (hg : ∀ r, 0 ≤ g r) :
    (cmp s).E (fun s' => (T.run st' s').E g) ≤ (T.run st s).E fun r => (cmp r.2).E fun t => g (r.1, t) := by
  induction T generalizing s with
  | ret a => simp only [run, E_pure]; exact Rat.le_refl
  | ask q k ih =>
    simp only [run, E_bind]
    refine Rat.le_trans (step s q hs (fun r => ((k r.1).run st' r.2).E g) fun r => E_nonneg _ hg) ?_
    exact E_mono_supp fun r hr => ih r.1 r.2 (keep s q r hs hr)
  | coin d k ih =>
    simp only [run, E_bind]; rw [E_comm]
    exact E_mono _ fun b => ih b s hs
/-- The lazy system does no better than the eager one on the completion. -/
theorem ksim_up (keep : ∀ s q r, Inv s → (st s q).Supp r → Inv r.2)
    (step : ∀ s q, Inv s → ∀ G : B × σ' → Rat, (∀ r, 0 ≤ G r) →
      (st s q).E (fun r => (cmp r.2).E fun t => G (r.1, t)) ≤ (cmp s).E fun s' => (st' s' q).E G)
    (T : Prog Q B α) (s : σ) (hs : Inv s) (g : α × σ' → Rat) (hg : ∀ r, 0 ≤ g r) :
    (T.run st s).E (fun r => (cmp r.2).E fun t => g (r.1, t)) ≤ (cmp s).E fun s' => (T.run st' s').E g := by
  induction T generalizing s with
  | ret a => simp only [run, E_pure]; exact Rat.le_refl
  | ask q k ih =>
    simp only [run, E_bind]
    refine Rat.le_trans (E_mono_supp fun r hr => ih r.1 r.2 (keep s q r hs hr)) ?_
    exact step s q hs (fun r => ((k r.1).run st' r.2).E g) fun r => E_nonneg _ hg
  | coin d k ih =>
    simp only [run, E_bind]; rw [E_comm]
    exact E_mono _ fun b => ih b s hs
end

end Skel.U
