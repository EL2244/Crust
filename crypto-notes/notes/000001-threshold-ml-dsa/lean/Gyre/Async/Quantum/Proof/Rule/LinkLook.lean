import Gyre.Async.Quantum.Proof.Rule.LinkLookRelay
noncomputable section
namespace Common.Link.Looks
open Classical Function Common.Ahead
open Gyre.Async.Base (table)
open scoped ENNReal
variable {X Y Q σ α : Type} {R : Q → Type} {D : Look X Y Q R σ} {o : Q → Bool} {part : X → Bool} {w v : ℕ}

theorem graph_congr (g : X → Y) {l l' : List X} (h : ∀ y, y ∈ l ↔ y ∈ l') : graph g l = graph g l' := by
  ext e
  simp only [graph, List.mem_toFinset, List.mem_map, h]
theorem go_fixed [Zero Y] (hD : D.Good o part w v) {S : Finset X} (g : X → Y) (s₀ : σ) (φ : Finset (X × Y) → ℝ≥0∞)
    (a : Prog Q R α) : ∀ s τ l l' T, (∀ y ∈ l, τ y = g y) → (∀ y, y ∈ l ↔ y ∈ l') → D.Ok g (· ∈ l) s → D.Along o S g a s →
    Within S g ((relay D o w s₀).go a (s, τ, l) T) ∧
      val (ans g) (fun _ => φ) ((relay D o w s₀).go a (s, τ, l) T) (graph g l) =
        val (D.kept o g) (fun _ z => φ (graph g z.2)) a (s, l') := by
  induction a with
  | ret a => exact fun s τ l l' T _ h _ _ => ⟨trivial, congrArg φ (graph_congr g h)⟩
  | draw p k ih =>
    exact fun s τ l l' T h1 h2 h3 h4 => ⟨fun b hb => (ih b s τ l l' T h1 h2 h3 (h4 b hb)).1,
      mean_congr _ fun b hb => (ih b s τ l l' T h1 h2 h3 (h4 b hb)).2⟩
  | ask x k ih =>
    intro s τ l l' T h1 h2 h3 ⟨h4, h5⟩
    rw [val_ask (D.kept o g), Look.kept]
    by_cases hx : o x
    · rw [if_pos hx] at h4
      rw [hD.still g x s hx] at h5
      have r : Runs S g (down (relay D o w s₀).ν (reply D o w x (s, τ, l)) T) (graph g l) (((D.h g x s).1, s, τ, l), T)
          (graph g l) := by
        rw [reply, if_pos hx]
        cases e : D.point x with
        | none =>
          rw [← hD.ask g τ x s hx (by simp [e])]
          exact .ret ..
        | some y =>
          rw [← hD.ask g (update τ y (g y)) x s hx (by simp [e])]
          exact .ask (c := .ask y) (h4 y e) (.ret ..)
      obtain ⟨i1, i2⟩ := ih _ s τ l l' T h1 h2 h3 h5
      obtain ⟨b1, b2⟩ := r.bind (fun r => (relay D o w s₀).go (k r.1.1) r.1.2 r.2) fun _ => φ
      simp only [if_pos hx, hD.still g x s hx]
      exact ⟨b1 i1, b2.trans i2⟩
    · rw [if_neg hx] at h4
      obtain ⟨τ', l₁, r, e1, e2⟩ := gather_runs (reads_of hD hx s l)
        (fun τ l => ((D.h τ x s).1, (D.h τ x s).2, τ, l)) h3 h4 (relay D o w s₀).ν T w 0 τ l h1 (fun _ h => h) (by simp) (by omega)
      rw [hD.loc _ g τ' x s hx h3 (fun y hy => e1 y ((e2 y).2 (.inr hy))) fun y hy => e1 y ((e2 y).2 (.inl hy))] at r
      obtain ⟨i1, i2⟩ := ih _ _ τ' l₁ (D.reads g x s ++ l') T e1 (fun y => by rw [e2, List.mem_append, h2])
        (hD.keep _ g x s hx (hD.mono _ _ g s h3 fun y hy => (e2 y).2 (.inr hy)) fun y hy => (e2 y).2 (.inl hy)) h5
      obtain ⟨b1, b2⟩ := r.bind (fun r => (relay D o w s₀).go (k r.1.1) r.1.2 r.2) fun _ => φ
      have e : (relay D o w s₀).go (.ask x k) (s, τ, l) T = _ := congrArg (fun t => (down _ t T).bind _) (if_neg hx)
      simp only [if_neg hx]
      rw [e]
      exact ⟨b1 i1, b2.trans i2⟩
end Common.Link.Looks
namespace Common.Link
open Classical Common.Link.Looks
theorem looked : Looked := fun W X Y T Q σ α R _ _ _ Γ z D o k a s S w v n g hΓ hD hk hR ha hs hS => by
  have ok (ω τ) : (D ω).Ok τ (· ∈ ([] : List X)) s := (hD ω).mono _ _ τ s (hs ω τ) fun _ => False.elim
  have key := hR W X Y T Γ (fun ω => relay (D ω) o w s) hΓ fun ω =>
    ⟨fits_of_own _ pointwise (own (c := fun _ => true) (hD ω) (fun _ s l hx => (reads_of (hD ω) hx s l).all) a n s 0 [] ha (ok ω 0)),
      fits_of_own _ pointwise (own (hD ω) (fun _ s l hx => reads_of (hD ω) hx s l) a n s 0 [] ha (ok ω 0)),
      fun x z ho hx => by simp only [relay, reply, ho, if_true, hk ω x hx]; trivial⟩
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal key))
  have go (ω τ φ) := go_fixed (hD ω) τ s φ a s 0 [] [] (fun _ => none) (by simp) (fun _ => Iff.rfl) (ok ω τ) (hS ω τ)
  refine Eq.trans (mean_congr _ fun ω _ => ?_) (PMF.bind_apply ..).symm
  refine Eq.trans (mean_congr _ fun f _ => ?_) (lazy_table S (Γ.Wins ω) ((relay (D ω) o w s).run a) ∅ (fun _ => none)
    fun τ _ => by rw [Relay.run_eq]; exact (go ω τ 0).1).symm
  rw [Relay.run_eq]
  exact (go ω _ fun D => ind (Γ.Wins ω D)).2.symm
end Common.Link
