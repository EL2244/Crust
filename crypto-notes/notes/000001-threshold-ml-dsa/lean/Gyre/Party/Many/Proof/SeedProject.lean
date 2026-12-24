import Gyre.Party.Many.Proof.SeedRead
/-! # Hosts with one draw for each move, and draws made at the start -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Member Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open scoped ENNReal
variable {p : Setup} {α σ : Type}

theorem both_ext {f f' : (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h h' : Move p → σ → PMF (Except Abort Bytes × σ)} {u : σ}
    (e : ∀ y, f y u = f' y u) (e' : ∀ x, h x u = h' x u) (x : Move p) : both f h x u = both f' h' x u := by
  cases x <;> simp only [both, e, e']
theorem both_bind {β : Type} (l : PMF β) {f : β → (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h : β → Move p → σ → PMF (Except Abort Bytes × σ)}
    (x : Move p) (u : σ) : (l.bind fun b => both (f b) (h b) x u) = both (fun y u => l.bind fun b => f b y u) (fun x u => l.bind fun b => h b x u) x u := by
  cases x <;> simp only [both]
theorem both_supp {f : (x : Label × Input) → σ → PMF (x.1.Out × σ)} {h : Move p → σ → PMF (Except Abort Bytes × σ)} {u : σ} {P Q : σ → Prop}
    (e : ∀ y, ∀ r ∈ (f y u).support, P r.2) (e' : ∀ x, ∀ r ∈ (h x u).support, Q r.2) (x : Move p) :
    ∀ r ∈ (both f h x u).support, (∃ y, x = .hash y) ∧ P r.2 ∨ Q r.2 := by
  cases x with
  | hash y => exact fun r hr => .inl ⟨⟨y, rfl⟩, e y r hr⟩
  | _ => exact fun r hr => .inr (e' _ r hr)
/-- The draws of early moves may be drawn at the start, for any host with a count of moves. -/
theorem early_late {a : ℕ} (f : (x : Label × Input) → σ → PMF (x.1.Out × σ)) (F : Move p → σ → Seed × Draw p → Except Abort Bytes × σ)
    (m : σ → ℕ) (hf : ∀ y u, ∀ r ∈ (f y u).support, m r.2 = m u) (hF : ∀ x u w, m (F x u w).2 = m u + 1)
    (𝒜 : Prog (Move p) Move.Reply α) (u : σ) (Φ : α × σ → ℝ≥0∞) :
    mean (lawWith (both f fun x u => (unif (Seed × Draw p)).map (F x u)) 𝒜 u) Φ = mean (unif (Early p a)) fun k =>
      mean (lawWith (both f fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w)) 𝒜 u) Φ := by
  have sp (k : Early p a) (x u) := both_supp (f := f) (h := fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w)) (u := u)
    (P := fun t => m t = m u) (Q := fun t => m t = m u + 1) (hf · u)
    (fun x r hr => by obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hF ..) x
  have agree (k k' : Early p a) (x u) (h : ∀ i : Fin a, m u = i.val → k i = k' i) :
      both f (fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w)) x u =
        both f (fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k' (m u) w)) x u := by
    have e : timed k (m u) = timed k' (m u) := by
      funext w; unfold timed; split
      · exact h _ rfl
      · rfl
    exact both_ext (fun _ => rfl) (fun x => by simp only [e]) x
  refine Gyre.Links.drawn_late (fun k : Early p a => both f fun x u => (unif (Seed × Draw p)).map fun w => F x u (timed k (m u) w))
    (fun u => {i : Fin a | i.val < m u}) _ (fun k x s r hr i hi => ?_) (fun k k' x s e => agree k k' x s fun i hi => e i (by simp [hi]))
    (fun k k' x s r e => ?_) (fun x s => ?_) Φ 𝒜 u
  · have := sp k x s r hr; simp only [Set.mem_ofPred_eq] at hi ⊢; omega
  · by_cases hx : ∃ y, x = .hash y
    · obtain ⟨y, rfl⟩ := hx; simp only [both]
    by_cases h : ∀ i : Fin a, m s = i.val → k i = k' i
    · rw [agree k k' x s h]
    push Not at h; obtain ⟨i, hi, ne⟩ := h
    by_contra c
    have z (k : Early p a) (h0) : m r.2 = m s + 1 := (sp k x s r ((PMF.mem_support_iff ..).2 h0)).elim (fun h => absurd h.1 hx) id
    have : m r.2 = m s + 1 := by
      by_contra n
      exact c ((not_not.1 fun h => n (z k h)).trans (not_not.1 fun h => n (z k' h)).symm)
    exact ne (e i (by simp [this, ← hi]))
  · rw [both_bind]
    refine both_ext (fun _ => (PMF.bind_const _ _).symm) (fun x => ext_mean fun φ => ?_) x
    simp only [mean_map, mean_bind]
    by_cases hm : m s < a
    · simp only [timed, dif_pos hm, mean_const]
      exact (mean_unif_eval (P := Fin a) (V := Seed × Draw p) ⟨m s, hm⟩ fun w => φ (F x s w)).symm
    · simp only [timed, dif_neg hm, mean_const]
variable (κ : Fixed) (K : ℕ) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool) (ids : Fin p.N → Seed)
/-- The game with drawn secrets on the whole table, with one draw for each move. -/
def whole' (v : Vault K) (s : Pt → Seed32) := both (σ := Drawn.State p) (fun x u => .pure (Drawn.reply κ ids (merge g s) u x, u)) fun x u =>
  (unif (Seed × Draw p)).map fun w => apply κ K g H E Ends dec wide ids v x u w.2
end Gyre.Party.Many.Seeds
