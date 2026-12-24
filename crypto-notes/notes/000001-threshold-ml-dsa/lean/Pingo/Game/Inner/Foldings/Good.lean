import Pingo.Game.Inner.Foldings.Masks
import Pingo.Game.Inner.Ledger.Backed
import Pingo.Game.Inner.Ledger.Host

/-! # Pingo: what a run keeps of the hidden masks of foldings

For a uniform table `φ`, the hidden masks are moved by `G φ` and the provers hold the vectors `V φ`. A mask that was not read is moved
by `φ` itself, and the vector of an open folding is affine in the move of its `x⋆`. -/
noncomputable section
namespace Pingo.Game.FoldHop
open Classical Finset Function
open Common Coin Relation Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {l : Ledger Γ} {s s' : St Γ} {G : Moves Γ → Moves Γ} {V : Moves Γ → Vecs Γ}
  {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {x : Inner Γ} {a : x.Ans} {ct : Dig} {j : Place Γ}

/-- No call has read the mask. -/
def Unread (l : Ledger Γ) (c : Mask Γ) : Prop := ∀ y ∈ l.place c.1, ∀ j, y.2.2.S j = c.2.2.1 → l.weighed c.1 j ≠ none →
  ∃ n b, c.2.2.2 = some (n, b) ∧ (l.folded c.1 j).length < n.val
/-- The vectors `v` of party `i` on a content, with `n` levels left. -/
def Affine (ct : Dig) (i : Party Γ) (n : ℕ) (v : Moves Γ → (ℕ → F) × (ℕ → F)) : Prop :=
  ∃ (k : Serial) (z : Col Γ → F) (g₀ : Col Γ) (X D Y : ℕ → F), (∀ g a, z (g + a • g₀) = z g + a) ∧ Alive n D ∧
    ∀ φ, v φ = (X + z (φ (ct, k, i, none)) • D, Y)
structure Good (C : Finset (Party Γ)) (l : Ledger Γ) (s : St Γ) (G : Moves Γ → Moves Γ) (V : Moves Γ → Vecs Γ) : Prop where
  legal : Legal C l
  vals : ∀ ct j, l.proved ct j ≠ none → s.vals ct j ≠ none
  fresh : ∀ c, Unread l c → ∀ φ, G φ c = φ c
  affine : ∀ ct j, ∀ y ∈ l.place ct, l.weighed ct j ≠ none → ∀ n, (l.folded ct j).length + (n + 1) = 9 →
    Affine ct (y.2.2.S j) (n + 1) (V · ct j)

theorem Unread.tail (u : l.Allows C T pick x) {c} (h : Unread (⟨x, a⟩ :: l) c) : Unread l c := fun y hy j hj hw =>
  let ⟨n, b, e, lt⟩ := h y (u.place hy) j hj (ne_none_of (fun _ => u.weighed) hw)
  ⟨n, b, e, folded_prefix.length_le.trans_lt lt⟩
theorem proved_of_weighed (h : Legal C l) (w : l.weighed ct j ≠ none) : l.proved ct j ≠ none := by
  obtain ⟨⟨_, _⟩, e⟩ := Option.ne_none_iff_exists'.1 w
  exact h.backed ⟨_, weighed_mem e⟩
theorem honest_of_proved (h : Legal C l) (w : l.proved ct j ≠ none) : ∃ y ∈ l.place ct, y.2.2.S j ∉ C := by
  obtain ⟨⟨_, _⟩, e⟩ := Option.ne_none_iff_exists'.1 w
  exact h.backed (h.backed ⟨_, proved_mem e⟩).1
theorem folded_nil_of (h : Legal C l) (w : l.weighed ct j = none) : l.folded ct j = [] :=
  folded_eq_nil.2 fun _ m => (h.backed m).1 w

theorem good_nil (s : St Γ) (v : Vecs Γ) : Good C [] s id fun _ => v :=
  ⟨.nil, fun _ _ h => (h rfl).elim, fun _ _ _ => rfl, fun _ _ _ _ h => (h rfl).elim⟩
/-- A call other than those of a folding. -/
theorem Good.other (h : Good C l s G V) (u : l.Allows C T pick x) (n : ¬ Folds x)
    (v : ∀ ct j, proved (⟨x, a⟩ :: l) ct j ≠ none → s'.vals ct j ≠ none) : Good C (⟨x, a⟩ :: l) s' G V := by
  refine ⟨h.legal.cons a u, v, fun c hc => h.fresh c (hc.tail u), fun ct j y hy w m e => ?_⟩
  rw [weighed_skip (x := x) _ _ fun q => n (by subst q; trivial)] at w
  rw [folded_skip (x := x) _ _ fun q => n (by subst q; trivial)] at e
  obtain ⟨y', hy', -⟩ := honest_of_proved h.legal (proved_of_weighed h.legal w)
  cases (u.place hy').symm.trans hy
  exact h.affine ct j y hy' w m e
/-- A call of the folding of `j` on `ct`, where `τ` moves masks that the call has read. -/
theorem Good.fold (h : Good C l s G V) (u : l.Allows C T pick x) (hx : (∃ w, x = .weights ct j w) ∨ ∃ z, x = .coin ct j z) {y}
    (hy : y ∈ l.place ct) {τ : Moves Γ → Moves Γ} {W : Moves Γ → Vecs Γ}
    (hτ : ∀ φ c, τ φ c = φ c ∨ (c.1, c.2.2.1) = (ct, y.2.2.S j) ∧
      ∀ n b, c.2.2.2 = some (n, b) → n.val ≤ (folded (⟨x, a⟩ :: l) ct j).length)
    (hW : ∀ φ c i, (c, i) ≠ (ct, j) → W φ c i = V φ c i)
    (own : ∀ n, (folded (⟨x, a⟩ :: l) ct j).length + (n + 1) = 9 → Affine ct (y.2.2.S j) (n + 1) fun φ => W (τ φ) ct j) :
    Good C (⟨x, a⟩ :: l) s (fun φ => G (τ φ)) fun φ => W (τ φ) := by
  have p c : place (⟨x, a⟩ :: l) c = l.place c := by rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have q c i : proved (⟨x, a⟩ :: l) c i = l.proved c i := by rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have w : weighed (⟨x, a⟩ :: l) ct j ≠ none := by
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp
    · exact u.1
  refine ⟨h.legal.cons a u, fun c i e => h.vals c i (q c i ▸ e), fun c hc φ => ?_, fun c i y' hy' w' m e => ?_⟩
  · rw [h.fresh c (hc.tail u)]
    refine (hτ φ c).elim id fun ⟨e, le⟩ => ?_
    obtain ⟨c, k, i, m⟩ := c
    cases e
    obtain ⟨n, b, e, lt⟩ := hc y (p _ ▸ hy) j rfl w
    exact absurd (le n b e) (not_le.2 lt)
  rw [p] at hy'
  by_cases d : (c, i) = (ct, j)
  · cases d; cases hy.symm.trans hy'; exact own m e
  have : weighed (⟨x, a⟩ :: l) c i = l.weighed c i ∧ folded (⟨x, a⟩ :: l) c i = l.folded c i := by
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨by rw [weighed_hit, if_neg (Ne.symm d)], rfl⟩
    · exact ⟨rfl, by rw [folded_hit, if_neg (Ne.symm d)]⟩
  obtain ⟨k, z, g₀, X, D, Y, hz, hD, hv⟩ := h.affine c i y' hy' (this.1 ▸ w') m (this.2 ▸ e)
  refine ⟨k, z, g₀, X, D, Y, hz, hD, fun φ => ?_⟩
  refine (hW _ c i d).trans ((hv _).trans ?_)
  rcases hτ φ (c, k, y'.2.2.S i, none) with e | ⟨e, -⟩
  · rw [e]
  · obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    cases hy.symm.trans hy'
    exact (d (congrArg _ (y.2.2.S.injective e'))).elim
end Pingo.Game.FoldHop
