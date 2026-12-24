import LowerBounds.Aggregate.Proof.Signer
/-! # A skipped point frames its signer

The swap exchanges the oracle's values at `(μ, x)` and `(μ*, x)` for each value `x` that one of the signer's nonces gives.
It is a bijection of the coins. Outside rare events it turns an accepted run whose verifier skips the signer's point
into a win of the framing party. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

theorem run_eq {X Y O : Type} {H H' : X → Y} (p : Alg X Y O) (h : ∀ x ∈ asked H p, H x = H' x) :
    p.run H' = p.run H :=
  (Tree.run_congr H H' p fun q hq => h q.1 (List.mem_map_of_mem hq)).1.symm

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
variable (z : Coins A.Ω (D × W) C A.R Y F N L)

/-- The attempts of signer `j`. -/
def att (j : Fin N) (i : Fin L) : Option S := G.attempt (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (z.ys j i)
/-- The value `w₁` of attempt `i` of signer `j`. -/
def xs (j : Fin N) (i : Fin L) : W := G.commit (A.key z.ω j) (z.ys j i)
/-- The signatures when signer `j` leaves out attempt `i`. -/
def skip (j : Fin N) (i : Fin L) : Fin N → Option S := update (A.sigs G z) j (first (update (A.att G z j) i none))
/-- The digest of the framing party's message. -/
def star (j : Fin N) : D := A.digest z.ω j (pick z.f)

/-- The fresh digest is a listed digest, or begins one of the first `Q` points that are called. -/
def Stale (Q : ℕ) (j : Fin N) : Prop :=
  (∃ q ∈ (A.trace z (A.sigs G z)).take Q, q.1 = A.star pick z j) ∨ ∃ l, A.mu z.ω l = A.star pick z j
/-- The point of an attempt is among the first `Q` calls of the run that leaves this attempt out. -/
def Guessed (Q : ℕ) (j : Fin N) (i : Fin L) : Prop :=
  (A.mu z.ω j, A.xs G z j i) ∈ (A.trace z (A.skip G z j i)).take Q

/-- The swap, as a map on points. -/
def swapPt (j : Fin N) (q : D × W) : D × W :=
  if ∃ i, q.2 = A.xs G z j i then (Equiv.swap (A.mu z.ω j) (A.star pick z j) q.1, q.2) else q
/-- The swap, as a map on coins. -/
def swapped (j : Fin N) : Coins A.Ω (D × W) C A.R Y F N L := { z with H := z.H ∘ A.swapPt G pick z j }

theorem swapped_invol (j : Fin N) : Involutive fun z : Coins A.Ω (D × W) C A.R Y F N L => A.swapped G pick z j := by
  intro z
  have h : A.swapPt G pick (A.swapped G pick z j) j = A.swapPt G pick z j := rfl
  have h2 : ∀ q, A.swapPt G pick z j (A.swapPt G pick z j q) = q := by
    intro q; unfold swapPt
    by_cases hq : ∃ i, q.2 = A.xs G z j i
    · simp only [if_pos hq, Equiv.swap_apply_self]
    · simp only [if_neg hq]
  show ({ A.swapped G pick z j with H := (z.H ∘ A.swapPt G pick z j) ∘ A.swapPt G pick (A.swapped G pick z j) j } :
    Coins A.Ω (D × W) C A.R Y F N L) = z
  rw [h, comp_assoc, show A.swapPt G pick z j ∘ A.swapPt G pick z j = id from funext h2]
  rfl

theorem sigs_eq (j : Fin N) : A.sigs G z j = first (A.att G z j) := rfl

/-- A called point other than the signer's own is not moved by the swap. -/
theorem swapPt_fix {Q : ℕ} (hQ : (A.trace z (A.sigs G z)).length ≤ Q) {j : Fin N} {s : S} (hs : A.sigs G z j = some s) (hG : ∀ i, ¬ A.Guessed G z Q j i)
    (hS : ¬ A.Stale G pick z Q j) {q : D × W} (hq : q ∈ A.trace z (A.sigs G z))
    (hne : q ≠ (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s)) : A.swapPt G pick z j q = q := by
  unfold swapPt
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have h1 : q.1 ≠ A.star pick z j := fun e => hS (Or.inl ⟨q, by rwa [List.take_of_length_le hQ], e⟩)
    have h2 : q.1 ≠ A.mu z.ω j := by
      intro e
      have hq' : q = (A.mu z.ω j, A.xs G z j i) := Prod.ext e hi
      rcases first_drop (A.att G z j) i with hd | hd
      · apply hG i
        unfold Guessed skip
        rw [hd, ← sigs_eq, update_eq_self, ← hq', List.take_of_length_le hQ]; exact hq
      · rw [← sigs_eq, hs] at hd
        exact hne (hq'.trans (by rw [(G.correct _ _ _ _ hd).1]; rfl))
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  · rfl

/-- A point that set-up calls is not moved by the swap. -/
theorem swapPt_setup {Q : ℕ} (hQ : (A.trace z (A.sigs G z)).length ≤ Q) {j : Fin N} (hG : ∀ i, ¬ A.Guessed G z Q j i) (hS : ¬ A.Stale G pick z Q j) {q : D × W}
    (hq : q ∈ asked z.H (A.setup z.ω)) : A.swapPt G pick z j q = q := by
  unfold swapPt
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have h1 : q.1 ≠ A.star pick z j := fun e =>
      hS (Or.inl ⟨q, by rw [List.take_of_length_le hQ]; simp [trace, hq], e⟩)
    have h2 : q.1 ≠ A.mu z.ω j := fun e => hG i (by
      have hl : (asked z.H (A.setup z.ω)).length ≤ Q := le_trans (by simp [trace]) hQ
      unfold Guessed; rw [← show q = (A.mu z.ω j, A.xs G z j i) from Prod.ext e hi, trace, List.append_assoc,
        List.take_append, List.take_of_length_le hl]
      exact List.mem_append_left _ hq)
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  · rfl

/-- **A skipped point frames.** -/
theorem framed_of_miss {Q : ℕ} (hQ : (A.trace z (A.sigs G z)).length ≤ Q) {j : Fin N} (hA : A.Accepts G z) (hI : Injective (A.mu z.ω)) (hG : ∀ i, ¬ A.Guessed G z Q j i)
    (hS : ¬ A.Stale G pick z Q j) (hM : A.Miss G z j) : A.Framed G pick j (A.swapped G pick z j) := by
  obtain ⟨hj, s, hs, hm⟩ := hM
  set z' := A.swapped G pick z j with hz'
  have hH : ∀ q, z'.H q = z.H (A.swapPt G pick z j q) := fun _ => rfl
  have hne : ∀ l, A.mu z.ω l ≠ A.star pick z j := fun l e => hS (Or.inr ⟨l, e⟩)
  -- the signer returns the same signature on the fresh digest
  have h1 : A.sigOn G z' j (A.star pick z j) = some s := by
    rw [← hs]
    refine G.sign_congr _ _ fun i => ?_
    show z'.H (A.star pick z j, A.xs G z j i) = z.H (A.mu z.ω j, A.xs G z j i)
    rw [hH, swapPt, if_pos ⟨i, rfl⟩, Equiv.swap_apply_right]
  -- set-up and the other signers see no change
  have h2 : (A.setup z.ω).run z'.H = A.st z :=
    run_eq _ fun q hq => by rw [hH, A.swapPt_setup G pick z hQ hG hS hq]
  have h3 : update (A.sigs G z') j (some s) = A.sigs G z := by
    funext l
    by_cases hl : l = j
    · subst hl; rw [update_self, hs]
    · rw [update_of_ne hl]
      refine G.sign_congr _ _ fun i => ?_
      show z'.H (A.mu z.ω l, _) = z.H (A.mu z.ω l, _)
      rw [hH, swapPt]
      split_ifs
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hl (hI e)) (hne l)]
      · rfl
  -- the party's oracle answers the aggregator as the true one did
  obtain ⟨θ, -, hp, hh⟩ := G.sign_some hs
  have h4 : (A.agg (A.shown (A.st z)) z.r (A.sigs G z)).run
      (update z'.H (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) (G.hash s)) = A.out z (A.sigs G z) := by
    refine run_eq _ fun q hq => ?_
    by_cases e : q = (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s)
    · rw [e, update_self, hh, hp]
    · rw [update_of_ne e, hH, A.swapPt_fix G pick z hQ hs hG hS (by simp [trace, hq]) e]
  -- the verifier skips the one point where it could see a change
  have h5 : (A.ver (A.st z) (A.out z (A.sigs G z))).run z'.H = true := by
    rw [run_eq (H := z.H) _ fun q hq => ?_]
    · exact hA.2
    · rw [hH, A.swapPt_fix G pick z hQ hs hG hS (by simp only [trace, vq, List.mem_append]; exact Or.inr hq)
        (fun e => hm (e ▸ hq))]
  refine ⟨s, h1, fun e => hne j ?_, ?_⟩
  · show A.digest z.ω j (A.msg z.ω j) = A.digest z.ω j (pick z.f)
    rw [show pick z.f = A.msg z.ω j from e]
  · show (fun st σ => (fun a => (A.ver st a).run z'.H = true ∧ j ∈ A.named st a) ((A.agg (A.shown st) z.r σ).run
        (update z'.H (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) (G.hash s))))
      ((A.setup z.ω).run z'.H) (update (A.sigs G z') j (some s))
    rw [h2, h3]
    beta_reduce
    rw [h4]
    exact ⟨h5, hj⟩

variable [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]

/-- The chance that an accepted run skips the point of `j`, outside rare events, is at most that of framing `j`. -/
theorem Pr_miss (T Q QV len : ℕ) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Succeeds G T Q QV len z ∧ Injective (A.mu z.ω) ∧
      (∀ i, ¬ A.Guessed G z Q j i) ∧
      ¬ A.Stale G pick z Q j ∧ A.Miss G z j) ≤ Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Framed G pick j z :=
  Pr_le_of_inj (A.swapped_invol G pick j).injective fun z h =>
    A.framed_of_miss G pick z h.1.2.1 h.1.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
end Scheme
end LowerBounds.Aggregate
