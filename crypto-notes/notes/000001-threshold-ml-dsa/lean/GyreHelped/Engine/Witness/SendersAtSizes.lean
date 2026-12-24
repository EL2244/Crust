import GyreHelped.Engine.Witness.Moves
import GyreHelped.Engine.Witness.Sizes
import GyreHelped.Engine.Proof.Deal.Points
/-! # The senders of a label at the sizes of the cost tables

At the nine sizes of `sizes`, with the first `h` helpers corrupt, each request in the rules has a corrupt sender, and the value that the
adversary names there moves the signer's share (`named_at_sizes`). With any corrupt set and levels in the rules on sizes, two requests
in the rules share at least `2κ - 1` honest senders (`shared_at_sizes`). Each of these hands off a group under one label at most, so
one of two labels on a group lacks the messages of `κ` honest senders or more. The case of `Handoffs.unsent_shows`, one unsent message
at two lanes, does not arise there. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

/-- Another named value at one corrupt sender gives another share, on each table of the oracles. -/
theorem named_moves (hp : p.Ok) (a : Name p) (j : Fin p.N) {b : Fin p.M} (hb : b ∈ a.1.req.senders) (hc : b ∈ p.Ch)
    (named named' : ℕ → Fin p.M → Layer.Share L p.N) (same : ∀ c, c ≠ b → named a.2.1 c = named' a.2.1 c)
    (ne : named a.2.1 b ≠ named' a.2.1 b) (g : (z : Q ⊕ Oracle p L) → Two R Oracle.Reply z) :
    fixed g (shareOf a j named) ≠ fixed g (shareOf a j named') := by
  obtain ⟨⟨h1, h2, h3, hM⟩, -⟩ := hp
  have hκ : p.κ ≤ 1024 := by unfold Geometry.D₀ at h3; omega
  have w : helperWeight a.1.req.senders b (lanePt a.2.2) ≠ 0 := prod_ne_zero_iff.2 fun c hc => mul_ne_zero
    (sub_ne_zero.2 (Deal.helper_ne_lane hM hκ c _).symm)
    (inv_ne_zero (sub_ne_zero.2 fun e => (mem_erase.1 hc).1 (Deal.helper_inj hM e).symm))
  rw [Moves.named_streams, Moves.named_streams]
  intro e
  have e := (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  rw [Deal.handoffHeld, Deal.handoffHeld, ← sum_erase_add _ _ hb, ← sum_erase_add _ _ hb, if_pos hc, if_pos hc,
    sum_congr rfl fun c h => by rw [same c (mem_erase.1 h).1]] at e
  exact ne (by simpa [inv_smul_smul₀ w] using congrArg ((helperWeight a.1.req.senders b (lanePt a.2.2))⁻¹ • ·) (add_left_cancel e))

/-- Two sets of senders share at least `|H'| + |H''| - M - h` honest helpers. -/
theorem shared_ge (hp : p.Ok) (rq rq' : Request p) : #rq.senders + #rq'.senders ≤ p.M + p.h + #((rq.senders ∩ rq'.senders) \ p.Ch) := by
  have a := card_union_add_card_inter rq.senders rq'.senders
  have b : #(rq.senders ∪ rq'.senders) ≤ p.M := (card_le_univ _).trans (by simp)
  have c := le_card_sdiff p.Ch (rq.senders ∩ rq'.senders)
  have d := hp.2.2.2.2.1
  omega

/-- At one lane, or with `M + 1 ≤ 3h + 2κ`, two requests in the rules share at least `2κ - 1` honest senders. -/
theorem lanes_le_shared (hp : p.Ok) (h : p.κ = 1 ∨ p.M + 1 ≤ 3 * p.h + 2 * p.κ) {rq rq' : Request p} (r : rq.Rules) (r' : rq'.Rules) :
    2 * p.κ ≤ #((rq.senders ∩ rq'.senders) \ p.Ch) + 1 := by
  have a := shared_ge hp rq rq'
  have b := (hp.2.2.2.2.2.2.1 _ r.2.2.2.1).1
  have b' := (hp.2.2.2.2.2.2.1 _ r'.2.2.2.1).1
  have k := hp.1.1
  obtain ⟨-, -, -, -, c, d⟩ := r
  obtain ⟨-, -, -, -, c', d'⟩ := r'
  unfold Geometry.D₀ at c c'
  omega

/-- The setup at an entry of `sizes`. -/
abbrev sizedAt (x : ℕ × ℕ × ℕ × ℕ × ℕ × Bool) : Setup := sized x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

theorem counts_at_sizes : ∀ x ∈ sizes, 1 ≤ x.2.2.2.2.1 ∧ x.1 ≤ x.2.1 ∧ 2 * x.2.2.2.1 + 2 * x.2.2.2.2.1 ≤ x.2.2.1 + 1 ∧
    x.2.2.2.1 < x.2.2.1 ∧ x.2.2.1 + 1 < 3 * x.2.2.2.1 + 2 * x.2.2.2.2.1 := by decide
theorem ok_at_sizes (x) (hx : x ∈ sizes) : (sizedAt x).Ok := (signs_at_sizes x hx).1

/-- **At each of these sizes**, with the first `h` helpers corrupt, some request meets the rules, each one that does has an honest and a
corrupt sender, and another named value at a corrupt sender gives another share on each table of the oracles. -/
theorem named_at_sizes : ∀ x ∈ sizes, (∃ rq : Request (sizedAt x), rq.Rules) ∧ ∀ a : Name (sizedAt x), a.1.req.Rules →
    (∃ b ∈ a.1.req.senders, b ∉ (sizedAt x).Ch) ∧ (∃ b ∈ a.1.req.senders, b ∈ (sizedAt x).Ch) ∧
    ∀ b ∈ a.1.req.senders, b ∈ (sizedAt x).Ch → ∀ j (named named' : ℕ → Fin _ → Layer.Share L _),
      (∀ c, c ≠ b → named a.2.1 c = named' a.2.1 c) → named a.2.1 b ≠ named' a.2.1 b → ∀ g,
        fixed g (shareOf (Q := Empty) (R := fun _ => Unit) a j named) ≠ fixed g (shareOf a j named') := by
  intro x hx
  have ok := ok_at_sizes x hx
  have n := counts_at_sizes x hx
  have ch : #(sizedAt x).Ch = x.2.2.2.1 := (signs_at_sizes x hx).2.1
  refine ⟨?_, fun a r => ⟨?_, ?_, fun b hb hc j named named' same ne g => named_moves ok a j hb hc named named' same ne g⟩⟩
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin x.2.1))) (n := x.1) (by simpa using n.2.1)
    refine ⟨⟨[0], S, fun _ => ⟨0, by dsimp only; omega⟩, x.2.2.2.2.1, univ⟩, by simp, by simp, hS, by simp, ?_, ?_⟩
    · simp only [card_univ, Fintype.card_fin, Geometry.D₀]; omega
    · simp only [card_univ, Fintype.card_fin]; omega
  · obtain ⟨b, hb⟩ := card_pos.1 (show 0 < #((a.1.req.senders ∩ a.1.req.senders) \ (sizedAt x).Ch) by
      have := lanes_le_shared ok (.inr n.2.2.2.2.le) r r
      have := ok.1.1
      omega)
    exact ⟨b, (mem_inter.1 (mem_sdiff.1 hb).1).1, (mem_sdiff.1 hb).2⟩
  · by_contra no
    have sub : a.1.req.senders ⊆ univ \ (sizedAt x).Ch := fun b hb => mem_sdiff.2 ⟨mem_univ _, fun hc => no ⟨b, hb, hc⟩⟩
    have c := card_le_card sub
    rw [card_univ_diff, ch, Fintype.card_fin] at c
    have l := List.mem_singleton.1 r.2.2.2.1
    have d := r.2.2.2.2.1
    simp only [Geometry.D₀, l] at d c
    omega

/-- **At each of these sizes**, with any corrupt set and levels in the rules on sizes, two requests in the rules share at least `2κ - 1`
honest senders. -/
theorem shared_at_sizes : ∀ x ∈ sizes, ∀ p : Setup, p.Ok → (p.M, p.h, p.κ) = (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1) →
    ∀ rq rq' : Request p, rq.Rules → rq'.Rules → 2 * p.κ ≤ #((rq.senders ∩ rq'.senders) \ p.Ch) + 1 := fun x hx p hp e _ _ =>
  lanes_le_shared hp <| .inr <| by
    have := (counts_at_sizes x hx).2.2.2.2
    simp only [Prod.mk.injEq] at e
    omega
end GyreHelped.Engine.Witness
