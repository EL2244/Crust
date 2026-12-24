import MoulinHelped.Proof.Packed.BoundWiden
import MoulinHelped.Witness.Controls.JudgeRost
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset

variable {G : Setup}

theorem most_vals : Most := by refine ⟨?_, ?_, ?_⟩ <;> decide

theorem fair_misfit {ρ : ℕ} {L K : Finset (Party G)} {S : List (Party G)} {x : Party G → MoulinMajority.Vals} (h : FairFit G ρ L S x) :
    (misfitOnly x).Fair ρ L K S := by
  refine ⟨⟨by simp [misfitOnly], by simp [misfitOnly], by simp [misfitOnly], fun x' hx' => ?_⟩, by simp [Finding.Nonempty, misfitOnly]⟩
  rw [misfitOnly, Option.mem_def, Option.some.injEq] at hx'; subst hx'; exact h

def merge (P l : List (Finset (Party G))) : List (Finset (Party G)) := P.foldl (fun l e => if e ∈ l then l else l ++ [e]) l
theorem note_plain (ρ : ℕ) (q : Selector G) (S : List (Party G)) (y : Finding G) (h : y.misfit = none) :
    Selector.note ρ q S y =
      { q with
        failed := true
        disputes := merge y.disputes q.disputes
        blamed := q.blamed ++ ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (merge y.disputes q.disputes).countP
          (i ∈ ·)).toFinset \ q.blamed.toFinset).sort (· ≤ ·)
        queue := q.queue.filter (· ∉ y.silent) ++ y.silent } := by
  unfold Selector.note; rw [h]; rfl
theorem noteC_plain (keep test above : Bool) (ρ : ℕ) (q : Selector G) (S : List (Party G)) (y : Finding G) (h : y.misfit = none) :
    noteC keep test above ρ q S y =
      { q with
        failed := true
        disputes := merge y.disputes q.disputes
        blamed := q.blamed ++ ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => if above then
          G.f ρ < (merge y.disputes q.disputes).countP (i ∈ ·)
          else G.f ρ ≤ (merge y.disputes q.disputes).countP (i ∈ ·)).toFinset \ q.blamed.toFinset).sort (· ≤ ·)
        queue := q.queue.filter (· ∉ y.silent) ++ y.silent } := by
  unfold noteC; rw [h]; rfl

theorem pick_start (hP : PickPlain) (z : Search G) (ρ : ℕ) (ht : G.minBatch ρ ≤ #(G.members ρ)) :
    ({} : Selector G).pick ρ z = ({ allowed := (G.members ρ).sort (· ≤ ·) }, some (((G.members ρ).sort (· ≤ ·)).take (G.minBatch ρ))) := by
  rw [hP G ρ {} z rfl rfl rfl rfl (by simp; omega)]; simp

theorem bare_allowed (l : List (Party G)) : Bare ({ allowed := l } : Selector G) := by simp [Bare]
theorem own_prefix {ρ : ℕ} {p : Selector G} {z : Search G} {W : List (Party G)} (h : (p.pick ρ z).2 = some W) :
    W <+: (p.pick ρ z).1.allowed := (Packed.Bound.pick_prefix h).1
theorem bare_failed {q : Selector G} (h : Bare q) (b : Bool) : Bare { q with failed := b } := h

theorem first_seats (n t : ℕ) : (((rost n t).members 0).sort (· ≤ ·)).take t = (List.finRange n).take t := by
  rw [rost_on, if_pos rfl]; exact congrArg (List.take t) (Fin.sort_univ n)
end MoulinHelped.Ablation.Judge
