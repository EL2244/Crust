import MoulinUnaided.Proof.Shared.LinkWitDig
import MoulinUnaided.Proof.Whole.Committees.LinesNetBase
import MoulinUnaided.Proof.Whole.Committees.OnePathLow
import MoulinUnaided.Whole.Digest.Seeded
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded.Follow
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on chain_on aim_on deed_on note_on wide widen apart apart_old apart_new)
variable {G : Setup} {It Pad Share Long σ₀ σ₁ Q α α' : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {U : Lines.Reach B σ₁} {Y : Says G It} {nb : ℕ}
  {P : Finset (Party G)}

def up {O : Type} : DigestLayer.Turn G It O → Turn G It O
  | .start j y name => .start j y name | .reply c r ns held => .reply c r ns held | .gate c => .gate c | .net r j x => .net r j x
  | .turn c x => .turn c x | .other y => .other y | .relay r j l g v => .relay r j l g v [] | .early c l g => .early c l g
theorem bare_up {O : Type} (y : DigestLayer.Turn G It O) : (up y).bare = y := by cases y <;> rfl
variable (P) in
def Calm (b : DigestLayer.Book G It) : Prop := ∀ y ∈ b.runs, y.seat ∈ y.task.old ∧ ¬ Reshares y.task ∧ y.task.old ∪ y.task.new ⊆ P
section
variable {C : Codes G It Pad Share Long} {b : DigestLayer.Book G It} {v v' : View G It} {xs : ℕ → List ℕ}
omit [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] in
theorem through_mem {r j y} (h : b.through v r j = some y) : y.2.1 ∈ b.runs ∧ y.2.1.seat = j := by
  obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  have e := (of_sees (Option.filter_eq_some_iff.1 hz).1).1
  have hc := List.find?_some hc
  obtain ⟨-, a, ha, rfl⟩ := of_decide_eq_true hc
  cases e.symm.trans ha
  exact ⟨List.mem_of_getElem? e, rfl⟩
omit [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] in
theorem holds_old {y L} (h : y.2.1.seat ∈ y.2.1.task.old) : holds Y (b, xs) y L = b.holds y L := by
  rw [holds, Book.holds, if_pos h, if_pos h]
theorem aim_up (h : Calm P b) (y) : aim C (on B U) Y (b, xs) v (up y) = b.aim C B v y := by
  rw [← aim_on C U]
  cases y with
  | net r j x =>
    simp only [up, aim, Book.aim]
    rcases e : b.through v r j with _ | y
    · rfl
    · simp only [Option.map_some, holds_old (h _ (through_mem e).1).1]
  | relay r j l g z =>
    simp only [up, aim, Book.aim, ite_self]
  | _ => rfl
theorem note_up (h : Calm P b) (o N y) : ∃ xs', note C (on B U) Y (b, xs) v v' o N (up y) =
    Prod.map id (·, xs') (b.note C B v v' o N y) := by
  rw [← note_on C U]
  cases y with
  | net r j x =>
    refine ⟨xs, congrArg (fun a => Prod.map id (·, xs) (Option.getD a _)) ?_⟩
    rcases o with _ | o
    · rfl
    rcases e : b.through v r j with _ | y
    · rfl
    obtain ⟨h1, h2, -⟩ := h _ (through_mem e).1
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    rcases e' : later y.2.1.task j (v'.items r j).length with _ | m
    · rfl
    have : m ≠ .handed := by
      rintro rfl
      unfold later at e'
      rw [if_neg (not_not.2 ((through_mem e).2 ▸ h1))] at e'
      split at e' <;> try cases e'
      exact h2 (by rw [Reshares, ‹y.2.1.task.kind = _›])
    simp only [Option.map_some, if_neg this, holds_old h1]
  | relay r j l g z =>
    simp only [up, note, Book.note]
    rcases e : b.through v r j with _ | y
    · exact ⟨xs, rfl⟩
    simp only [Option.elim_some]
    split
    · exact ⟨_, by rw [holds_old (h _ (through_mem e).1).1]⟩
    · exact ⟨xs, rfl⟩
  | _ => exact ⟨xs, rfl⟩
theorem aim_task (h : Calm P b) {y a} (e : b.aim C B v y = some a) (hy : ∀ j t name, y = .start j t name → t.old ∪ t.new ⊆ P) :
    a.task.old ∪ a.task.new ⊆ P := by
  have sees {c z} (e : b.sees v c = some z) := (h _ (List.mem_of_getElem? (of_sees e).1)).2.2
  cases y with
  | start j t name => cases e; exact hy j t name rfl
  | reply => obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e; exact sees hz
  | gate =>
    obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact sees (Option.filter_eq_some_iff.1 hz).1
  | net => obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e; exact (h _ (through_mem hz).1).2.2
  | relay => obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e; exact (h _ (through_mem (Option.filter_eq_some_iff.1 hz).1).1).2.2
  | turn =>
    obtain ⟨w, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (h _ (through_mem hz).1).2.2
  | early =>
    obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact sees (Option.filter_eq_some_iff.1 hz).1
  | other => cases e
variable {Z Z' σ σ' : Type} {V : Z → Type} {V' : Z' → Type} {O : (z : Z) → V z} {O' : (z : Z') → V' z}
  {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → σ' → Prog Z' V' (R x × σ')} {L : σ → σ' → Prop}
theorem pass_back {y off r b₁ z z₁} (w : Engine.Witness.Walk.Under O h (ofCoins (DigestLayer.layer C B nb (.pass y off) b)) z (r, b₁) z₁) (c : Calm P b₁) :
    Calm P b := by
  obtain ⟨v, _, -, h2⟩ := under_cbind.1 w
  split at h2
  · obtain ⟨o, _, -, h3⟩ := under_cbind.1 h2
    obtain ⟨v', _, -, h4⟩ := under_cbind.1 h3
    obtain ⟨N, _, -, h5⟩ := under_cbind.1 h4
    exact fun a ha => c a ((Prod.mk.inj (under_cpure.1 h5).1).2 ▸ (noting o N y).le.runs.subset ha)
  · exact (Prod.mk.inj (under_cpure.1 h2).1).2 ▸ c
theorem pass_up (e : ∀ x s s' r s₁, L s s' → Walk O (h x s) (r, s₁) → ∃ s₁', Walk O' (h' x s') (r, s₁') ∧ L s₁ s₁') (c : Calm P b)
    {y off r b₁ z z' z₁} (l : L z z') (w : Engine.Witness.Walk.Under O h (ofCoins (DigestLayer.layer C B nb (.pass y off) b)) z (r, b₁) z₁) :
    ∃ xs' z₁', Engine.Witness.Walk.Under O' h' (ofCoins (layer C (on B U) Y nb (.pass (up y) off) (b, xs))) z' (((r.1.1, r.1.2, xs'), r.2), b₁, xs') z₁' ∧
      L z₁ z₁' := by
  obtain ⟨v, s₁, h1, h2⟩ := under_cbind.1 w
  obtain ⟨s₁', p1, q1⟩ := h1.beside e l
  split at h2
  · rename_i d hd
    obtain ⟨o, s₂, h3, h4⟩ := under_cbind.1 h2
    obtain ⟨v', s₃, h5, h6⟩ := under_cbind.1 h4
    obtain ⟨N, s₄, h7, h8⟩ := under_cbind.1 h6
    obtain ⟨e₁, rfl⟩ := under_cpure.1 h8
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    obtain rfl := Carry.under_unif h7
    obtain ⟨s₂', p2, q2⟩ := h3.beside e q1
    obtain ⟨s₃', p3, q3⟩ := h5.beside e q2
    obtain ⟨xs', hn⟩ := note_up (U := U) (Y := Y) (C := C) (v := v) (v' := v') (xs := xs) c o N y
    refine ⟨xs', s₃', p1.cbind ?_, q3⟩
    simp only [bare_up, deed_on, hd]
    refine p2.cbind (p3.cbind ((Engine.Witness.Walk.Under.unif N).cbind ?_))
    rw [hn]
    exact .pure _
  · rename_i no
    obtain ⟨e₁, rfl⟩ := under_cpure.1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    refine ⟨xs, s₁', p1.cbind ?_, q1⟩
    simp only [bare_up, deed_on]
    exact .pure _
end

end MoulinUnaided.Whole.DigestLayer.Seeded.Follow
