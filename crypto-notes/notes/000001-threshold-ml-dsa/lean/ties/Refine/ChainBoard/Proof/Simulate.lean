import Refine.ChainBoard.Proof.SimAdvance
import Refine.ChainBoard.Proof.SimFill

/-! # The boards of a run show those of the model -/

namespace Refine.ChainBoard.Proof
open Spec Finset Classical
open Consensus.Receipts (Stage Kind faults quorum Round)

variable {R : Rules} {name : Post → ℕ} {label : ℕ × Dig → ℕ} {h₀ k w E : ℕ}

section
variable {N q : ℕ} (b : Consensus.Receipts.Board N)

theorem fold_keeps (l : List (Consensus.Receipts.Entry N)) :
    (l.foldl (Consensus.Receipts.Board.apply q) b).round = b.round ∧
    (l.foldl (Consensus.Receipts.Board.apply q) b).now.participants = b.now.participants ∧
    (l.foldl (Consensus.Receipts.Board.apply q) b).closed = b.closed := by
  induction l generalizing b with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e l ih =>
    have : (b.apply q e).round = b.round ∧ (b.apply q e).now.participants = b.now.participants ∧
        (b.apply q e).closed = b.closed := by
      unfold Consensus.Receipts.Board.apply
      split
      · cases e <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    obtain ⟨x, y, z⟩ := ih (b.apply q e)
    exact ⟨x.trans this.1, y.trans this.2.1, z.trans this.2.2⟩

theorem overtake_closed (n k : ℕ) : (b.overtake n k).closed = b.closed := by
  unfold Consensus.Receipts.Board.overtake
  split <;> rfl

/-- One more root drops the entries since the last one. -/
theorem overtake_fold (n k : ℕ) (l : List (Consensus.Receipts.Entry N)) :
    (l.foldl (Consensus.Receipts.Board.apply q) (b.overtake n k)).overtake 1 k = b.overtake (n + 1) k := by
  obtain ⟨x, y, z⟩ := fold_keeps (q := q) (b.overtake n k) l
  rw [Consensus.Receipts.Board.overtake, if_neg one_ne_zero, x, y, z]
  unfold Consensus.Receipts.Board.overtake
  rw [if_neg (Nat.succ_ne_zero n)]
  split
  · subst n; rfl
  · rfl
end

variable (R name label) in
/-- The model's board after the entries l of the block of height k. -/
noncomputable def after (k : ℕ) (b : Consensus.Receipts.Board R.n) (l : List Entry) : Consensus.Receipts.Board R.n :=
  ((l.rtakeWhile (·.place.isSome)).filterMap (modelEntry R name label)).foldl (Consensus.Receipts.Board.apply R.t)
    (b.overtake (l.countP (·.place.isNone)) k)

theorem applyAll_rel (hf : R.Fits) {s s' : Session} {b : Consensus.Receipts.Board R.n} (hr : Rel R name label h₀ s b)
    {l : List Entry} (ha : applyAll (h₀ + k) s l = some s') (hl : s'.round < 65535) :
    Rel R name label h₀ s' (after R name label k b l) := by
  induction l using List.reverseRecOn generalizing s' with
  | nil => cases ha; exact hr
  | append_singleton l e ih =>
    obtain ⟨u, hu, he⟩ := applyAll_snoc.1 ha
    have ih := ih hu (lt_of_le_of_lt ((apply_keeps he).2.2.2.2 hl) hl)
    cases hp : e.place with
    | none =>
      have := apply_overtakes ih he hp hl
      rw [after, overtake_fold] at this
      simpa [after, List.rtakeWhile_concat, List.countP_append, hp] using this
    | some x =>
      obtain ⟨m, h1, -, h3⟩ := apply_admitted hf ih he (by simp [hp])
      simpa [after, List.rtakeWhile_concat, List.countP_append, hp, List.filterMap_append, h1] using h3

theorem Rel.unclosed {s : Session} {b : Consensus.Receipts.Board R.n} (hr : Rel R name label h₀ s b) :
    Rel R name label h₀ { s with closed := none } b :=
  ⟨hr.1, hr.2, hr.3, hr.4, hr.5, hr.6, hr.7, hr.8, hr.9, hr.10, hr.11, hr.12, hr.13, hr.14, hr.15⟩

variable {es : ℕ → List Entry} {s : ℕ → Session}

theorem run_succ (hf : R.Fits) (k : ℕ) : Consensus.Receipts.run (quorum R.n) w (blocks R name label es) (k + 1) =
    (after R name label (k + 1) (Consensus.Receipts.run (quorum R.n) w (blocks R name label es) k)
      (es (k + 1))).advance R.t w (k + 1) := by
  rw [after, hf.2.2.1]
  rfl

theorem after_closed (b : Consensus.Receipts.Board R.n) (l : List Entry) : (after R name label k b l).closed = b.closed :=
  (fold_keeps _ _).2.2.trans (overtake_closed ..)

/-- The invariant along a run, with what each block leaves in closed. -/
theorem run_rel (hr : Run R w h₀ E es s) (name : Post → ℕ) (label : ℕ × Dig → ℕ) {k : ℕ} (hk : k ≤ E) :
    let b := Consensus.Receipts.run (quorum R.n) w (blocks R name label es)
    Rel R name label h₀ (s k) (b k) ∧ (∀ d ∈ (b k).closed, d.height ≤ k) ∧
      ((s k).closed.isSome ↔ ∃ d ∈ (b k).closed, d.height = k) ∧
      ∀ c ∈ (s k).closed, ∃ d ∈ (b k).closed.head?, d.height = k ∧ d.round + 1 = (s k).round ∧
        Lists R name label d.data (d.data.counted R.t) c := by
  intro b
  induction k with
  | zero =>
    rw [hr.opens]
    refine ⟨rel_fresh rfl rfl rfl rfl rfl Subset.rfl rfl rfl ?_, nofun, by simp [b, Session.start, Consensus.Receipts.run],
      nofun⟩
    exact congrArg (fun p => ({ participants := p } : Round R.n)) members_all.symm
  | succ k ih =>
    obtain ⟨h1, h2, -, -⟩ := ih (by omega)
    obtain ⟨u, hu, he⟩ := block_some.1 (hr.passes k (by omega))
    have hl := (run_mono hr le_rfl hk).2
    rw [Nat.add_assoc] at hu he
    rw [← he] at hl
    have h3 := applyAll_rel hr.fits h1.unclosed hu (lt_of_le_of_lt (advance_mono hl) hl)
    obtain ⟨h4, h5⟩ := advance_rel hr.fits h3 (applyAll_keeps hu).2.1 hl
    rw [← run_succ hr.fits, he] at h4 h5
    refine ⟨h4, ?_⟩
    rcases h5 with ⟨x, y⟩ | ⟨c, x, y, z, v⟩
    · rw [after_closed] at y
      simp only [b, x, y]
      refine ⟨fun d hd => (h2 d hd).trans (by omega), ⟨nofun, ?_⟩, nofun⟩
      rintro ⟨d, hd, e⟩
      have := h2 d hd
      omega
    · rw [after_closed] at y
      simp only [b, x, y]
      refine ⟨fun d hd => ?_, ⟨fun _ => ⟨_, List.mem_cons_self, rfl⟩, fun _ => rfl⟩, ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact le_rfl
        · exact (h2 d hd).trans (by omega)
      · rintro c' ⟨⟩
        exact ⟨_, rfl, rfl, z, v⟩

theorem simulates : Simulates := by
  intro R w h₀ E es s name label hr k hk
  obtain ⟨h, -, x, y⟩ := run_rel hr name label hk
  exact ⟨h.round, h.stage, h.since, h.parts, h.lists, h.readers, x, y⟩

end Refine.ChainBoard.Proof
