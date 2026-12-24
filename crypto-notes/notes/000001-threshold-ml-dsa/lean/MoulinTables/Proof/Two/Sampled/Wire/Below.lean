import MoulinTables.Proof.Two.Sampled.Wire.Steps

/-! # The sampler on messages in two rounds lies under drawn moves and exact noise -/
noncomputable section
namespace MoulinTables.Two.Wire.Chained
open Common Common.KeyOnly Function Classical
open MoulinCores.Joined (Below)
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key)

structure Tidy (W : Desk R) : Prop where
  named : ∀ l a, W.book.mark l (.attempt a) ≠ none → W.named (some (.attempt a)) ≠ none
  few : W.book.committed.Finite ∧ W.book.committed.ncard ≤ W.book.tries ∧ W.book.tries ≤ Q
  sent : ∀ z ∈ W.committed, z.2 ∈ W.book.committed
def left (W : Desk R) : ℕ := Q * p.N - W.committed.ncard
/-- One cell with another move. -/
def turn (u : Cells p) (a : Name) (j : p.Party) (δ : Shift) : Cells p := update u (some (.attempt a)) (update (u (some (.attempt a))) j δ)
/-- The moves of named attempts that are still to be read have the distribution `μ`, apart from all else. -/
def Steady (μ : PMF Shift) (W : Desk R) (M : PMF (Cells p)) : Prop := ∀ a j, W.named (some (.attempt a)) ≠ none → (j, a) ∉ W.committed →
  ∀ ψ : Cells p → ℝ≥0∞, mean M ψ = mean M fun u => mean μ fun δ => ψ (turn u a j δ)
variable {C C' Q}
theorem Tidy.still {W W' : Desk R} (t : Tidy Q W) (s : Still W W') : Tidy Q W' :=
  ⟨fun l a e => s.2.1 ▸ t.named l a (s.1.2.2 l a e), s.1.1 ▸ s.1.2.1 ▸ t.few, s.1.1 ▸ s.2.2 ▸ t.sent⟩
theorem Tidy.passed {W : Desk R} (t : Tidy Q W) (named j y) : Tidy Q (passed C W named j y) := by
  obtain ⟨a, b, c⟩ := held_marks (C := C) W.book j y
  refine ⟨fun l x e => ?_, (show (held C W.book j y).committed.Finite ∧ (held C W.book j y).committed.ncard ≤ (held C W.book j y).tries ∧
    (held C W.book j y).tries ≤ Q from a ▸ b ▸ t.few), fun z hz => show z.2 ∈ (held C W.book j y).committed from a ▸ t.sent z hz⟩
  show (if _ then _ else _) ≠ none
  by_cases g : (held C W.book j y).mark j y ≠ none ∧ ((some (.attempt x) : Option Item) = none ∨ some (Item.attempt x) = some y)
  · rw [if_pos g]; simp
  · rw [if_neg g]
    rcases c l _ e with h | ⟨rfl, h⟩
    · exact t.named l x h
    · exact (g ⟨h, .inr rfl⟩).elim
theorem Steady.passed {μ} {W : Desk R} {M} (s : Steady μ W M) (named j y) :
    Steady μ (passed C W named j y) (M.bind fun u => (fresh μ named y).map (merge W u)) := by
  intro a l hn hc ψ
  simp only [mean_bind, mean_map]
  by_cases old : W.named (some (.attempt a)) = none
  · have : y = .attempt a := by
      by_contra ne
      refine hn ?_
      show (if _ then _ else _) = none
      rw [if_neg, old]
      rintro ⟨-, h | h⟩
      · cases h
      · exact ne (Option.some.inj h).symm
    subst this
    refine mean_congr _ fun u _ => ?_
    simp only [fresh, mean_map]
    rw [mean_comm, mean_each_update _ l]
    refine mean_congr _ fun δ _ => mean_congr _ fun v _ => congrArg ψ (funext fun k => ?_)
    by_cases e : k = some (.attempt a)
    · subst e; simp [turn, merge, old]
    · simp [turn, merge, e]
  · rw [s a l old hc]
    refine mean_congr _ fun u _ => ?_
    rw [mean_comm]
    refine mean_congr _ fun n _ => mean_congr _ fun δ _ => congrArg ψ (funext fun k => ?_)
    by_cases e : k = some (.attempt a)
    · subst e; simp [turn, merge, old]
    · simp [turn, merge, e]
theorem Steady.turned {μ} {W W' : Desk R} {M} (s : Steady μ W M) {j a} (e₁ : W'.named = W.named) (e₂ : W'.committed = insert (j, a) W.committed) (δ) :
    Steady μ W' (M.map (turn · a j δ)) := by
  intro b l hn hc ψ
  rw [e₂, Set.mem_insert_iff, not_or] at hc
  simp only [mean_map]
  rw [s b l (e₁ ▸ hn) hc.2]
  refine mean_congr _ fun u _ => mean_congr _ fun δ' _ => congrArg ψ ?_
  by_cases e : b = a
  · subst e
    have : l ≠ j := fun e => hc.1 (by rw [e])
    simp only [turn, update_self, update_idem, update_comm this]
  · have : (some (Item.attempt b) : Option Item) ≠ some (.attempt a) := fun h => e (Item.attempt.inj (Option.some.inj h))
    simp only [turn, update_of_ne this, update_of_ne this.symm, update_comm this]
theorem Tidy.after {W : Desk R} (t : Tidy Q W) {j a} (g : Sends C C' Q W j a) :
    let W' : Desk R := { W with book := counted C C' Q W a, committed := insert (j, a) W.committed }
    Tidy Q W' ∧ left Q W' < left Q W := by
  intro W'
  have sub : W.book.committed ⊆ (counted C C' Q W a).committed ∧ (counted C C' Q W a).mark = W.book.mark ∧ (counted C C' Q W a).committed.Finite ∧
      (counted C C' Q W a).committed.ncard ≤ (counted C C' Q W a).tries ∧ (counted C C' Q W a).tries ≤ Q := by
    unfold counted
    split_ifs with c
    · exact ⟨Set.subset_insert _ _, rfl, t.few.1.insert a, (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ t.few.2.1), c.2.2.2.1⟩
    · exact ⟨le_rfl, rfl, t.few⟩
  have t' : Tidy Q W' := ⟨fun l b e => t.named l b (sub.2.1 ▸ e), sub.2.2, fun z hz => hz.elim (fun e => e ▸ g.2) fun e => sub.1 (t.sent z e)⟩
  refine ⟨t', ?_⟩
  have fin : ((Set.univ : Set p.Party) ×ˢ (counted C C' Q W a).committed).Finite := Set.finite_univ.prod sub.2.2.1
  have s : W'.committed ⊆ Set.univ ×ˢ (counted C C' Q W a).committed := fun z hz => ⟨trivial, t'.sent z hz⟩
  have le := Set.ncard_le_ncard s fin
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at le
  have le' : p.N * (counted C C' Q W a).committed.ncard ≤ Q * p.N := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (sub.2.2.2.1.trans sub.2.2.2.2)
  have e : W'.committed.ncard = W.committed.ncard + 1 := Set.ncard_insert_of_notMem g.1.2 ((fin.subset s).subset (Set.subset_insert _ _))
  simp only [left]
  omega

variable (C C' Q) {ν : Shares → PMF Pair} {μ : PMF Shift} {F : ℝ}
theorem run_le (under : Under p.row.n p.dev ν μ F) {τ : Type} (h : (x : Bytes ⊕ Table R) → τ → PMF (Two (fun _ => Out) Table.Val x × τ))
    (φ : (α × Book p) × τ → ℝ≥0∞) (A : Player R α) : ∀ (W : Desk R) (V : Vault p) (t : τ) (M : PMF (Cells p)), Tidy Q W → Steady μ W M →
    mean (lawWith h (A.serve (hostOf (moveWith ν C C' Q key)) (W, V)) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) ≤
      .ofReal F ^ left Q W * mean M fun u => mean (lawWith h (A.serve (fun x s => (relay μ x).serve (hostOf (Wire.move C C' Q key)) s) (place u W, V)) t)
        fun r => φ ((r.1.1, r.1.2.1.book), r.2) := by
  have one : 1 ≤ ENNReal.ofReal F := (under default).one_le
  induction A with
  | ret a =>
    intro W V t M _ _
    have e (s : Both R) (g) : mean (lawWith h ((Prog.ret a : Player R α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) = φ ((a, s.1.book), t) :=
      mean_pure _ _
    simp only [e]
    exact le_trans (mean_const M _).ge (le_mul_of_one_le_left' (one_le_pow₀ one))
  | draw d k ih =>
    intro W V t M tw sw
    have e (s : Both R) (g) : mean (lawWith h ((Prog.draw d k : Player R α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) =
        mean d fun b => mean (lawWith h ((k b).serve g s) t) fun r => φ ((r.1.1, r.1.2.1.book), r.2) := mean_bind _ _ _
    simp only [e]
    rw [mean_comm, ← mean_mul]
    exact mean_mono _ fun b _ => ih b W V t M tw sw
  | ask x k ih =>
    intro W V t M tw sw
    have e (s : Both R) (g) : mean (lawWith h ((Prog.ask x k : Player R α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) =
        mean (lawWith h (g x s) t) fun o => mean (lawWith h ((k o.1.1).serve g o.1.2) o.2) fun r => φ ((r.1.1, r.1.2.1.book), r.2) :=
      mean_lawWith_seq _ _ (g x s) (fun o => (k o.1).serve g o.2) t
    simp only [e]
    by_cases px : Plain x
    · obtain ⟨a, b⟩ := plain C C' Q key ν μ px W V
      simp only [a, mean_lawWith_map]
      rw [mean_comm, ← mean_mul]
      refine mean_mono _ fun o ho => ?_
      have s := b.mem h t o ho
      have := ih o.1.1 o.1.2.1 o.1.2.2 o.2 M (tw.still s) fun a j x y => sw a j (s.2.1 ▸ x) (s.2.2 ▸ y)
      rwa [show left Q o.1.2.1 = left Q W by simp only [left, s.2.2]] at this
    rcases x with z | z | ⟨j, a⟩ | _ | ⟨x, named⟩ <;> try exact (px trivial).elim
    · simp only [relay, serve_call, hostOf, with_commit, move_commit C C' Q key _ W V j a fun g => tw.named j a (by simp [g.1])]
      by_cases g : Sends C C' Q W j a
      · simp only [if_pos g, lawWith_sample_seq, mean_bind, mean_lawWith_map]
        obtain ⟨t', lt⟩ := tw.after g
        obtain ⟨n, hn⟩ : ∃ n, left Q W = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [sw a j (tw.named j a (by simp [g.1.1])) g.1.2, mean_comm, hn, pow_succ', mul_assoc]
        refine ((under _).mean_le _).trans (mul_le_mul_right ?_ _)
        rw [mean_bind, ← mean_mul]
        refine mean_mono _ fun δ _ => ?_
        simp only [turn, update_self]
        rw [mean_comm, ← mean_mul]
        refine mean_mono _ fun y _ => ?_
        rw [mean_comm, ← mean_mul]
        refine mean_mono _ fun o ho => ?_
        have l : Ends (fun r : Option (Message R) × Both R => r.2.1 = { W with book := counted C C' Q W a, committed := insert (j, a) W.committed })
            (after C C' Q key W V j a y) := .after _ fun _ => rfl
        have s := l.mem h t o ho
        have := ih o.1.1 o.1.2.1 o.1.2.2 o.2 _ (s ▸ t') (sw.turned (j := j) (a := a) (by rw [s]) (by rw [s]) δ)
        rw [mean_map] at this
        exact this.trans (mul_le_mul_left (pow_le_pow_right₀ one (by rw [s]; omega)) _)
      · simp only [if_neg g, lawWith_pure, mean_pure]
        exact ih none W V t M tw sw
    · cases x with
      | hold j y =>
        refine le_trans ?_ (mul_le_mul_right (le_of_eq (mean_congr _ fun u _ => (relay_hold C C' Q key μ u W V j y named h t _).symm)) _)
        have := ih ((), none) (passed C W named j y) V t _ (tw.passed named j y) (sw.passed named j y)
        simp only [mean_bind, mean_map] at this
        exact le_trans (le_of_eq (by simp only [hostOf, moveWith, move_hold, lawWith_pure, mean_pure])) this
      | _ => exact (px trivial).elim
theorem below (under : Under p.row.n p.dev ν μ F) (A : Player R α) : Below (.ofReal F ^ (Q * p.N))
    ((fun r => (r.1, r.2.1.book)) <$> A.serve (hostOf (moveWith ν C C' Q key)) ({}, {}))
    ((fun r => (r.1, r.2.1.book)) <$> (Wire.moving μ A).serve (hostOf (Wire.move C C' Q key)) ({}, {})) := fun τ h t φ => by
  have := run_le C C' Q key under h φ A {} {} t (.pure 0) ⟨fun _ _ e => absurd rfl e, ⟨Set.finite_empty, by simp, Nat.zero_le _⟩, nofun⟩
    fun _ _ e => absurd rfl e
  rw [mean_pure, show left Q ({} : Desk R) = Q * p.N by simp [left]] at this
  rw [moving_eq, serve_via, mean_lawWith_map, mean_lawWith_map]
  exact this

end MoulinTables.Two.Wire.Chained
