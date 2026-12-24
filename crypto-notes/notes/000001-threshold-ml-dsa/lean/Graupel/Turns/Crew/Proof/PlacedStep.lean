import Graupel.Turns.Crew.Proof.PlacedMatch
/-! # Graupel by turns: one of Graupel's steps, on cells by name -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Hop Paths
open Graupel.Proof.Text (leaves_then serve_kept serve_map map_twice)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {C : Finset Party} {α β : Type}

abbrev Noted := Prog Wide Wide.Ans
abbrev naming := noting (T := PrfCall) (L := Digest) (X := Place) (Y := PrfCall.Ans) Cells.Ans true
variable (F C) (q : Secrets) (v : Digest) (x : Graupel.Input)
/-- The answers in a step, with the list of hashed inputs and the log of the box. -/
def logging : (c : Call E) → List (HashInput E) × List Entry → Noted (c.Ans × List (HashInput E) × List Entry) :=
  Law.nest (placing F C aside' readAt q v x) naming
/-- The entry that a call of the PRF adds. -/
def Adds (e : Read E) (n : Entry) : Prop :=
  Apart F.toPrimitives e.2.2 ∧ n = entry ((min q.id e.1, max q.id e.1), e.2.1) (lowView F v x (viewIn e.2.1))
variable {F C q v x}
theorem logging_prf (j y l log) : Leaves (fun r => r.2.1 = l ∧ (r.2.2 = log ∨ ∃ n, Adds F q v x (j, y, l) n ∧ r.2.2 = n :: log))
    (logging F C q v x (.prf j y) (l, log)) := by
  unfold logging Law.nest placing
  dsimp only
  split_ifs with _ ap
  · exact ⟨rfl, .inl rfl⟩
  · rcases y with _ | _ | _
    exacts [fun _ => ⟨rfl, .inr ⟨_, ⟨ap, rfl⟩, rfl⟩⟩, fun _ => ⟨rfl, .inl rfl⟩, fun _ => ⟨rfl, .inr ⟨_, ⟨ap, rfl⟩, rfl⟩⟩]
  · exact ⟨rfl, .inl rfl⟩
theorem Paths.Walk.logged {p : Graupel.Code E α} {l ρ P} {log log₀ : List Entry} (h : Walk F v p l ρ P)
    (old : ∀ n ∈ log, n ∈ log₀ ∨ ∃ e ∈ ρ, Adds F q v x e n) : Leaves (fun y => ∃ ρ', P y.1 y.2.1 ρ' ∧
      ∀ n ∈ y.2.2, n ∈ log₀ ∨ ∃ e ∈ ρ', Adds F q v x e n) (p.serve (logging F C q v x) (l, log)) := by
  induction p generalizing l ρ log with
  | ret a => exact ⟨ρ, h, old⟩
  | draw d k ih => exact fun b => ih b (h b) old
  | ask c k ih =>
    rcases c with z | y | ⟨j, y⟩
    · exact fun r => ih r (h r) old
    · exact ih _ h old
    · refine leaves_bind (logging_prf j y l log) ?_
      have before (n) (m : n ∈ log) : n ∈ log₀ ∨ ∃ e ∈ (j, y, l) :: ρ, Adds F q v x e n :=
        (old n m).imp_right fun ⟨e, a, b⟩ => ⟨e, .tail _ a, b⟩
      rintro ⟨r, _, log'⟩ ⟨rfl, e⟩
      refine ih r (h r) fun n m => ?_
      rcases e with rfl | ⟨n', add, rfl⟩
      · exact before n m
      · rcases List.mem_cons.1 m with rfl | m
        exacts [.inr ⟨_, .head _, add⟩, before n m]
/-- Once two listed inputs collide, the log stays as it is. -/
theorem logging_stays (p : Graupel.Code E α) {l log} (no : ¬ Apart F.toPrimitives l) :
    Leaves (fun y => ¬ Apart F.toPrimitives y.2.1 ∧ y.2.2 = log) (p.serve (logging F C q v x) (l, log)) := by
  induction p generalizing l with
  | ret a => exact ⟨no, rfl⟩
  | draw d k ih => exact fun b => ih b no
  | ask c k ih =>
    rcases c with z | y | ⟨j, y⟩
    · exact fun r => ih r no
    · exact ih _ fun ap => no fun a m b m' => ap a (List.mem_append_right _ m) b (List.mem_append_right _ m')
    · refine leaves_bind (logging_prf j y l log) ?_
      rintro ⟨r, _, log'⟩ ⟨rfl, rfl | ⟨_, add, -⟩⟩
      exacts [ih r no, (no add.1).elim]
theorem Paths.Walk.some {p : Graupel.Code E α} {l ρ P} (h : Walk F v p l ρ P) : ∃ a l' ρ', P a l' ρ' ∧ ρ ⊆ ρ' := by
  induction p generalizing l ρ with
  | ret a => exact ⟨a, l, ρ, h, List.Subset.refl _⟩
  | draw d k ih => exact ih _ (h d.support_nonempty.some)
  | ask c k ih =>
    rcases c with z | y | ⟨j, y⟩
    · exact ih _ (h z.dist.support_nonempty.some)
    · exact ih _ h
    · obtain ⟨a, l', ρ', u, w⟩ := ih _ (h (zero y))
      exact ⟨a, l', ρ', u, List.Subset.trans (List.subset_cons_self ..) w⟩
variable (g : (z : Wide) → z.Ans)
/-- The table of the game with cells by name. -/
def high (c : Cells) : c.Ans := seated true c (g (seat true c))
theorem le_of_one {p : PMF α} {p' : PMF β} {φ φ'} (one : ∀ a, φ a ≤ 1) (h : ∀ b ∈ p'.support, 1 ≤ φ' b) : avg p φ ≤ avg p' φ' :=
  ((avg_le_avg fun a _ => one a).trans (avg_const ..).le).trans ((avg_const ..).ge.trans (avg_le_avg h))
theorem Leaves.both {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw d k ih => exact fun b => ih b (h b) (h' b)
  | ask c k ih => exact fun b => ih b (h b) (h' b)
theorem read_named (j : Party) (hj : j ∉ C) {y l log} (ap : Apart F.toPrimitives l) (fine : Plainly (F := F) v x y) :
    ∃ (z : Wide) (m : z.Ans → y.Ans) (log' : List Entry), logging F C q v x (.prf j y) (l, log) = .ask z (fun a => .ret (m a, l, log')) ∧
      fixed (high g) (answers F C true q (.inl (.prf j y))) = .pure (m (g z)) := by
  unfold logging Law.nest placing answers routed keyed
  simp only [if_neg hj, if_pos ap]
  rcases y with ⟨lo, hi, m, y⟩ | _ | ⟨i, s, k, y⟩
  · exact ⟨seat true (.inl (.inr ((min q.id j, max q.id j), .pad lo hi m y))), id, _, rfl, rfl⟩
  · exact fine.elim
  · have : isOpener k → lowView F v x (viewIn (.coins i s k y)) = y.view := fine
    generalize lowView F v x (viewIn (.coins i s k y)) = w at this
    by_cases o : k = .wOpener
    · subst o; rw [this rfl]; exact ⟨seat true (.inr (.inr (i, y.view, y.attempt))), id, _, rfl, rfl⟩
    · refine ⟨seat true (.inl (.inr ((min q.id j, max q.id j), .coins i s k y))), id, entry ((min q.id j, max q.id j), .coins i s k y) w :: log, ?_⟩
      cases k <;> first | exact ⟨rfl, rfl⟩ | exact (o rfl).elim
/-- Until two listed inputs collide, the step reads the same values. -/
theorem Paths.Walk.le {p : Graupel.Code E α} {l ρ P log} (h : Walk F v p l ρ P)
    (fine : ∀ a l' ρ', P a l' ρ' → ∀ e ∈ ρ', Plainly (F := F) v x e.2.1) {L} (leaves : Leaves L (p.serve (logging F C q v x) (l, log)))
    {φ φ'} (one : ∀ a, φ a ≤ 1) (le : ∀ y, L y → Apart F.toPrimitives y.2.1 → φ y.1 ≤ φ' y)
    (out : ∀ y, L y → ¬ Apart F.toPrimitives y.2.1 → 1 ≤ φ' y) :
    avg (fixed (high g) (p.via fun c => answers F C true q (.inl c))) φ ≤ avg (fixed g (p.serve (logging F C q v x) (l, log))) φ' := by
  by_cases ap : Apart F.toPrimitives l
  swap
  · exact le_of_one one fun y m => let w := mem_fixed (Leaves.both leaves (logging_stays p ap)) g y m; out y w.1 w.2.1
  induction p generalizing l ρ log with
  | ret a => exact (avg_pure ..).trans_le ((le _ leaves ap).trans_eq (avg_pure ..).symm)
  | draw d k ih => exact (avg_bind ..).trans_le ((avg_le_avg fun b _ => ih b (h b) (leaves b) ap).trans_eq (avg_bind ..).symm)
  | ask c k ih =>
    rcases c with z | y | ⟨j, y⟩
    · exact ih _ (h _) (leaves _) ap
    · by_cases ap' : Apart F.toPrimitives (twins v y ++ l)
      · exact ih _ h leaves ap'
      · exact le_of_one one fun y m => let w := mem_fixed (Leaves.both leaves (logging_stays (k _) ap')) g y m; out y w.1 w.2.1
    · by_cases hj : j ∈ C
      · have e : logging F C q v x (.prf j y) (l, log) = .ret (F.prf (q.keys j) y, l, log) := by
          unfold logging Law.nest placing; simp only [if_pos hj]; rfl
        have e' : answers F C true q (.inl (.prf j y)) = .ret (F.prf (q.keys j) y) := if_pos hj
        rw [Prog.serve, e] at leaves ⊢
        rw [Prog.via, e']
        exact ih _ (h _) leaves ap
      · obtain ⟨a, l', ρ', u, w⟩ := (h (zero y)).some
        obtain ⟨z, m, log', e, e'⟩ := read_named (q := q) (log := log) g j hj ap (fine a l' ρ' u _ (w (.head _)))
        rw [Prog.serve, e] at leaves ⊢
        rw [Prog.via]
        erw [fixed_bind, e', PMF.pure_bind]
        exact ih _ (h _) (leaves _) ap
/-- Code that reads oracles and the wrapper's cells alone leaves the log as it is. -/
theorem plain_serve {p : Here α} (log) :
    (p.via aside').serve naming log = (·, log) <$> p.via fun c => call (R := Wide.Ans) (Sum.inl c) :=
  (Proof.Text.serve_via ..).trans (serve_kept (fun _ => rfl) p)
theorem plain_fixed {p : Here α} (h : Only Plain p) :
    fixed g (p.via fun c => call (R := Wide.Ans) (Sum.inl c)) = fixed (high g) p := by
  conv_rhs => rw [← Common.via_self p]
  refine h.fixed_eq ?_
  rintro ((_ | _) | _ | _) h <;> first | rfl | exact h.elim
end Graupel.Turns.Crew
