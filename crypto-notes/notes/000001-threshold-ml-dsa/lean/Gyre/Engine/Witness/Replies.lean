import Gyre.Engine.Statement.Game
import Common.Tools.Prog
/-! # Witness: the replies of the game, the starts and groups that it takes, and the reach of the claim's premises -/
noncomputable section
namespace Gyre.Engine.Replies
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The answers of the real game. -/
abbrev real (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) :=
  answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω
/-- The adversary reads the engine's hash at each input. -/
theorem hash_shows (ω : Coins p) (s : State p) (x : HashIn p) :
    real Γ H E ω (.hash x) (s, ()) = (fun r => (List.ofFn r, s, ())) <$> hashG x := by
  simp only [real, answer]
/-- Below the cap on processes an honest party starts a key generation, or a signing task under a key that it stores, whatever runs already. -/
theorem start_taken (ω : Coins p) (s : State p) (i : Party p) (task : Task p) (hi : i ∉ p.C) (hn : s.procs.length < p.procs)
    (ht : ∀ name w B, task = .sign name w B → (s.stored i name).isSome) :
    real Γ H E ω (.start i task) (s, ()) = pure ([], { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] }, ()) := by
  simp only [real, answer]
  rw [if_pos ⟨hi, hn, by cases task <;> simp_all⟩]
/-- A dealer that accepts a list shows the coefficients of its sum. -/
theorem header_shows (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) (M : Members p) (hx : s.procs[n]? = some x)
    (ok : x.members = none ∧ M x.party = some n ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) :
    Leaves (fun y => ∃ γ, (List.ofFn (header (rowsOf (x.task, M)) (ω.of n) γ).sigma).flatMap List.ofFn <:+ y.1)
      (real Γ H E ω (.deal n M) (s, ())) := by
  simp only [real, answer, Move.proc, hx, if_pos ok]
  exact fun γ => ⟨γ, List.suffix_append _ _⟩
/-- A release shows the values of the opening, before the lock and after it. -/
theorem release_shows (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) (M : Members p) (hx : s.procs[n]? = some x)
    (hM : x.members = some M) (hh : x.halted = false) (v note k) (hv : (node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k) :
    Leaves (·.1 = v) (real Γ H E ω (.release n) (s, ())) := by
  simp only [real, answer, Move.proc, hx, hM, Option.elim, step, hv, hh, Bool.false_eq_true, if_false]
  split <;> rfl
/-- A member gives its part in each group of `2 f + 1` dealers that holds it, also beside corrupt dealers. -/
theorem parts_show (ω : Coins p) (s : State p) (n : ℕ) (x : Proc p) (M : Members p) (hx : s.procs[n]? = some x)
    (hM : x.members = some M) (hh : x.halted = false) (D h V) (hV : x.view = .dealt D h :: V) (a k)
    (hv : (node Γ H E ω s (x.task, M) x.party x.view).1 = .sum [a] k) (G) (hG : G ⊆ D ∧ #G = 2 * p.f + 1) (hj : x.party ∈ G) :
    real Γ H E ω (.parts n fun _ => some G) (s, ()) =
      (·, s, ()) <$> [0].mapM fun i => part (x.task, M) x.view G x.party i ([a].getD i 0) := by
  simp only [real, answer, Move.proc, hx, hM, Option.elim, step, hv, hh, Bool.false_eq_true, if_false]
  rw [hV]
  simp only [hj, if_true]
  rw [if_pos (by simpa using hG)]
  rfl
/-- Each statement counts from each corrupt member of a list, whether or not it was made. -/
theorem corrupt_counts (s : State p) (sid : Sid p) (x : Statement p) : #{j ∈ p.C | (sid.2 j).isSome} ≤ s.count sid x :=
  card_le_card fun _ hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2, .inl (mem_filter.1 hj).1⟩
/-- The conditions on the committee hold for each size up to 128, each threshold above `2 f` and each set of `f` corrupt parties. -/
theorem ok_reaches (p : Setup) (hN : p.N ≤ 128) (hf : 2 * p.f < p.T) (hT : p.T ≤ p.N) (hC : #p.C ≤ p.f) : p.Ok := ⟨hN, hf, hT, hC⟩
/-- The counts read what they name: an adversary with one call of the hash, two steps and three reads of pads is within one and two, and not within less. -/
theorem counts_name (x : HashIn p) (y : PadIn p) (out) (qG a : ℕ) :
    Bounded (.ask (.pad y) fun _ => .ask (.hash x) fun _ => .ask (.vote 0) fun _ => .ask (.pad y) fun _ => .ask (.coin 0) fun _ =>
      .ask (.pad y) fun _ => .ret out) qG a ↔ 1 ≤ qG ∧ 2 ≤ a := by
  simp [Bounded, Prog.Calls]
  omega
end Gyre.Engine.Replies
