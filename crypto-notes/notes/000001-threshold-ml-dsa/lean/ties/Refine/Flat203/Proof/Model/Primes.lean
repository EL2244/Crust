import Refine.Flat203.Proof.Model.Trees
import Refine.Flat.Proof.Held
/-! # The rounds over the two primes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Flat (cat Ext after p)

variable [Fr : Frame] {g : Cell Srt → Val} {E : Type} [Field E] (c : Coder E) {F G Z : Type} [CommRing F] [CommRing G]
  (A : Ext F) (B : Ext G)

omit Fr in
theorem rd_words (n : ℕ) (f : ℕ → Word) : rd (Decode.pi n Decode.word) f = fun i : Fin n => f i :=
  funext fun i => congrArg f (by simp [Decode.word])
theorem readOf_eq (k : F → Soft St Z) :
    (via words (Decode.pi A.reads Decode.word) >>= fun v => k (A.read v)) = (c.tape g).readOf A >>= k := by
  simp only [via, readOf, bind_assoc, pure_bind, rd_words]
  rw [show (Decode.pi A.reads Decode.word).w = A.reads from Nat.mul_one _]
  rfl
theorem drawOf_eq (k : F → Soft St Z) :
    (via (bare g) (Decode.pi A.draws Decode.word) >>= fun v => k (A.draw v)) = (c.tape g).drawOf A >>= k := by
  simp only [via, drawOf, bind_assoc, pure_bind, rd_words]
  rw [show (Decode.pi A.draws Decode.word).w = A.draws from Nat.mul_one _]
  rfl
theorem drawsOf_eq (n : ℕ) (k : (ℕ → F) → Soft St Z) :
    (via (bare g) (Decode.pi n (Decode.pi A.draws Decode.word)) >>= fun v => k (point (A.draw ∘ v))) =
      many ((c.tape g).drawOf A) n >>= k := by
  have e : via (bare g) (WordReading.map (Decode.pi A.draws Decode.word) A.draw) = (c.tape g).drawOf A := by
    rw [via_map, drawOf_eq c A, bind_pure]
  rw [← e, ← via_pi (source_bare g) _ n (k := fun v => k (point v)) fun _ => rfl]
  simp only [via, bind_assoc, pure_bind]
  rfl

/-- The steps of n rounds over both fields, and over the second alone. -/
def bothSteps (n : ℕ) : List Step :=
  let two (n : ℕ) := (Decode.pi n Decode.word).pair (Decode.pi n Decode.word)
  (List.range n).flatMap fun _ => [.msg ((two A.reads).pair (two B.reads)),
    .draw ((Decode.pi A.draws Decode.word).pair (Decode.pi B.draws Decode.word))]
@[inherit_doc bothSteps]
def digitSteps (n : ℕ) : List Step := (List.range n).flatMap fun _ =>
  [.msg ((Decode.pi B.reads Decode.word).pair (Decode.pi B.reads Decode.word)), .draw (Decode.pi B.draws Decode.word)]
omit Fr in
theorem flatMap_succ {α : Type*} (l : List α) (n : ℕ) :
    ((List.range (n + 1)).flatMap fun _ => l) = l ++ (List.range n).flatMap fun _ => l := by
  simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
omit Fr in
theorem flatMap_add {α : Type*} (l : List α) (a b : ℕ) : ((List.range (a + b)).flatMap fun _ => l) =
    ((List.range a).flatMap fun _ => l) ++ (List.range b).flatMap fun _ => l := by
  simp only [List.range_add, List.flatMap_append, List.flatMap_map]

theorem quiet_both (step : ℕ → F → F → F → F → F) : ∀ (ks : List ℕ) st,
    Quiet g (Aggregate.Flat.bothRounds A B none step ks st) (bothSteps A B ks.length)
      ((c.tape g).bothRounds A B true 0 step ks st)
  | [], st => .ret st
  | k :: ks, st => by
    refine ((Quiet.send _ fun m => .draw _ fun x => quiet_both step ks _).steps (flatMap_succ [_, _] ks.length).symm).congr ?_
    rw [Tape.bothRounds]
    simp only [via_pair source_words, via_pair (source_bare g), bind_assoc, pure_bind, ifDigest, if_true,
      show (c.tape g).grind 0 = pure () from rfl]
    rw [← readOf_eq c A]
    refine bind_congr fun _ => ?_
    rw [← readOf_eq c A]
    refine bind_congr fun _ => ?_
    rw [← readOf_eq c B]
    refine bind_congr fun _ => ?_
    rw [← readOf_eq c B]
    refine bind_congr fun _ => ?_
    rw [← drawOf_eq c A]
    refine bind_congr fun _ => ?_
    rw [← drawOf_eq c B]
theorem quiet_digits : ∀ (ks : List ℕ) st,
    Quiet g (Aggregate.Flat.digitRounds B ks st) (digitSteps B ks.length) ((c.tape g).digitRounds B ks st)
  | [], st => .ret st
  | k :: ks, st => by
    refine ((Quiet.send _ fun m => .draw _ fun x => quiet_digits ks _).steps (flatMap_succ [_, _] ks.length).symm).congr ?_
    rw [Tape.digitRounds]
    simp only [via_pair source_words, bind_assoc, pure_bind]
    rw [← readOf_eq c B]
    refine bind_congr fun _ => ?_
    rw [← readOf_eq c B]
    refine bind_congr fun _ => ?_
    rw [← drawOf_eq c B]

/-- The rows of the link, read as integers. -/
def rowsOf (d r : ℕ) (v : List Word) (y t : ℕ) : ℕ := if y < 2 ^ r ∧ t < d then (v.getD (d * y + t) 0).val else 0
theorem rows_eq (d r : ℕ) (k : (ℕ → ℕ → ℕ) → Soft St Z) :
    (via words (Decode.pi (2 ^ r) (Decode.pi d Decode.word)) >>= fun v => k fun y t => (point (point v y) t).val) =
      words (d * 2 ^ r) >>= fun v => k (rowsOf d r v) := by
  simp only [via, bind_assoc, pure_bind]
  rw [show (Decode.pi (2 ^ r) (Decode.pi d Decode.word)).w = d * 2 ^ r from by
    show 2 ^ r * (d * 1) = _; rw [Nat.mul_one, Nat.mul_comm]]
  refine bind_congr fun v => congrArg k (funext fun y => funext fun t => ?_)
  unfold rowsOf point
  by_cases hy : y < 2 ^ r
  · by_cases ht : t < d
    · rw [dif_pos ht, dif_pos hy, if_pos ⟨hy, ht⟩, rd_pi, rd_words]
      exact congrArg (fun i => (v.getD i 0).val) (by show y * (d * 1) + t = _; rw [Nat.mul_one, Nat.mul_comm])
    · rw [dif_neg ht, if_neg fun h => ht h.2]; rfl
  · rw [dif_neg hy, if_neg fun h => hy h.1]
    split <;> rfl

/-- The first draws, the rounds and the rows, then tail. -/
def primesProt {S : Type} (n r b : ℕ) (start : G → G) (tail : Points F G → (ℕ → ℕ → ℕ) → Prot S) : Prot S :=
  ground b ((Fin n → Fin A.draws → Word) × (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word)) fun d =>
  (Aggregate.Flat.bothRounds A B none (fun k c m₁ m₂ x => c - point (A.draw ∘ d.1) k * (m₁ + m₂) + x * (m₁ + x * m₂))
    (List.range n).reverse ((0, 0), start (B.draw d.2.2), 0)).bind fun a =>
  (Aggregate.Flat.bothRounds A B none (fun _ => after) (List.range 8).reverse ((a.1.1, 0), a.2.1, 0)).bind fun b =>
  (Aggregate.Flat.digitRounds B (List.range 4).reverse (b.2.1, 0)).bind fun e =>
  .send (Fin (2 ^ r) → Fin (A.d + B.d) → Word) fun v =>
  tail ⟨point (A.draw ∘ d.2.1), a.1.2, b.1.2, b.1.1, B.draw d.2.2, a.2.2, b.2.2, e.2, e.1⟩ fun y t => (point (point v y) t).val
@[inherit_doc primesProt]
def primesSteps (n r : ℕ) : List Step :=
  let f := Decode.pi A.draws Decode.word
  .draw (Decode.word.pair ((Decode.pi n f).pair ((Decode.pi 8 f).pair (Decode.pi B.draws Decode.word)))) ::
    (bothSteps A B (n + 8) ++ digitSteps B 4 ++ [.msg (Decode.pi (2 ^ r) (Decode.pi (A.d + B.d) Decode.word))])
omit Fr in
theorem rounds_both : ∀ n, rounds (bothSteps A B n) = n
  | 0 => rfl
  | n + 1 => by
    rw [show bothSteps A B (n + 1) = [_, _] ++ bothSteps A B n from flatMap_succ [_, _] n, rounds_append, rounds_both n,
      Nat.add_comm]
    rfl
theorem runs_primes {S : Type} (n r : ℕ) {b : ℕ} (hb : b ≠ 0) (start : G → G) {tail : Points F G → (ℕ → ℕ → ℕ) → Prot S}
    {t : Points F G → (ℕ → ℕ → ℕ) → Soft St S} (h : ∀ x V, Quiet g (tail x V) [] (t x V)) :
    Runs g (primesProt A B n r b start tail) (primesSteps A B n r) (b :: List.replicate (n + 12) 0)
      ((c.tape g).primes A B true n 4 b 0 start >>= fun x => words ((A.d + B.d) * 2 ^ r) >>= fun v =>
        t x (rowsOf (A.d + B.d) r v)) := by
  refine ((Runs.ground ((Decode.pi n (Decode.pi A.draws Decode.word)).pair ((Decode.pi 8 (Decode.pi A.draws Decode.word)).pair
    (Decode.pi B.draws Decode.word))) hb fun d => (quiet_both c A B _ _ _).bind fun a => (quiet_both c A B _ _ _).bind fun b =>
    (quiet_digits c B _ _).bind fun e =>
    .send (Decode.pi (2 ^ r) (Decode.pi (A.d + B.d) Decode.word)) fun v => h _ _).steps ?_ ?_).congr ?_
  · simp only [List.length_reverse, List.length_range, primesSteps, bothSteps, flatMap_add, List.append_assoc]
  · simp only [List.length_reverse, List.length_range, rounds_append, rounds_both]
    rfl
  · rw [Tape.primes]
    simp only [via_pair (source_bare g), bind_assoc, pure_bind, ifDigest, if_true,
      show ∀ x, (c.tape g).grindSub x = pure () from fun _ => rfl]
    refine bind_congr fun _ => ?_
    rw [← drawsOf_eq c A]
    refine bind_congr fun _ => ?_
    rw [← drawsOf_eq c A]
    refine bind_congr fun _ => ?_
    rw [← drawOf_eq c B]
    exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => rows_eq _ _ _

end Refine.Flat203
