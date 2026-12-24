-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgDeep`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Rep
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeNum
open Moulin
noncomputable section
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority
variable {S α β : Type} {m n : ℕ}

def Deep : ℕ → Program S α → Prop
  | 0, .step .. => False
  | n + 1, .step _ k => ∀ r, Deep n (k r)
  | _, _ => True
theorem Deep.done (b : α) : Deep n (pure b : Program S α) := by cases n <;> trivial
theorem Deep.fail : Deep n (.fail : Program S α) := by cases n <;> trivial
theorem Deep.mono : ∀ {m n} {p : Program S α}, Deep m p → m ≤ n → Deep n p
  | _, _, .done b, _, _ => .done b
  | _, _, .fail, _, _ => .fail
  | 0, _, .step .., h, _ => h.elim
  | _ + 1, 0, .step .., _, e => by omega
  | _ + 1, _ + 1, .step .., h, e => fun r => (h r).mono (by omega)
theorem Deep.bind {f : α → Program S β} (h' : ∀ a, Deep n (f a)) : ∀ {m} {p : Program S α}, Deep m p → Deep (n + m) (p >>= f)
  | _, .done b, _ => (h' b).mono (by omega)
  | _, .fail, _ => .fail
  | 0, .step .., h => h.elim
  | _ + 1, .step .., h => fun r => Deep.bind h' (h r)
theorem Deep.seq {p : Program S α} {f : α → Program S β} (m : ℕ) (h : Deep m p) (h' : ∀ a, Deep (n - m) (f a))
    (e : m ≤ n := by omega) : Deep n (p >>= f) := (Deep.bind h' h).mono (by omega)
theorem Deep.map {p : Program S α} {f : α → β} (h : Deep n p) : Deep n (f <$> p) :=
  (Deep.bind (n := 0) (fun a => .done (f a)) h).mono (by omega)
theorem Deep.par : ∀ {n} {p : Program S α} {q : Program S β}, Deep n p → Deep n q → Deep n (p.par q)
  | _, .done a, q, _, h => by rw [show (Program.done a).par q = (a, ·) <$> q by cases q <;> rfl]; exact h.map
  | _, .fail, q, _, _ => by cases q <;> exact .fail
  | _, .step .., .fail, _, _ => .fail
  | _, .step .., .done _, h, _ => by rw [Program.par]; exact h.map
  | 0, .step .., .step .., h, _ => h.elim
  | _ + 1, .step .., .step .., h, h' => by rw [Program.par]; exact fun r => (h _).par (h' _)
theorem Deep.all [Zero α] {k} {p : ℕ → Program S α} (h : ∀ i, Deep n (p i)) : Deep n (MoulinMajority.Adaptive.all k p) := by
  refine Deep.map ?_
  induction List.range k with
  | nil => exact .done _
  | cons a l ih => exact ((h a).par ih).map
theorem Deep.need (p : Prop) : Deep n (MoulinMajority.Adaptive.need p : Program S Unit) := by unfold MoulinMajority.Adaptive.need; split_ifs; exacts [.done _, .fail]
variable [AddCommGroup S] [Module Fp S] [One S]
omit [Module Fp S] [One S] in
theorem Deep.claims {mask k} {p : Pairs S} {v} : Deep 1 (openRelations mask k p v) := fun _ => trivial
omit [Module Fp S] [One S] in
theorem Deep.tell {k} {p : Pairs S} {v} : Deep 1 (reveal k p v) := Deep.claims.map
omit [Module Fp S] [One S] in
theorem Deep.masked {b k} {p : Pairs S} {v} : Deep 1 (maskedOpen b k p v) := Deep.claims.map
omit [Module Fp S] [One S] in
theorem Deep.round : ∀ l : List (S × S), Deep 1 (mergeRound l)
  | [] => .done _
  | [_] => .done _
  | _ :: _ :: l => by rw [mergeRound]; exact (Deep.masked.par (Deep.round l)).map
omit [Module Fp S] [One S] in
theorem Deep.rounds : ∀ (n : ℕ) (l : List (S × S)), Deep n (mergeRounds n l)
  | 0, _ => .done _
  | n + 1, l => Deep.bind (Deep.rounds n) (Deep.round l)
attribute [local irreducible] Deep
theorem Deep.less (x : Num S) (k : ℕ) : Deep 5 (x.less k) := (Deep.rounds 5 _).map
omit [Module Fp S] [One S] in
theorem Deep.good {k} {lt : ℕ → S} : Deep 1 (revealBits k lt) := .seq 1 .tell fun _ => .seq 0 (.need _) fun _ => .done _
omit [Module Fp S] [One S] in
theorem Deep.join {s} {x : ℕ → S} : Deep 1 (monomials s x) := .seq 1 .masked fun _ => .done _
theorem Deep.hot (x : Num S) : Deep 2 x.oneHot := .seq 2 (.seq 1 .join fun _ => .join) fun _ => .done _
theorem Deep.coins {K} {b : ℕ → ℕ → S} : Deep 7 (noiseAndMasks K b) :=
  .seq 1 (.all fun _ => .masked) fun _ => .seq 5
    (.par (.all fun _ => by dsimp only; split_ifs <;> exact .less ..) (.all fun _ => (Deep.hot _).mono (by omega)))
    fun _ => .seq 1 (.par .good (.all fun _ => .masked)) fun _ => .done _
theorem deep_batching (r : Row) (kept e : ℕ → S) (K live) : Deep 7 (batchProgram r kept e K live) :=
  .seq 7 (.par (.seq 2 (.all fun _ => .seq 1 .masked fun _ => .tell) fun _ => .seq 1 (.all fun _ => .masked) fun _ => .done _) .coins)
    fun _ => .done _
theorem deep_making (r : Row) (kept e : ℕ → S) : Deep 13 (keygenProgram r kept e) :=
  .seq 7 (.par (.seq 2 (.seq 1 .masked fun _ => .seq 1 .tell fun _ => .seq 0 (.need _) fun _ => .done _) fun _ =>
      .par (Deep.masked.mono (by omega)) (.seq 1 .masked fun _ => .seq 1 .masked fun _ => .done _))
    (.all fun _ => .seq 1 .masked fun _ => .seq 5 (.less ..) fun _ => .seq 1 .good fun _ => .done _))
    fun _ => .seq 0 (.need _) fun _ => .seq 6 (.seq 1 .tell fun _ => .seq 4 (.all fun _ => (Deep.rounds 4 _).map) fun _ => .masked)
      fun _ => .done _
end MoulinMajority.Adaptive.Code
