import MoulinMajority.Model.Program
/-! # The comparison tree ends within its rounds

Each round halves the number of segments. A comparison has 22 or 23 segments, which five rounds reduce to one; after the four rounds of the key
test two remain, and its last round merges them. -/
noncomputable section
namespace MoulinMajority
variable {S α β : Type}

/-- On all opened values, each result of the program has the property. -/
def Program.Gives (A : α → Prop) : Program S α → Prop
  | .done a => A a
  | .fail => True
  | .step _ k => ∀ r, (k r).Gives A
theorem Program.Gives.bind {A : α → Prop} {B : β → Prop} {p : Program S α} {f : α → Program S β} (h : p.Gives A) (g : ∀ a, A a → (f a).Gives B) :
    (p >>= f).Gives B := by
  induction p with
  | done a => exact g a h
  | fail => trivial
  | step _ _ ih => exact fun r => ih r (h r)
theorem Program.Gives.congr {A : α → Prop} {p : Program S α} {f g : α → Program S β} (h : p.Gives A) (e : ∀ a, A a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | done a => exact e a h
  | fail => rfl
  | step c _ ih => exact congrArg (Program.step c) (funext fun r => ih r (h r))
theorem Program.Gives.par {B : β → Prop} (p : Program S α) {q : Program S β} (h : q.Gives B) : (p.par q).Gives (B ·.2) := by
  induction p generalizing q with
  | done a => exact h.bind fun _ e => e
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b =>
      have all (p : Program S α) : p.Gives fun _ => True := by induction p <;> trivial
      exact (all (.step c k)).bind fun _ _ => h
    | fail => trivial
    | step => exact fun _ => ih _ (h _)
variable [AddCommGroup S]
theorem mergeRound_halves : ∀ l : List (S × S), (mergeRound l).Gives (·.length = (l.length + 1) / 2)
  | [] | [_] => by simp [mergeRound, pure, Program.Gives]
  | _ :: _ :: l => (Program.Gives.par _ (mergeRound_halves l)).bind fun z e => by
    show (_ :: z.2).length = _
    simp only [List.length_cons] at e ⊢; omega
/-- **Segments left.** From at most 2^n m segments, n rounds leave at most m. -/
theorem mergeRounds_left (m : ℕ) : ∀ (n : ℕ) (l : List (S × S)), l.length ≤ 2 ^ n * m → (mergeRounds n l).Gives (·.length ≤ m)
  | 0, l, h => show l.length ≤ m by simpa using h
  | n + 1, l, h => (mergeRound_halves l).bind fun l' e => mergeRounds_left m n l' (by rw [pow_succ', mul_assoc] at h; omega)
/-- **Further rounds.** On at most 2^n segments, each number of rounds from n on gives the same program. -/
theorem mergeRounds_same : ∀ (n k : ℕ) (l : List (S × S)), l.length ≤ 2 ^ n → mergeRounds (n + k) l = mergeRounds n l
  | 0, 0, _, _ => rfl
  | 0, k + 1, [], h | 0, k + 1, [_], h => mergeRounds_same 0 k _ h
  | 0, _ + 1, _ :: _ :: _, h => by simp at h
  | n + 1, k, l, h => by
    rw [Nat.add_right_comm, mergeRounds, mergeRounds]
    exact (mergeRound_halves l).congr fun l' e => mergeRounds_same n k l' (by rw [pow_succ] at h; omega)
end MoulinMajority
