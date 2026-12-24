import MoulinHelped.Model.Program
/-! # Rounds of a comparison tree

Each round halves the list of segments. Five rounds reduce it to one segment of a number with 22 or 23 digits, so further rounds
change nothing. The key test stops after four rounds, at the two segments that it reads. -/
noncomputable section
namespace MoulinHelped.Counters
open Moulin
variable {S α β : Type}

/-- Each result of the program meets `P`, whatever values are opened. -/
def Ends (P : α → Prop) : Program S α → Prop
  | .done a => P a | .fail => True | .step _ k => ∀ r, Ends P (k r)
theorem Ends.bind {P : α → Prop} {Q : β → Prop} {f : α → Program S β} (hf : ∀ a, P a → Ends Q (f a)) :
    ∀ {p : Program S α}, Ends P p → Ends Q (p >>= f)
  | .done a, h => hf a h
  | .fail, _ => trivial
  | .step _ _, h => fun r => Ends.bind hf (h r)
theorem Ends.congr {P : α → Prop} {f g : α → Program S β} (hf : ∀ a, P a → f a = g a) : ∀ {p : Program S α}, Ends P p → p >>= f = p >>= g
  | .done a, h => hf a h
  | .fail, _ => rfl
  | .step c _, h => congrArg (Program.step c) (funext fun r => Ends.congr hf (h r))
theorem ends_true : ∀ p : Program S α, Ends (fun _ => True) p
  | .done _ | .fail => trivial
  | .step _ k => fun r => ends_true (k r)
theorem Ends.par {Q : β → Prop} : ∀ (p : Program S α) {q : Program S β}, Ends Q q → Ends (fun z => Q z.2) (p.par q)
  | .done _, _, h => by rw [Program.par]; exact Ends.bind (fun _ h => h) h
  | .fail, q, _ => by cases q <;> trivial
  | .step _ k, .step .., h => by rw [Program.par]; exact fun r => Ends.par (k _) (h _)
  | .step c k, .done b, h => by
    rw [Program.par]; exact Ends.bind (f := fun a => .done (a, b)) (fun _ _ => h) (ends_true (.step c k))
  | .step .., .fail, _ => trivial

variable [AddCommGroup S]
theorem round_length : ∀ l : List (S × S), Ends (·.length = (l.length + 1) / 2) (mergeRound l)
  | [] | [_] => by simp [mergeRound, Ends, pure]
  | x :: y :: l => by
    rw [mergeRound]
    exact Ends.bind (fun z h => by simp only [Function.comp, Ends, List.length_cons] at h ⊢; omega) (Ends.par _ (round_length l))
theorem rounds_short : ∀ (n : ℕ) (l : List (S × S)), l.length ≤ 1 → mergeRounds n l = pure l
  | 0, _, _ => rfl
  | n + 1, [], h | n + 1, [_], h => rounds_short n _ h
  | _ + 1, _ :: _ :: _, h => by simp at h
theorem rounds_room (k : ℕ) : ∀ (n : ℕ) (l : List (S × S)), l.length ≤ 2 ^ n → mergeRounds (n + k) l = mergeRounds n l
  | 0, l, h => by rw [rounds_short _ l h]; rfl
  | n + 1, l, h => by
    rw [Nat.add_right_comm, mergeRounds, mergeRounds]
    exact Ends.congr (fun a e => rounds_room k n a (by rw [pow_succ] at h; omega)) (round_length l)

/-- On a number of at most 32 digits, each count of rounds from five on gives the same program. On 22 digits, four rounds leave two
segments. -/
theorem mergeRounds_same [Module Fp S] [One S] (x : Num S) (b : ℕ) :
    (x.g ≤ 32 → ∀ k, mergeRounds (5 + k) (x.segments b) = mergeRounds 5 (x.segments b)) ∧
    (x.g = 22 → Ends (·.length = 2) (mergeRounds 4 (x.segments b))) := by
  have e : (x.segments b).length = x.g := by simp [Num.segments]
  refine ⟨fun h k => rounds_room k 5 _ (by omega), fun h => ?_⟩
  refine (round_length _).bind fun a ha => (round_length _).bind fun b hb => (round_length _).bind fun c hc =>
    (round_length _).bind fun d hd => ?_
  show d.length = 2
  omega
end MoulinHelped.Counters
