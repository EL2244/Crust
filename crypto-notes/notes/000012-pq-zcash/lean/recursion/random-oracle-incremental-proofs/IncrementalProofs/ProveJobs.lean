import Mathlib
/-! Prove, jobs, micro-steps, V_job (for one fixed oracle). -/
namespace IncrementalProofs
variable {In Rec : Type}

/-- records made in order, each input derived (ch) from the earlier records -/
def kids (P : In → Rec) (ch : List Rec → In) : ℕ → List Rec
  | 0 => []
  | i+1 => kids P ch i ++ [P (ch (kids P ch i))]
@[simp] theorem kids_length (P : In → Rec) (ch) : ∀ i, (kids P ch i).length = i
  | 0 => rfl
  | i+1 => by simp [kids, kids_length P ch i]
theorem kids_take (P : In → Rec) (ch) {i : ℕ} : ∀ {n}, i ≤ n → (kids P ch n).take i = kids P ch i
  | 0, h => by obtain rfl : i = 0 := by omega
               rfl
  | n+1, h => by
      rcases Nat.lt_or_ge n i with h' | h'
      · obtain rfl : i = n+1 := by omega
        exact List.take_of_length_le (by simp)
      · rw [kids, List.take_append_of_le_length (by simpa using h'), kids_take P ch h']

/-- the verifier reads record r of the list l with the input x derived from the records before it -/
def Reads (ch : List Rec → In) (l : List Rec) (x : In) (r : Rec) : Prop :=
  ∃ i, ∃ h : i < l.length, x = ch (l.take i) ∧ r = l[i]

theorem reads_kids {P : In → Rec} {ch n x r} (h : Reads ch (kids P ch n) x r) :
    ∃ i < n, x = ch (kids P ch i) ∧ r = P x := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  have hi' : i < n := by simpa using hi
  refine ⟨i, hi', by rw [kids_take P ch hi'.le], ?_⟩
  rw [kids_take P ch hi'.le]
  have h1 : (kids P ch n).take (i+1) = kids P ch (i+1) := kids_take P ch hi'
  rw [List.take_succ_eq_append_getElem hi, kids_take P ch hi'.le, kids] at h1
  simpa using h1

/-- the first record that differs has the honest input -/
theorem first_diff (P : In → Rec) (ch) (l : List Rec) : l = kids P ch l.length ∨
    ∃ i < l.length, ∃ r, Reads ch l (ch (kids P ch i)) r ∧ r ≠ P (ch (kids P ch i)) := by
  by_contra hc
  push Not at hc
  have : ∀ i, i ≤ l.length → l.take i = kids P ch i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have e := ih (by omega)
      rw [List.take_succ_eq_append_getElem (by omega), kids, e,
        hc.2 i (by omega) (l[i]'(by omega)) ⟨i, by omega, by rw [e], rfl⟩]
  exact hc.1 (by rw [← this _ le_rfl, List.take_length])

/-- A frame of level j+1 has n j children, in lexicographic order.
child, asm are total: defined whatever the records hold. -/
structure Job (In Rec : Type) where
  n : ℕ → ℕ
  npos : ∀ j, 0 < n j
  child : ℕ → In → List Rec → In
  asm : ℕ → In → List Rec → Rec
  base : In → Rec
  acc : ℕ → In → Rec → Prop

namespace Job
variable (S : Job In Rec)
def prove : ℕ → In → Rec
  | 0 => S.base
  | j+1 => fun x => S.asm j x (kids (prove j) (S.child j x) (S.n j))
def W : ℕ → ℕ
  | 0 => 1
  | j+1 => S.n j * W j
theorem W_pos : ∀ j, 0 < S.W j
  | 0 => Nat.one_pos
  | j+1 => Nat.mul_pos (S.npos j) (W_pos j)
abbrev St (Rec : Type) := List (List Rec) ⊕ Rec
/-- honest open frames after N calls (mixed radix), top frame first -/
def hon : ℕ → In → ℕ → List (List Rec)
  | 0, _, _ => []
  | j+1, x, N => kids (S.prove j) (S.child j x) (N / S.W j) ::
      hon j (S.child j x (kids (S.prove j) (S.child j x) (N / S.W j))) (N % S.W j)
def honS (j : ℕ) (x : In) (N : ℕ) : St Rec :=
  if N < S.W j then .inl (S.hon j x N) else .inr (S.prove j x)
def init (j : ℕ) : List (List Rec) := List.replicate j []
/-- micro-step: one level-0 call, append, replace each full frame by its assembled record -/
def step : ℕ → In → List (List Rec) → St Rec
  | 0, x, _ => .inr (S.base x)
  | _+1, _, [] => .inl []
  | j+1, x, l :: rest => match step j (S.child j x l) rest with
      | .inl rest' => .inl (l :: rest')
      | .inr r => if (l ++ [r]).length = S.n j then .inr (S.asm j x (l ++ [r]))
          else .inl ((l ++ [r]) :: init j)
def stepS (j : ℕ) (x : In) : St Rec → St Rec
  | .inl st => S.step j x st
  | .inr r => .inr r
def Shape : ℕ → ℕ → List (List Rec) → Prop
  | 0, _, st => st = []
  | _+1, _, [] => False
  | j+1, N, l :: rest => l.length = N / S.W j ∧ Shape j (N % S.W j) rest
/-- V_job reads record r at level i with derived input y -/
def JR : ℕ → In → List (List Rec) → ℕ → In → Rec → Prop
  | j+1, x, l :: rest, i, y, r => (i = j ∧ Reads (S.child j x) l y r) ∨ JR j (S.child j x l) rest i y r
  | _, _, _, _, _, _ => False
def ShapeS (j N : ℕ) : St Rec → Prop
  | .inl st => N < S.W j ∧ S.Shape j N st
  | .inr _ => N = S.W j
def JRS (j : ℕ) (x : In) : St Rec → ℕ → In → Rec → Prop
  | .inl st => S.JR j x st
  | .inr r => fun i y r' => i = j ∧ y = x ∧ r' = r

theorem hon_zero : ∀ j x, S.hon j x 0 = init j
  | 0, _ => rfl
  | j+1, x => by simp [hon, kids, hon_zero j, init, List.replicate_succ]

theorem step_hon : ∀ j x N, N < S.W j → S.step j x (S.hon j x N) = S.honS j x (N+1)
  | 0, x, N, _ => by simp [step, honS, W, prove]
  | j+1, x, N, h => by
      have hW := S.W_pos j
      have hr := Nat.mod_lt N hW
      have hd := Nat.div_add_mod N (S.W j)
      have hi : N / S.W j < S.n j := (Nat.div_lt_iff_lt_mul hW).2 h
      rw [hon, step, step_hon j _ _ hr]
      generalize N / S.W j = i at *
      generalize N % S.W j = r at *
      have hm : S.W j * (i+1) ≤ S.W (j+1) := by
        rw [W, mul_comm (S.n j)]; exact Nat.mul_le_mul_left _ hi
      by_cases h1 : r + 1 < S.W j
      · have h2 : N + 1 < S.W (j+1) := by rw [mul_add] at hm; omega
        have e : N + 1 = (r+1) + S.W j * i := by omega
        have e1 : (N+1) / S.W j = i := by
          rw [e, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt h1, zero_add]
        have e2 : (N+1) % S.W j = r+1 := by
          rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
        simp [honS, h1, h2, hon, e1, e2]
      · have e : N + 1 = S.W j * (i+1) := by rw [mul_add]; omega
        by_cases h3 : i + 1 = S.n j
        · have h2 : ¬ N + 1 < S.W (j+1) := by rw [e, h3, W, mul_comm]; omega
          simp [honS, h1, h2, prove, ← h3, kids]
        · have h2 : N + 1 < S.W (j+1) := by
            rw [e, W, mul_comm (S.n j)]; exact Nat.mul_lt_mul_of_pos_left (by omega) hW
          have e1 : (N+1) / S.W j = i+1 := by rw [e, Nat.mul_div_cancel_left _ hW]
          have e2 : (N+1) % S.W j = 0 := by rw [e, Nat.mul_mod_right]
          simp [honS, h1, h2, h3, hon, e1, e2, hon_zero, kids]

/-- W_J micro-steps run Prove_J: the honest state moves to the next honest state -/
theorem stepS_honS (j x N) (h : N < S.W j) : S.stepS j x (S.honS j x N) = S.honS j x (N+1) := by
  rw [honS, if_pos h]; exact S.step_hon j x N h

theorem shape_hon : ∀ j x N, S.Shape j N (S.hon j x N)
  | 0, _, _ => rfl
  | j+1, _, _ => ⟨by simp, shape_hon j _ _⟩
theorem shapeS_honS (j x N) (h : N ≤ S.W j) : S.ShapeS j N (S.honS j x N) := by
  unfold honS; split
  · exact ⟨‹_›, S.shape_hon _ _ _⟩
  · show N = _; omega

variable (Wf : ℕ → In → Prop)
/-- inputs derived from honest records of a well-formed frame are well formed -/
def WfClosed : Prop := ∀ j x i, Wf (j+1) x → i < S.n j →
  Wf j (S.child j x (kids (S.prove j) (S.child j x) i))
variable {Wf}

theorem jr_hon (hw : S.WfClosed Wf) : ∀ j x N i y r, Wf j x → N < S.W j →
    S.JR j x (S.hon j x N) i y r → Wf i y ∧ r = S.prove i y
  | 0, _, _, _, _, _, _, _, h => h.elim
  | j+1, x, N, i, y, r, hx, hN, h => by
      have hi : N / S.W j < S.n j := (Nat.div_lt_iff_lt_mul (S.W_pos j)).2 hN
      rcases h with ⟨rfl, h⟩ | h
      · obtain ⟨k, hk, rfl, e⟩ := reads_kids h
        exact ⟨hw _ _ _ hx (by omega), e⟩
      · exact jr_hon hw j _ _ i y r (hw _ _ _ hx hi) (Nat.mod_lt _ (S.W_pos j)) h
theorem jrs_honS (hw : S.WfClosed Wf) {j x N i y r} (hx : Wf j x)
    (h : S.JRS j x (S.honS j x N) i y r) : Wf i y ∧ r = S.prove i y := by
  unfold honS at h; split at h
  · exact S.jr_hon hw _ _ _ _ _ _ hx ‹_› h
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨hx, rfl⟩

theorem diff (hw : S.WfClosed Wf) : ∀ j x N st, Wf j x → N < S.W j → S.Shape j N st →
    st = S.hon j x N ∨ ∃ i y r, S.JR j x st i y r ∧ Wf i y ∧ r ≠ S.prove i y
  | 0, _, _, _, _, _, h => Or.inl h
  | _+1, _, _, [], _, _, h => h.elim
  | j+1, x, N, l :: rest, hx, hN, ⟨h1, h2⟩ => by
      have hi : N / S.W j < S.n j := (Nat.div_lt_iff_lt_mul (S.W_pos j)).2 hN
      rcases first_diff (S.prove j) (S.child j x) l with e | ⟨k, hk, r, h3, h4⟩
      · rw [h1] at e
        rcases diff hw j (S.child j x l) _ rest (e ▸ hw _ _ _ hx hi) (Nat.mod_lt _ (S.W_pos j)) h2
          with e' | ⟨i, y, r, h3, h4⟩
        · left; rw [hon, ← e, ← e']
        · exact Or.inr ⟨i, y, r, Or.inr h3, h4⟩
      · exact Or.inr ⟨j, _, r, Or.inl ⟨rfl, h3⟩, hw _ _ _ hx (by omega), h4⟩
/-- a state of the right shape is the honest one, or V_job reads a record that is not the honest
record of its (well-formed) input -/
theorem diffS (hw : S.WfClosed Wf) {j x N} (hx : Wf j x) : ∀ s, S.ShapeS j N s →
    s = S.honS j x N ∨ ∃ i y r, S.JRS j x s i y r ∧ Wf i y ∧ r ≠ S.prove i y
  | .inl st, ⟨h1, h2⟩ => by
      rcases S.diff hw j x N st hx h1 h2 with e | h
      · left; rw [honS, if_pos h1, e]
      · exact Or.inr h
  | .inr r, h => by
      have h : N = S.W j := h
      by_cases e : r = S.prove j x
      · left; rw [honS, if_neg (by omega), e]
      · exact Or.inr ⟨j, x, r, ⟨rfl, rfl, rfl⟩, hx, e⟩
end Job
#print axioms Job.stepS_honS
#print axioms Job.diffS
end IncrementalProofs
