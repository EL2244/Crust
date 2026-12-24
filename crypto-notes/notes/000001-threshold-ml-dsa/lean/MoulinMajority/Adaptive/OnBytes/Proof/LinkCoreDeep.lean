-- Counterpart under static corruption: `MoulinMajority.Proof.LinkCoreDeep`.
import MoulinMajority.Adaptive.Static.Model.Program
open Moulin
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Core
open Classical Finset Shared.Games Moulin.Proof
variable {S α β : Type}

inductive Deep (Q : β → Prop) : Program S β → ℕ → Prop
  | done {b} : Q b → Deep Q (.done b) 0
  | fail {n} : Deep Q .fail n
  | step {c k n} : (∀ r, Deep Q (k r) n) → Deep Q (.step c k) (n + 1)
abbrev Any : β → Prop := fun _ => True
theorem deep_bind {P : α → Prop} {Q : β → Prop} {p : Program S α} {f : α → Program S β} {n m : ℕ} (h : Deep P p n)
    (h' : ∀ a, P a → Deep Q (f a) m) : Deep Q (p >>= f) (n + m) := by
  show Deep Q (p.bind f) _
  induction h with
  | done u => rw [Nat.zero_add]; exact h' _ u
  | fail => exact .fail
  | step _ ih => rw [Nat.add_right_comm]; exact .step ih
theorem deep_map {P : α → Prop} {Q : β → Prop} {p : Program S α} {f : α → β} {n : ℕ} (h : Deep P p n) (h' : ∀ a, P a → Q (f a)) :
    Deep Q (f <$> p) n := deep_bind (m := 0) h fun a u => .done (h' a u)
theorem deep_par {P : α → Prop} {Q : β → Prop} {p : Program S α} {q : Program S β} {n m : ℕ} (h : Deep P p n) (h' : Deep Q q m) :
    Deep (fun z => P z.1 ∧ Q z.2) (p.par q) (max n m) := by
  induction h generalizing q m with
  | done u => rw [Program.par, Nat.zero_max]; exact deep_map h' fun _ v => ⟨u, v⟩
  | fail => cases q <;> exact .fail
  | step h ih =>
    cases h' with
    | done v => rw [Program.par, Nat.max_zero]; exact deep_map (.step h) fun _ u => ⟨u, v⟩
    | fail => exact .fail
    | step h' => rw [Program.par, Nat.succ_max_succ]; exact .step fun r => ih _ (h' _)
theorem deep_all [Zero α] {n d : ℕ} {p : ℕ → Program S α} (hn : n ≠ 0) (h : ∀ i, Deep Any (p i) d) : Deep Any (all n p) d := by
  have e (l : List ℕ) : Deep Any ((l.map p).foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])) (if l = [] then 0 else d) := by
    induction l with
    | nil => exact Deep.done trivial
    | cons i l ih =>
      have := deep_map (Q := Any) (f := fun z => z.1 :: z.2) (deep_par (h i) ih) fun _ _ => trivial
      rwa [show max d (if l = [] then 0 else d) = if i :: l = [] then 0 else d by split_ifs <;> simp_all] at this
  have := e (List.range n)
  rw [if_neg (by simpa using hn)] at this
  exact deep_map this fun _ _ => trivial
theorem deep_need (c : Prop) : Deep Any (need c : Program S Unit) 0 := by
  unfold need; split_ifs
  exacts [.done trivial, .fail]
variable [AddCommGroup S] [Module Fp S] [One S]
omit [Module Fp S] [One S] in
theorem deep_claims (mask n) (p : Pairs S) (v) : Deep Any (openRelations mask n p v) 1 := .step fun _ => .done trivial
omit [Module Fp S] [One S] in
theorem deep_tell (n) (p : Pairs S) (v) : Deep Any (reveal n p v) 1 := deep_map (deep_claims ..) fun _ _ => trivial
omit [Module Fp S] [One S] in
theorem deep_masked (b n) (p : Pairs S) (v) : Deep Any (maskedOpen b n p v) 1 := deep_map (deep_claims ..) fun _ _ => trivial
omit [Module Fp S] [One S] in
theorem deep_times (n) (x y : ℕ → S) : Deep Any (mulShared n x y) 1 := deep_masked ..
omit [Module Fp S] [One S] in
theorem deep_round : ∀ l : List (S × S), Deep (fun l' => l'.length = (l.length + 1) / 2) (mergeRound l) (if l.length < 2 then 0 else 1)
  | [] => .done (by simp)
  | [_] => .done (by simp)
  | x :: y :: l => by
    have := deep_par (deep_times (if l = [] then 1 else 2) (fun _ => x.2) fun i => if i = 0 then y.1 else y.2) (deep_round l)
    rw [show max 1 (if l.length < 2 then 0 else 1) = if (x :: y :: l).length < 2 then 0 else 1 by simp; split_ifs <;> simp] at this
    rw [mergeRound]
    exact deep_map this fun z u => by simp only [List.length_cons, u.2]; omega
omit [Module Fp S] [One S] in
theorem deep_rounds : ∀ (n : ℕ) (l : List (S × S)), 2 ^ n < 2 * l.length → Deep Any (mergeRounds n l) n
  | 0, _, _ => Deep.done trivial
  | n + 1, l, h => by
    have u := deep_round l
    rw [if_neg (by have := Nat.one_le_two_pow (n := n); omega)] at u
    rw [mergeRounds, Nat.add_comm]
    cases n with
    | zero => exact deep_bind u fun _ _ => Deep.done trivial
    | succ n => exact deep_bind u fun l' e => deep_rounds _ l' (by rw [e]; omega)
theorem deep_less (g : ℕ) (b p : ℕ → S) (k : ℕ) (h : 22 ≤ g) : Deep Any (Num.less ⟨g, b, p⟩ k) 5 :=
  deep_map (deep_rounds 5 _ (by simp [Num.segments]; omega)) fun _ _ => trivial
omit [Module Fp S] [One S] in
theorem deep_good (n) (lt : ℕ → S) : Deep Any (revealBits n lt) 1 :=
  deep_bind (m := 0) (deep_tell ..) fun _ _ => deep_bind (n := 0) (m := 0) (deep_need _) fun _ _ => Deep.done trivial
omit [Module Fp S] [One S] in
theorem deep_join (stage) (m : ℕ → S) : Deep Any (monomials stage m) 1 := deep_bind (m := 0) (deep_times ..) fun _ _ => Deep.done trivial
theorem deep_hot (x : Num S) : Deep Any x.oneHot 2 :=
  deep_bind (m := 0) (deep_bind (deep_join ..) fun _ _ => deep_join ..) fun _ _ => Deep.done trivial
theorem deep_coins {K : ℕ} (h : K ≠ 0) (b : ℕ → ℕ → S) : Deep Any (noiseAndMasks K b) 7 := by
  unfold noiseAndMasks
  refine deep_bind (n := 1) (m := 6) (deep_all h fun _ => deep_times ..) fun p _ => ?_
  dsimp only
  refine deep_bind (n := max 5 2) (m := 1) (deep_par (deep_all (by omega) fun n => ?_) (deep_all (by omega) fun _ => deep_hot _))
    fun x _ => ?_
  · split_ifs <;> exact deep_less _ _ _ _ (by simp)
  · exact deep_bind (n := max 1 1) (m := 0) (deep_par (deep_good ..) (deep_all (by omega) fun _ => deep_masked ..))
      fun _ _ => Deep.done trivial
def Short (out : Outputs S) : Prop := out.shared .checkCoin = 0 ∧ (∀ k, 12 ≤ k → out.shared .seedCoin k = 0) ∧ out.shared .wideMask = 0
theorem deep_batching (r : Row) (kept e : ℕ → S) {K : ℕ} (h : 4 ≤ K) (live : ℕ → ℕ) : Deep Short (batchProgram r kept e K live) 7 :=
  deep_bind (n := max 3 7) (m := 0) (deep_par (deep_bind (n := 2) (m := 1) (Q := Any)
    (deep_all (by omega) fun _ => deep_bind (n := 1) (m := 1) (deep_times ..) fun _ _ => deep_tell ..) fun _ _ =>
      deep_bind (n := 1) (m := 0) (deep_all (by omega) fun _ => deep_masked ..) fun _ _ => Deep.done trivial) (deep_coins (by omega) _))
    fun ⟨⟨_, _, _⟩, _⟩ _ => Deep.done ⟨rfl, fun _ _ => rfl, rfl⟩
omit [One S] in
theorem deep_gram (r : Row) (s : ℕ → S) : Deep Any (gram r s) 2 := by
  unfold gram
  exact deep_bind (n := 1) (m := 1) (deep_masked ..) fun _ _ => deep_bind (m := 0) (deep_masked ..) fun _ _ => Deep.done trivial
theorem deep_keyTest (r : Row) (c : ℕ → Num S) (x : ℕ → S) (h : ∀ i, (c i).g = 22) : Deep Any (keyTest r c x) 6 := by
  unfold keyTest
  refine deep_bind (n := 1) (m := 5) (deep_tell ..) fun _ _ => ?_
  dsimp only
  refine deep_bind (n := 4) (m := 1) (deep_all (by omega) fun _ => deep_map (deep_rounds 4 _ ?_) fun _ _ => trivial) fun _ _ => deep_masked ..
  simp [Num.segments, h]
theorem deep_trits (n : ℕ) (a : ℕ → S) : Deep Any (trits n a) 2 := by
  unfold trits
  refine deep_bind (n := 1) (m := 1) (deep_times ..) fun _ _ => deep_bind (m := 0) (deep_tell ..) fun _ _ => ?_
  exact deep_bind (n := 0) (m := 0) (deep_need ..) fun _ _ => Deep.done trivial
attribute [local irreducible] trits in
theorem deep_making (r : Row) (kept e : ℕ → S) : Deep Short (keygenProgram r kept e) 13 := by
  unfold keygenProgram
  dsimp only
  refine deep_bind (n := max (2 + max 1 2) 7) (m := 6) (deep_par (deep_bind (deep_trits ..) fun _ _ =>
    deep_par (deep_masked ..) (deep_gram ..)) (deep_all (by omega) fun _ => ?_))
    fun x _ => ?_
  · refine deep_bind (n := 1) (m := 6) (deep_times ..) fun _ _ => ?_
    refine deep_bind (n := 5) (m := 1) (deep_less 22 _ _ Moulin.P le_rfl) fun _ _ => ?_
    exact deep_bind (m := 0) (deep_good ..) fun _ _ => Deep.done trivial
  · refine deep_bind (n := 0) (m := 6) (deep_need _) fun _ _ => ?_
    exact deep_bind (n := 6) (m := 0) (deep_keyTest _ _ _ fun _ => rfl) fun _ _ => Deep.done ⟨rfl, fun k h => if_neg (by omega), rfl⟩
end MoulinMajority.Adaptive.OnBytes.Linking.Core
