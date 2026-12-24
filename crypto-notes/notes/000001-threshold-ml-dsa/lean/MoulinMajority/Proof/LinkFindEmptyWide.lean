import MoulinMajority.Proof.FlowStageDefs
import MoulinMajority.Proof.LinkCoreDeep
open Moulin
noncomputable section
namespace MoulinMajority.Linking.Empty
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Linking.Core
variable {S α β : Type}

inductive Wide : Program S β → (ℕ → ℕ) → Prop
  | done {b w} : Wide (.done b) w
  | fail {w} : Wide .fail w
  | step {c k w} : c.length ≤ w 0 → (∀ r, Wide (k r) fun n => w (n + 1)) → Wide (.step c k) w
theorem Wide.mono {p : Program S β} {w w' : ℕ → ℕ} (h : Wide p w) (u : ∀ n, w n ≤ w' n) : Wide p w' := by
  induction h generalizing w' with
  | done => exact .done
  | fail => exact .fail
  | step a _ ih => exact .step (a.trans (u 0)) fun r => ih r fun n => u (n + 1)
theorem wide_bind {P : α → Prop} {p : Program S α} {f : α → Program S β} {n : ℕ} {w} (d : Deep P p n) (h : Wide p w)
    (h' : ∀ a, P a → Wide (f a) fun i => w (i + n)) : Wide (p >>= f) w := by
  show Wide (p.bind f) w
  induction d generalizing w with
  | done u => exact h' _ u
  | fail => exact .fail
  | step _ ih => cases h with | step a b => exact .step a fun r => ih r (b r) h'
theorem wide_pure (a : α) (w) : Wide (pure a : Program S α) w := .done
theorem wide_map {p : Program S α} {f : α → β} {w} (h : Wide p w) : Wide (f <$> p) w := by
  show Wide (p.bind _) w
  induction h with
  | done => exact .done
  | fail => exact .fail
  | step a _ ih => exact .step a ih
theorem wide_par {p : Program S α} {q : Program S β} {w w'} (h : Wide p w) (h' : Wide q w') : Wide (p.par q) fun n => w n + w' n := by
  induction h generalizing q w' with
  | done => rw [Program.par]; exact wide_map (h'.mono fun _ => Nat.le_add_left ..)
  | fail => cases q <;> exact .fail
  | step a b ih =>
    cases h' with
    | done => rw [Program.par]; exact wide_map ((Wide.step a b).mono fun _ => Nat.le_add_right ..)
    | fail => exact .fail
    | step a' b' => rw [Program.par]; exact .step (by rw [List.length_append]; exact Nat.add_le_add a a') fun r => ih _ (b' _)
theorem sum_range' (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
theorem wide_all [Zero α] {n : ℕ} {p : ℕ → Program S α} {w : ℕ → ℕ → ℕ} (h : ∀ i, Wide (p i) (w i)) :
    Wide (all n p) fun j => ∑ i ∈ range n, w i j := by
  have e (l : List ℕ) : Wide ((l.map p).foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])) fun j => (l.map (w · j)).sum := by
    induction l with
    | nil => exact .done
    | cons i l ih => exact wide_map (wide_par (h i) ih)
  exact wide_map ((e (List.range n)).mono fun j => (sum_range' (w · j) n).le)
def once (n j : ℕ) : ℕ := if j = 0 then n else 0
variable [AddCommGroup S] [Module Fp S] [One S]
omit [Module Fp S] [One S] in
theorem wide_claims (mask n) (p : Pairs S) (v) : Wide (openRelations mask n p v) (once n) := .step (by simp [once]) fun _ => .done
omit [Module Fp S] [One S] in
theorem wide_masked (b n) (p : Pairs S) (v) : Wide (maskedOpen b n p v) (once n) := wide_map (wide_claims ..)
omit [Module Fp S] [One S] in
theorem wide_tell (n) (p : Pairs S) (v) : Wide (reveal n p v) (once n) := wide_map (wide_claims ..)
omit [Module Fp S] [One S] in
theorem wide_round : ∀ l : List (S × S), Wide (mergeRound l) (once (l.length - 1))
  | [] => .done
  | [_] => .done
  | x :: y :: l => by
    rw [mergeRound]
    refine wide_map ((wide_par (wide_masked ..) (wide_round l)).mono fun n => ?_)
    cases l <;> simp only [once] <;> split_ifs <;> simp_all <;> omega
def halves : ℕ → ℕ → ℕ → ℕ | _, 0, _ => 0 | m, n + 1, j => if j = 0 then m - 1 else halves ((m + 1) / 2) n (j - 1)
omit [Module Fp S] [One S] in
theorem wide_rounds : ∀ (n : ℕ) (l : List (S × S)), 2 ^ n < 2 * l.length → Wide (mergeRounds n l) (halves l.length n)
  | 0, _, _ => .done
  | n + 1, l, h => by
    have u := deep_round l
    rw [if_neg (by have := Nat.one_le_two_pow (n := n); omega)] at u
    rw [mergeRounds]
    refine wide_bind u ((wide_round l).mono fun j => by simp only [once, halves]; split_ifs <;> simp) fun l' e => ?_
    cases n with
    | zero => exact .done
    | succ n => exact (wide_rounds _ l' (by rw [e]; omega)).mono fun j => by rw [e]; simp [halves]
theorem wide_less (g : ℕ) (b p : ℕ → S) (k : ℕ) (h : 22 ≤ g) : Wide (Num.less ⟨g, b, p⟩ k) (halves g 5) :=
  wide_map ((wide_rounds 5 _ (by simp [Num.segments]; omega)).mono fun j => by simp [Num.segments])
theorem wide_hot (x : Num S) : Wide x.oneHot fun j => if j = 0 then 12 else if j = 1 then 105 else 0 := by
  have j (stage) (m : ℕ → S) (n) (e : (stage.flatMap fun s : ℕ × ℕ => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
      ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)).length = n) : Wide (monomials stage m) (once n) :=
    wide_bind (deep_times ..) (e ▸ wide_masked ..) fun _ _ => .done
  refine wide_bind (deep_bind (deep_join ..) fun _ _ => deep_join ..) (wide_bind (deep_join ..)
    ((j _ _ 12 (by decide +kernel)).mono fun n => ?_) fun _ _ => (j _ _ 105 (by decide +kernel)).mono fun n => ?_) fun _ _ => .done
  all_goals simp only [once]; split_ifs <;> simp_all
theorem sum_tests (K a b : ℕ) : ∑ n ∈ range (15 * K), (if n % 15 < 13 then a else b) = K * (13 * a + 2 * b) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Nat.mul_add_mod, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num; ring
def sizes (j : ℕ) : ℕ := [3136, 3168, 629, 75, 30, 15, 244].getD j 0
theorem wide_coins {K : ℕ} (h : K ≠ 0) (b : ℕ → ℕ → S) : Wide (noiseAndMasks K b) fun j => K * [320, 352, 373, 75, 30, 15, 244].getD j 0 := by
  unfold noiseAndMasks
  refine wide_bind (n := 1) (deep_all h fun _ => deep_times ..) ((wide_all fun _ => wide_masked ..).mono fun j => ?_) fun p _ => ?_
  · rcases j with _ | j <;> simp [once]
  dsimp only
  refine wide_bind (n := max 5 2) (deep_par (deep_all (by omega) fun n => ?_) (deep_all (by omega) fun _ => deep_hot _))
    ((wide_par (wide_all (w := fun n j => if n % 15 < 13 then halves 23 5 j else halves 22 5 j) fun n => ?_) (wide_all fun _ => wide_hot _)).mono
      fun j => ?_) fun x _ => ?_
  · split_ifs <;> exact deep_less _ _ _ _ (by simp)
  · by_cases c : n % 15 < 13
    · simp only [if_pos c]; exact wide_less 23 _ _ _ (by decide)
    · simp only [if_neg c]; exact wide_less 22 _ _ _ le_rfl
  · rw [sum_tests]
    have e (m) : halves m 5 j = [m - 1, (m + 1) / 2 - 1, ((m + 1) / 2 + 1) / 2 - 1, (((m + 1) / 2 + 1) / 2 + 1) / 2 - 1,
        ((((m + 1) / 2 + 1) / 2 + 1) / 2 + 1) / 2 - 1].getD j 0 := by rcases j with _ | _ | _ | _ | _ | j <;> rfl
    rw [e, e, Finset.sum_const, card_range, smul_eq_mul]
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceSub, if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_eq_right, Nat.reduceEqDiff, Nat.zero_add] <;> omega
  · refine wide_bind (n := max 1 1) (deep_par (deep_good ..) (deep_all (by omega) fun _ => deep_masked ..))
      ((wide_par (wide_bind (deep_tell ..) (wide_tell ..) fun _ _ => wide_bind (deep_need _) (by unfold need; split_ifs; exacts [.done, .fail])
        fun _ _ => .done) (wide_all fun _ => wide_masked ..)).mono fun j => ?_) fun _ _ => .done
    rcases j with _ | j <;> simp [once]; omega
theorem wide_batching (r : Row) (kept e : ℕ → S) {K : ℕ} (h : 4 ≤ K) (live : ℕ → ℕ) : Wide (batchProgram r kept e K live) fun j => sizes j * K := by
  have d1 : Deep Any (all (K / 4) fun b => nonceBlock (after (247808 * b) e) fun g => after (2816 * live (4 * b + g / 2816)) kept (g % 2816)) 2 :=
    deep_all (by omega) fun _ => deep_bind (n := 1) (m := 1) (deep_times ..) fun _ _ => deep_tell ..
  refine wide_bind (n := max 3 7) (deep_par (deep_bind (n := 2) (m := 1) (Q := Any) d1 fun _ _ =>
      deep_bind (n := 1) (m := 0) (deep_all (by omega) fun _ => deep_masked ..) fun _ _ => Deep.done trivial) (deep_coins (by omega) _))
    ((wide_par (w := fun j => K * [2816, 2816, 256].getD j 0) (wide_bind d1 ((wide_all (w := fun _ j => if j < 2 then 11264 else 0) fun _ =>
      wide_bind (deep_times ..) ((wide_masked ..).mono fun j => ?_) fun _ _ => (wide_tell ..).mono fun j => ?_).mono fun j => ?_) fun _ _ =>
      wide_bind (n := 1) (deep_all (by omega) fun _ => deep_masked ..) ((wide_all fun _ => wide_masked ..).mono fun j => ?_) fun _ _ => wide_pure _ _)
      (wide_coins (by omega) _)).mono fun j => ?_) fun ⟨⟨_, _, _⟩, _⟩ _ => .done
  · simp only [once]; split_ifs <;> omega
  · simp only [once]; split_ifs <;> omega
  · rcases j with _ | _ | j <;> simp <;> omega
  · rcases j with _ | j <;> simp [once]
  · rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [sizes] <;> omega
theorem reach_wide {G : Setup} {Q : β → Prop} {p : Program Affine β} {n : ℕ} (d : Deep Q p n) : ∀ {w cur seen} {γ : List (Got G)} {c cur' s},
    Wide p w → reach p cur seen γ = some (.inr (c, cur', s)) → c.length ≤ w γ.length ∧ γ.length < n := by
  induction d with
  | done u => intro _ _ _ _ _ _ _ _ e; cases e
  | fail => intro _ _ _ _ _ _ _ _ e; cases e
  | step _ ih =>
    intro w _ _ γ _ _ _ h e
    rcases γ with _ | ⟨x, γ⟩
    · cases e; cases h; exact ⟨‹_›, Nat.succ_pos _⟩
    · cases h with | step _ b =>
      have := ih _ (b _) e
      exact ⟨this.1, Nat.succ_lt_succ this.2⟩
end MoulinMajority.Linking.Empty
