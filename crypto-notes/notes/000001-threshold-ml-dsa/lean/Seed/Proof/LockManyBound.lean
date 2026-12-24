import Seed.Proof.LockMany
/-! # The bound for many messages in the adversary's own counts of calls -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Many
open Classical Common Finset Seed.Keys Seed.Timelock Late
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) {Q : ℕ}
  {o : p.LockCall K Lb C → Bool}

/-- The marks that count neither names, keys nor tails, and count each of H(tag; ·) and H(mask; ·) at most c times. -/
structure Mark (o : p.LockCall K Lb C → Bool) (c : ℕ) : Prop where
  name : ∀ s v, o (.name s v) = false
  keys : ∀ s v, o (.keys s v) = false
  tail : ∀ s v, o (.game (.tail s v)) = false
  tag : ∀ x, (o (.seal (.tag x))).toNat ≤ c
  mask : ∀ x, (o (.seal (.mask x))).toNat ≤ c

variable {c : ℕ}
theorem ask_calls (x : p.LockCall K Lb C) {n : ℕ} (h : (o x).toNat ≤ n) : (askLock (Y := Y) x).Calls o n :=
  (Prog.Calls.call x).mono h
theorem askOn_calls (m : Mark o c) (g : S × V) (s : S) (v : V) (x : p.LockCall K Lb C) {n : ℕ} (h : (o x).toNat ≤ n) :
    (askOn (Y := Y) g s v x).Calls o n :=
  .ite (.bind_le (ask_calls (n := 0) _ (by simp [m.name])) (fun _ => ask_calls x h) (by omega)) (ask_calls x h)
theorem sealOn_calls (m : Mark o c) (g : S × V) (s : S) (v : V) (w : Word) (l : Lb) (M : Word) :
    (sealOn (p := p) (K := K) (Y := Y) k g s v w l M).Calls o (2 * c) := by
  refine .bind_le (askOn_calls (n := 0) m g s v _ (by simp [m.keys])) (fun r => ?_) (Nat.zero_add _).le
  split
  · exact .pure _ _
  · exact .bind_le (ask_calls _ (m.tag _)) (fun _ => .bind (ask_calls _ (m.mask _)) fun _ => .pure _ 0) (by omega)
theorem judge_calls (m : Mark o c) (z : (Fin 205 → Zp) → Word) (s : S) (v : V) (l : Lb) (b : Sent C) :
    (judge (p := p) (K := K) (Y := Y) k z s v l b).Calls o (2 * c) := by
  refine .bind_le (ask_calls (n := 0) _ (by simp [m.keys])) (fun r => .bind_le (ask_calls (n := 0) _ (by simp [m.tail]))
    (fun t => ?_) (Nat.zero_add _).le) (Nat.zero_add _).le
  split
  · exact .bind_le (ask_calls _ (m.mask _)) (fun _ => .bind (ask_calls _ (m.tag _)) fun _ => .pure _ 0) (by omega)
  · exact .pure _ _
theorem passOn_calls (γ : p.State K) (y : p.Call K) : (passOn (Y := Y) γ y).Calls o (o (.game y)).toNat := by
  cases y with
  | corrupt => exact .ite (ask_calls _ le_rfl) (.pure _ _)
  | vote => exact .ite (ask_calls _ le_rfl) (.pure _ _)
  | tail => exact .ite (ask_calls _ le_rfl) (.pure _ _)
  | _ => exact ask_calls _ le_rfl

/-- Each call of 𝒜 makes at most w x marked calls to the lock. -/
theorem one_calls (m : Mark o c) {w : p.ManyCall K Lb C → ℕ}
    (hg : ∀ y, (∀ s u z, y ≠ .hashSeed s u z) → (o (.game y)).toNat ≤ w (.game y))
    (hc : ∀ s v l M₀ M₁, 2 * c ≤ w (.challenge s v l M₀ M₁) ∧
      (o (.seal (.challenge l M₀ M₁))).toNat ≤ w (.challenge s v l M₀ M₁))
    (hv : ∀ s v l b, 2 * c ≤ w (.verdict s v l b) ∧ (o (.seal (.verdict l b))).toNat ≤ w (.verdict s v l b))
    (ht : ∀ x, c ≤ w (.tag x)) (hm : ∀ x, c ≤ w (.mask x))
    (hr : ∀ s v u, (o (.seal (.reject u))).toNat ≤ w (.reject s v u))
    (i : Fin Q) (g : S × V) (e : OwnDraws p Y Q) (x : p.ManyCall K Lb C) (σ : p.ManyState K Lb C) :
    (oneHost k keyed i g e x σ).Calls o (w x) := by
  cases x with
  | game y =>
    cases y with
    | testSeed => exact .pure _ _
    | testTail => exact .pure _ _
    | hashSeed => exact .pure _ _
    | _ => simp only [oneHost]; exact ((passOn_calls _ _).mono (hg _ (by intro _ _ _ e; cases e))).map
  | keys s v => exact (askOn_calls m g s v _ (by simp [m.keys])).map
  | name s v => exact .ite (ask_calls _ (by simp [m.name])).map (.pure _ _)
  | challenge s v l M₀ M₁ =>
    simp only [oneHost]
    split
    · exact Prog.Calls.map (.ite (ask_calls _ (hc ..).2) ((sealOn_calls k m ..).mono (hc ..).1))
    · exact .pure _ _
  | verdict s v l b =>
    exact Prog.Calls.map (.ite (.ite (askOn_calls m g s v _ (hv ..).2) ((judge_calls k m ..).mono (hv ..).1)) (.pure _ _))
  | tag x => exact (ask_calls _ ((m.tag x).trans (ht x))).map
  | mask x => exact (ask_calls _ ((m.mask x).trans (hm x))).map
  | reject s v u => exact Prog.Calls.map (.ite (ask_calls _ (hr ..)) (.pure _ _))

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb] [NeZero Q] [Nonempty (KeyedRow S keyed)]
theorem toOne_calls {o' : p.ManyCall K Lb C → Bool} {a n : ℕ} {𝒜 : p.ManyAdversary K Y Lb C} (hn : 𝒜.Calls o' n)
    (h : ∀ i g (e : OwnDraws p Y Q) x σ, (oneHost k keyed i g e x σ).Calls o (a * (o' x).toNat)) :
    (toOne k keyed Q 𝒜).Calls o (a * n) :=
  .sample_bind fun _ => .sample_bind fun _ => .bind_le (.serve (h _ _ _) hn _) (fun _ => .pure _ 0) le_rfl

theorem endToEnd (N R : ℕ) (ε : ℝ) : p.ManyEndToEnd K Y Lb k keyed Q N R ε := fun hp ht hR 𝒜 n h r hn hh hr => by
  have c1 := toOne_calls (Q := Q) (o := onGame (· matches .hashKey .. | .hashPad ..)) (a := 1) k keyed hn
    (one_calls (c := 0) k keyed ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      (fun y _ => by cases y <;> exact le_rfl) (fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
      (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ _ => le_rfl)
  have c2 := toOne_calls (Q := Q) (o := onGame (· matches .hashSeed ..)) (a := 0) k keyed hn
    (one_calls (c := 0) k keyed ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      (fun y hy => by cases y <;> first | exact absurd rfl (hy _ _ _) | exact Nat.zero_le _)
      (fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl) (fun _ => le_rfl)
      fun _ _ _ => le_rfl)
  have c3 := toOne_calls (Q := Q) (o := onTimelock (· matches .tag _ | .mask _ | .reject _ | .verdict ..)) (a := 2)
    k keyed hh (one_calls (c := 1) k keyed
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      (fun y _ => Nat.zero_le _) (fun _ _ _ _ _ => ⟨le_rfl, Nat.zero_le _⟩) (fun _ _ _ _ => ⟨le_rfl, one_le_two⟩)
      (fun _ => one_le_two) (fun _ => one_le_two) fun _ _ _ => one_le_two)
  have c4 := toOne_calls (Q := Q) (o := onTimelock (· matches .verdict ..)) (a := 1) k keyed hr
    (one_calls (c := 0) k keyed ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      (fun y _ => Nat.zero_le _) (fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ => ⟨Nat.zero_le _, le_rfl⟩)
      (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ _ => le_rfl)
  have hb := lock_bound k keyed hp ht (Timelock.hidden k) (toOne k keyed Q 𝒜) _ _ _ _ c1 c2 c3 c4
  intro ℬ
  rw [claim k keyed 𝒜, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul (by gcongr) (hb.trans_eq ?_) (abs_nonneg _) (by positivity)
  push_cast
  ring
end Seed.Setup.Many
