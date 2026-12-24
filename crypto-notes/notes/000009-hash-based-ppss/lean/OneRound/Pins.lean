import OneRound.Model
import Mathlib.Tactic

/-! Small cases that pin down the meaning of the definitions in Model.lean: what is counted and who receives what. -/

open scoped BigOperators Classical

namespace OneRound.Pins

variable {X : Type} {Y : X → Type}

/-! ### Counting queries -/

/-- Asks at `x` for `n` times, then returns `a`. -/
def asks {α : Type} (x : X) (a : α) : ℕ → Alg Y α
  | 0 => .ret a
  | n + 1 => .ask x fun _ => asks x a n

theorem asks_queries {α : Type} (x : X) [Nonempty (Y x)] (a : α) (n m : ℕ) :
    (asks (Y := Y) x a n).Queries m ↔ n ≤ m := by
  induction n generalizing m with
  | zero => simp [asks, Alg.Queries]
  | succ n ih => cases m <;> simp [asks, Alg.Queries, ih]

/-- The worst answer counts. -/
theorem worst_answer : ¬ (Alg.ask (Y := fun _ : Unit => Bool) () fun y => asks () () (if y then 1 else 0)).Queries 1 :=
  fun h => h true

/-- Each party asks a given number of times, and only if all its inputs are `true`. -/
noncomputable def busy (x : X) {Server : Type} (a b c : ℕ) (s : Server → ℕ) : Protocol Y Server Bool Unit where
  Pub := Bool
  State := Bool
  Msg := Bool
  Reply := Bool
  Mem := Bool
  Coins := Bool
  setup pw r := asks x ((), false, fun _ => false) (if pw ∧ r then a else 0)
  first pw pub r := asks x (fun _ => false, false) (if pw ∧ pub ∧ r then b else 0)
  serve k st m r := asks x false (if st ∧ m ∧ r then s k else 0)
  finish mem replies := asks x none (if mem ∧ ∀ k, replies k then c else 0)

/-- The queries of all parties add up, each on its worst input. -/
theorem busy_queries (x : X) [Nonempty (Y x)] {Server : Type} [Fintype Server] (a b c q : ℕ) (s : Server → ℕ) :
    (busy (Y := Y) x a b c s).Queries q ↔ a + b + c + ∑ k, s k ≤ q := by
  simp only [Protocol.Queries, busy, asks_queries]
  have le (p : Prop) (_ : Decidable p) (n : ℕ) : (if p then n else 0) ≤ n := by split_ifs <;> omega
  refine ⟨fun ⟨_, _, _, s', h, ha, hb, hc, hs⟩ => ?_, fun h => ⟨a, b, c, s, h, ?_, ?_, ?_, ?_⟩⟩
  · have : ∑ k, s k ≤ ∑ k, s' k := Finset.sum_le_sum fun k _ => by simpa using hs k true true true
    have := ha true true
    have := hb true true true
    have := hc true fun _ => true
    simp only [and_self, implies_true, ite_true] at *
    omega
  all_goals intros; exact le _ _ _

/-! ### Who receives what -/

/-- Each party returns all that it was given and the value of the oracle at `x`. The client ends with `out`. -/
noncomputable def echo (x : X) (Server D C : Type) [Fintype C] [Nonempty C]
    (out : D × C × C → (Server → Server × C × D × C × C × Y x) → Y x → Option (D × C × Y x)) :
    Protocol Y Server D (D × C × Y x) where
  Pub := C
  State := Server × C
  Msg := Server × D × C × C × Y x
  Reply := Server × C × D × C × C × Y x
  Mem := D × C × C
  Coins := C
  setup pw r := .ask x fun y => .ret ((pw, r, y), r, fun k => (k, r))
  first pw pub r := .ask x fun y => .ret (fun k => (k, pw, r, pub, y), pw, pub, r)
  serve k st m r := .ask x fun y => .ret (if st.1 = k ∧ m.1 = k then (k, st.2, m.2.1, m.2.2.1, r, y) else (k, r, m.2.1, r, r, y))
  finish mem replies := .ask x fun y => .ret (out mem replies y)

variable (x : X) {Server D C : Type} [Fintype Server] [Fintype C] [Nonempty C]
  (out : D × C × C → (Server → Server × C × D × C × C × Y x) → Y x → Option (D × C × Y x))
  (O : ∀ x, Y x) (rs rc : C) (r : Server → C)

omit [Fintype Server] in
/-- One oracle for all, separate coins for each party, and each server with its own state and message. -/
theorem echo_recovers (pw : D) : (echo x Server D C out).Recovers pw (O, rs, rc, r) ↔
    out (pw, rs, rc) (fun k => (k, rs, pw, rc, r k, O x)) (O x) = some (pw, rs, O x) := by
  simp [Protocol.Recovers, echo, Alg.run]

/-- Keeps its view, sends `pw'` and `c` to the honest servers and applies `test` to all that it has seen. -/
def spy (M : Finset Server) (pw' : D) (c : C)
    (test : (D × C × Y x) × C × (M → Server × C) × (M → Server × D × C × C × Y x) × Y x →
      (↥Mᶜ → Server × C × D × C × C × Y x) → Y x → Bool) : (echo x Server D C out).Adversary M where
  Mem := (D × C × Y x) × C × (M → Server × C) × (M → Server × D × C × C × Y x) × Y x
  send key pub st m := .ask x fun y => .ret (fun k => (k, pw', c, c, y), key, pub, st, m, y)
  guess mem replies := .ask x fun y => .ret (test mem replies y)

/-- The adversary sees the challenge, the states and messages of `M`, and the replies to its own messages. -/
theorem spy_accepts (M : Finset Server) (pw pw' : D) (c : C) (test) (real : Bool) (random : D × C × Y x) :
    (spy x out M pw' c test).Accepts real (pw, random, O, rs, rc, r) ↔
      test (if real then (pw, rs, O x) else random, rs, fun k => (k, rs), fun k => (k, pw, rc, rs, O x), O x)
        (fun k => (k, rs, pw', c, r k, O x)) (O x) = true := by
  simp [Protocol.Adversary.Accepts, spy, echo, Alg.run]

/-! ### The adversary's resources and advantage -/

/-- The key is always `true`, and the client sends each server its password. -/
def fixed (Y : X → Type) (Server : Type) : Protocol Y Server Bool Bool where
  Pub := Bool
  State := Bool
  Msg := Bool
  Reply := Bool
  Mem := Unit
  Coins := Unit
  setup _ _ := .ret (true, false, fun _ => false)
  first pw _ _ := .ret (fun _ => pw, ())
  serve _ _ _ _ := .ret false
  finish _ _ := .ret (some true)

/-- Outputs `bit` of what it gets. It asks `a` and then `b` times, and only if all its inputs are `true`. -/
noncomputable def tester (M : Finset Server) (a b : ℕ) (bit : Bool → Bool → (M → Bool) → (M → Bool) → Bool) :
    (fixed Y Server).Adversary M where
  Mem := Bool
  send key pub st m := asks x (fun _ => false, bit key pub st m)
    (if key = true ∧ pub = true ∧ (∀ k, st k = true) ∧ ∀ k, m k = true then a else 0)
  guess mem replies := asks x mem (if mem = true ∧ ∀ k, replies k = true then b else 0)

theorem tester_queries [Nonempty (Y x)] (M : Finset Server) (a b n : ℕ) (bit) :
    (tester (Y := Y) x M a b bit).Queries n ↔ a + b ≤ n := by
  simp only [Protocol.Adversary.Queries, tester, fixed, asks_queries]
  have le (p : Prop) (_ : Decidable p) (n : ℕ) : (if p then n else 0) ≤ n := by split_ifs <;> omega
  refine ⟨fun ⟨_, _, h, ha, hb⟩ => ?_, fun h => ⟨a, b, h, ?_, ?_⟩⟩
  · have := ha true true (fun _ => true) fun _ => true
    have := hb true fun _ => true
    simp only [and_self, implies_true, ite_true] at *
    omega
  all_goals intros; exact le _ _ _

theorem recoveries_blind (M : Finset Server) (b : ℕ) (bit : Bool → Bool → (M → Bool) → Bool) :
    (tester (Y := Y) x M 0 b fun key pub st _ => bit key pub st).recoveries = 0 :=
  ite_eq_left fun _ _ _ _ _ => by simp [tester]

/-- One challenge, public string and state on which the messages are read are enough. -/
theorem recoveries_reading (k : Server) : (tester (Y := Y) x {k} 0 0 fun key pub st m =>
    key && pub && st ⟨k, Finset.mem_singleton_self k⟩ && m ⟨k, Finset.mem_singleton_self k⟩).recoveries = 1 :=
  ite_eq_right fun h => by
    have := h true true (fun _ => true) (fun _ => true) fun _ => false
    simp only [tester, asks, ite_self, Alg.ret.injEq] at this
    exact Bool.noConfusion (congrArg (·.2) this)

/-- Telling the key from a random bit gives `1 / 2`, whichever of the two outputs stands for the key. -/
theorem advantage_half [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] (M : Finset Server) (flip : Bool) :
    (tester (Y := Y) x M 0 0 fun key _ _ _ => key != flip).advantage = 1 / 2 := by
  have accepts (real pw random w) : (tester (Y := Y) x M 0 0 fun key _ _ _ => key != flip).Accepts real (pw, random, w) ↔
      (if real then true else random) ≠ flip := by
    simp [Protocol.Adversary.Accepts, tester, fixed, asks, Alg.run]
  simp only [Protocol.Adversary.advantage, Pr, ← Finset.univ_product_univ, Finset.expect_product, accepts,
    Finset.expect_const Finset.univ_nonempty]
  cases flip <;> norm_num [Finset.expect_eq_sum_div_card]

end OneRound.Pins
