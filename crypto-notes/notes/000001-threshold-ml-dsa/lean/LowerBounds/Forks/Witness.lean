import LowerBounds.Forks.Main
import Common.Tools.Ring
/-! # Witnesses for the two bounds under a fork

At `N = 3f + 1` an echo by `2f + 1` parties is safe for any number of nonces, blocks and splits, and so is a sharing of
zero of degree `2f` for each block. Nonce and key at degree `2f` with neither are safe for one nonce and two blocks, and
lose the key to a third block or a second split. One statement fewer is not safe, and neither is degree `2f` over a key
of degree `f`. Between the two halves of the price, gates above `N + f` can still lose the key. A toy signer whose key is split among
three parties, and whose nonce lies in files, loses its key to a clone in each world in which neither response is
withheld. A signer whose nonce dies with the process keeps its key against each schedule that is fixed beforehand. -/
noncomputable section
namespace LowerBounds.Forks.Witness
open Finset

section Price
open Price Polynomial
variable {P F : Type} [Fintype P] [DecidableEq P] [Field F] {C : Finset P} {f : ℕ} {x : P → F}
  (h0 : ∀ p, x p ≠ 0) (hN : Fintype.card P = 3 * f + 1) (hC : #C = f)
include h0 hN hC

/-- Degree `f` with statements of `2f + 1` parties is safe at `N = 3f + 1`. -/
theorem echo_safe {I B : Type} [DecidableEq B] [Nonempty B] (r : I → Run B C) :
    Hides r ⟨f, f, fun _ => 0, fun _ => 2 * f + 1⟩ x :=
  (priceMany P F I B _ C x r h0).1 hC.le le_rfl fun _ _ _ => by simp only [gate, hN, hC]; omega

/-- Degree `f` with a sharing of zero of degree `2f` for each block is safe at `N = 3f + 1`. -/
theorem zero_safe {I B : Type} [DecidableEq B] [Nonempty B] (r : I → Run B C) :
    Hides r ⟨f, f, fun _ => 2 * f, fun _ => 1⟩ x :=
  (priceMany P F I B _ C x r h0).1 hC.le le_rfl fun _ _ _ => by simp only [gate, hN, hC]; omega

variable (hx : Function.Injective x) {c : Unit → Bool → F} (hc : c () false ≠ c () true)
include hx

/-- Nonce and key at degree `2f` with no statement of another party are safe for one nonce and two blocks. -/
theorem degree_safe (r : Unit → Run Bool C) : Hides r ⟨2 * f, 2 * f, fun _ => 0, fun _ => 1⟩ x :=
  (price P F _ C x hx h0).2 (by simp only [hC]; omega) le_rfl (by simp only [gate, hN, hC]; omega) r

include hc

/-- Control: degree `f` with statements of `2f` parties is not safe at `N = 3f + 1`. -/
theorem one_less_unsafe (hf : 1 ≤ f) : ∃ r : Unit → Run Bool C, Fixes r ⟨f, f, fun _ => 0, fun _ => 2 * f⟩ x c := by
  by_contra h
  have := ((price P F _ C x hx h0).1 c hc (not_exists.1 h)).1
  simp only [gate, Rule.d, hN, hC] at this; omega

/-- Control: a nonce of degree `2f` over a key of degree `f`, with no echo, is not safe at `N = 3f + 1`. -/
theorem low_key_unsafe (hf : 1 ≤ f) : ∃ r : Unit → Run Bool C, Fixes r ⟨2 * f, f, fun _ => 0, fun _ => 1⟩ x c := by
  by_contra h
  have := ((price P F _ C x hx h0).1 c hc (not_exists.1 h)).2 false
  simp only [gate, Rule.d, Rule.diff, hN, hC] at this; omega

omit hx h0 hc hN hC

/-- At 25 parties with 8 corrupt, 17 statements are safe and 16 are not. -/
theorem at_25 : ∃ C : Finset (Fin 25), #C = 8 ∧
    (∀ r : Unit → Run Bool C, Hides r ⟨8, 8, fun _ => 0, fun _ => 17⟩ fun p => (p.val + 1 : ℚ)) ∧
    ∃ r : Unit → Run Bool C,
      Fixes r ⟨8, 8, fun _ => 0, fun _ => 16⟩ (fun p => (p.val + 1 : ℚ)) fun _ b => if b then 1 else 0 :=
  have hx : Function.Injective fun p : Fin 25 => (p.val + 1 : ℚ) := fun p q h => Fin.ext (by simpa using h)
  ⟨{0, 1, 2, 3, 4, 5, 6, 7}, by decide, echo_safe (f := 8) (fun p => by positivity) (by simp) (by decide),
    one_less_unsafe (f := 8) (fun p => by positivity) (by simp) (by decide) hx (by simp) (by norm_num)⟩

theorem no_zero {I B : Type} {y e : ℕ} {m : B → ℕ} (s : Shares ℚ I ⟨y, e, fun _ => 0, m⟩) (i b a) :
    (s.O i b).eval a = 0 := by
  have h1 := s.zero i b
  rw [eq_C_of_natDegree_le_zero (s.degO i b)] at h1 ⊢
  simpa using h1

theorem evalY {I B : Type} {R : Rule B} (s : Shares ℚ I R) (i a) :
    (s.Y i).eval a = ∑ k ∈ range (R.y + 1), (s.Y i).coeff k * a ^ k := eval_eq_sum_range' (Nat.lt_succ_of_le (s.degY i)) a

theorem evalS {I B : Type} {R : Rule B} (s : Shares ℚ I R) (a) :
    s.S.eval a = ∑ k ∈ range (R.e + 1), s.S.coeff k * a ^ k := eval_eq_sum_range' (Nat.lt_succ_of_le s.degS) a

/-- Between the two halves, gates above `N + f` can still lose the key. Six parties have the places 1 to 6, those at 4 and 5 are corrupt,
the nonce has degree 4 and the key degree 3. The gates 5 and 4 add up to more than `N + f = 8`, yet the points at 1 and
6 on one block and at 2 and 3 on the other fix the key, since `1 * 6 = 2 * 3`. -/
theorem between : ∃ r : Unit → Run Bool ({3, 4} : Finset (Fin 6)),
    Fixes r ⟨4, 3, fun _ => 0, fun _ => 1⟩ (fun p => (p.val + 1 : ℚ)) fun _ b => if b then 1 else 0 := by
  refine ⟨fun _ => ⟨fun p => some (p = 1 ∨ p = 2), fun _ => ∅, by simp⟩, fun s s' h => ?_⟩
  have a := h.1 3 (by decide)
  have b := h.1 4 (by decide)
  have e0 := h.2 () false 0 (by simp [Run.senders])
  have e5 := h.2 () false 5 (by simp [Run.senders])
  have e1 := h.2 () true 1 (by simp [Run.senders])
  have e2 := h.2 () true 2 (by simp [Run.senders])
  simp only [Shares.point, no_zero, evalY, evalS, sum_range_succ, sum_range_zero] at a b e0 e5 e1 e2 ⊢
  norm_num at a b e0 e5 e1 e2 ⊢
  linarith [a.1, a.2 (), b.1, b.2 ()]

/-- Control: at four parties, nonce and key at degree 2 with no echo lose the key to three blocks and two nonces. -/
theorem three_blocks : ∃ r : Bool → Run (Fin 3) ({3} : Finset (Fin 4)),
    Fixes r ⟨2, 2, fun _ => 0, fun _ => 1⟩ (fun p => (p.val + 1 : ℚ)) fun i b => if i then b.val ^ 2 else b.val := by
  refine ⟨fun _ => ⟨fun p => some (![0, 1, 2, 0] p), fun _ => ∅, by simp⟩, fun s s' h => ?_⟩
  have a := h.1 3 (by decide)
  have e0 := fun i => h.2 i 0 0 (by simp [Run.senders])
  have e1 := fun i => h.2 i 1 1 (by simp [Run.senders])
  have e2 := fun i => h.2 i 2 2 (by simp [Run.senders])
  simp only [Shares.point, no_zero, evalY, evalS, sum_range_succ, sum_range_zero] at a e0 e1 e2 ⊢
  norm_num at a e0 e1 e2 ⊢
  linarith [a.1, a.2.1, a.2.2, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]

/-- Control: so they do to two blocks and two nonces, if the parties are split in two ways. -/
theorem second_split : ∃ r : Bool → Run Bool ({3} : Finset (Fin 4)),
    Fixes r ⟨2, 2, fun _ => 0, fun _ => 1⟩ (fun p => (p.val + 1 : ℚ)) fun _ b => if b then 1 else 0 := by
  refine ⟨fun i => ⟨fun p => some (p = if i then 1 else 0), fun _ => ∅, by simp⟩, fun s s' h => ?_⟩
  have a := h.1 3 (by decide)
  have e0 := h.2 false true 0 (by simp [Run.senders])
  have e1 := h.2 false false 1 (by simp [Run.senders])
  have e2 := h.2 false false 2 (by simp [Run.senders])
  have e3 := h.2 true false 0 (by simp [Run.senders])
  have e4 := h.2 true true 1 (by simp [Run.senders])
  have e5 := h.2 true false 2 (by simp [Run.senders])
  simp only [Shares.point, no_zero, evalY, evalS, sum_range_succ, sum_range_zero] at a e0 e1 e2 e3 e4 e5 ⊢
  norm_num at a e0 e1 e2 e3 e4 e5 ⊢
  linarith [a.1, a.2.1, a.2.2]

end Price

section Clone
open Clone Common

/-- A process holds a piece of the nonce, a piece of the key and the verdicts of the signer's tests. It publishes its
piece of the response to the challenge of its branch, unless that response fails, and forgets all. A start from files
regains its state. -/
abbrev toy (n : ℕ) (ch : Bool → Fin 256 → ℤ) : Design (Fin 4) where
  State := Option (Vec n Fq × Vec n ℤ × (Bool → Bool))
  Files := Option (Vec n Fq × Vec n ℤ × (Bool → Bool))
  Msg := Bool × Vec n Fq
  Chain := Bool
  Coin := Unit
  step _ s _ b _ _ := (none, (s.toList.filter fun x => x.2.2 b).map fun x => (none, b, x.1 + scale (ch b) (modq x.2.1)))
  files := id
  boot _ s := s
  branch := id

/-- Three pieces of the nonce and of a short key, and the verdicts. -/
abbrev Pieces (n : ℕ) :=
  {ω : (Fin 3 → Vec n Fq) × (Fin 3 → Vec n ℤ) × (Bool → Bool) // size (ω.2.1 0 + ω.2.1 1 + ω.2.1 2) ≤ 42757}

/-- Parties 0 and 1 hold the first two pieces, and parties 2 and 3 both hold the third. -/
def world (n : ℕ) (ch : Bool → Fin 256 → ℤ) : World (toy n ch) (Pieces n) Unit n where
  key ω := ω.1.2.1 0 + ω.1.2.1 1 + ω.1.2.1 2
  start ω p := some (ω.1.1 (![0, 1, 2, 2] p), ω.1.2.1 (![0, 1, 2, 2] p), ω.1.2.2)
  tape _ _ _ := ()
  index _ := ()
  nonce ω := ω.1.1 0 + ω.1.1 1 + ω.1.1 2
  challenge _ := ch
  schedule _ S b :=
    [⟨0, fun _ => true, b, 0⟩, ⟨1, fun _ => true, b, 0⟩, ⟨if 2 ∈ S then 2 else 3, fun _ => true, b, 0⟩]
  read
    | [m, m', m''] => [((), ch m.2.2.1, m.2.2.2 + m'.2.2.2 + m''.2.2.2)]
    | _ => []
  short v := by split <;> simp

set_option maxHeartbeats 800000 in
/-- An ordinary run of three parties spends the nonce exactly if the response passes, also with party 0 restarted. -/
theorem toy_spends (n : ℕ) (ch) (S) (ω : Pieces n) (b : Bool) :
    (world n ch).Spends {1} 0 S ω b ↔ ω.1.2.2 b = true := by
  by_cases hS : 2 ∈ S <;> cases b <;> cases h : ω.1.2.2 _ <;>
    simp [World.Spends, world, run, act, single, view, h, hS, scale_add, modq_add] <;> abel

/-- The corrupt party's state does not fix the key, and the clone finds it whenever both responses pass. -/
theorem toy_loses (ch : Bool → Fin 256 → ℤ) (h : ch false ≠ ch true) (h' : ∀ b, ∑ k, |ch b k| ≤ 49) :
    (∃ ω ω', (world 1 ch).start ω 1 = (world 1 ch).start ω' 1 ∧ (world 1 ch).key ω ≠ (world 1 ch).key ω') ∧
    ∀ ω : Pieces 1, ω.1.2.2 false → ω.1.2.2 true → (world 1 ch).Finds {1} 0 {0, 1, 2} {0, 1, 3} ω := by
  refine ⟨⟨⟨(0, 0, id), by simp [size]⟩, ⟨(0, ![1, 0, 0], id), by simp [size]⟩, by simp [world], by simp [world]⟩,
    fun ω h0 h1 => cloneKey _ _ _ _ _ (world 1 ch) {1} 0 {0, 1, 2} {0, 1, 3} ω (fun p => by fin_cases p <;> simp)
      (by simp [world, Within]) (by simp [world, Within]) ⟨h, h', ω.2⟩ ((toy_spends ..).2 h0) ((toy_spends ..).2 h1)⟩

open MeasureTheory in
/-- The toy meets the premise of `Rejoin` at `C = {1}`, `j = 0`, `k = 1` and `δ = 0`, in a world in which both responses pass. -/
theorem toy_rejoins (n : ℕ) (ch : Bool → Fin 256 → ℤ) (ω₀ : Pieces n) (h : ∀ b, ω₀.1.2.2 b = true) :
    letI : MeasurableSpace (Pieces n) := ⊤
    ∀ S : Finset (Fin 4), insert 0 {1} ⊆ S → Fintype.card (Fin 4) ≤ #S + 1 → ∀ b,
      (∀ ω, Within S b 0 ((world n ch).schedule ω S b)) ∧ Measure.dirac ω₀ {ω | ¬ (world n ch).Spends {1} 0 S ω b} ≤ 0 := by
  let _ : MeasurableSpace (Pieces n) := ⊤
  intro S hS hc b
  refine ⟨fun ω => ?_, ?_⟩
  · have h0 : (0 : Fin 4) ∈ S := hS (by simp)
    have h1 : (1 : Fin 4) ∈ S := hS (by simp)
    have h23 : (2 : Fin 4) ∉ S → (3 : Fin 4) ∈ S := by
      revert S; decide
    by_cases h2 : (2 : Fin 4) ∈ S <;> simp [world, Within, h0, h1, h2, h23]
  · rw [Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]
    simp [Set.indicator, toy_spends, h b]

/-- The response to the challenge `b` for the key `ω.1` and the nonce `ω.2`. -/
def response (ω : ZMod 3 × ZMod 3) (b : Bool) : Bool × ZMod 3 := (b, ω.2 + if b then ω.1 else 0)

/-- A process that holds a key and a nonce publishes one response and forgets both. A start from files regains nothing. -/
abbrev small : Design (Fin 4) where
  State := Option (ZMod 3 × ZMod 3)
  Files := Unit
  Msg := Bool × ZMod 3
  Chain := Bool
  Coin := Unit
  step _ s _ b _ _ := (none, s.toList.map fun ω => (none, response ω b))
  files _ := ()
  boot _ _ := none
  branch := id

theorem dead (es : List (Event small (Fin 4 × Bool))) (tape : ℕ → Unit) (c : Cfg small (Fin 4 × Bool))
    (h : ∀ x, c.state x = none) : (run Prod.fst es tape c).log = c.log := by
  induction es generalizing tape c with
  | nil => rfl
  | cons e es ih =>
    rw [run, ih]
    · simp [act, h]
    · intro x; simp [act, Function.update_apply, h]

theorem one_response (es : List (Event small (Fin 4 × Bool))) : ∃ o : Option Bool, ∀ ω tape
    (c : Cfg small (Fin 4 × Bool)), (∀ x, c.state x = if x = (0, false) then some ω else none) →
      (run Prod.fst es tape c).log = c.log ++ o.toList.map fun b => (0, none, response ω b) := by
  induction es with
  | nil => exact ⟨none, fun _ _ _ _ => by simp [run]⟩
  | cons e es ih =>
    by_cases he : e.who = (0, false)
    · refine ⟨some e.chain, fun ω tape c h => ?_⟩
      rw [run, dead]
      · simp [act, h, he]
      · intro x; simp only [act, Function.update_apply, h, he]; split_ifs <;> rfl
    · obtain ⟨o, ho⟩ := ih
      refine ⟨o, fun ω tape c h => ?_⟩
      rw [run, ho ω]
      · simp [act, h, he]
      · intro x; simp only [act, Function.update_apply, h]; split_ifs <;> simp_all

/-- Control: if the nonce dies with the process of party 0, no schedule that is fixed before the world and no way to read
the log gives the key in every world. -/
theorem toy_keeps (es : List (Event small (Fin 4 × Bool))) (r : Log small → ZMod 3) :
    ¬ ∀ ω, r (run Prod.fst es (fun _ => ()) (doubled (fun p => if p = 0 then some ω else none) 0)).log = ω.1 := by
  obtain ⟨o, ho⟩ := one_response es
  intro h
  have all : ∀ ω : ZMod 3 × ZMod 3, r (o.toList.map fun b => (0, none, response ω b)) = ω.1 := fun ω => by
    have h1 := h ω
    rw [ho ω _ _ fun x => by
      obtain ⟨p, b⟩ := x
      cases b <;> by_cases hp : p = 0 <;> simp [doubled, hp]] at h1
    exact h1
  have key : ∀ ω ω' : ZMod 3 × ZMod 3, (∀ b ∈ o, response ω b = response ω' b) → ω.1 = ω'.1 := fun ω ω' e => by
    rw [← all ω, ← all ω', List.map_congr_left fun b hb => by rw [e b (by simpa using hb)]]
  rcases o with _ | _ | _
  · exact absurd (key (0, 0) (1, 0) (by simp)) (by decide)
  · exact absurd (key (0, 0) (1, 0) (by simp [response])) (by decide)
  · exact absurd (key (0, 1) (1, 0) (by simp [response])) (by decide)

end Clone

end LowerBounds.Forks.Witness
