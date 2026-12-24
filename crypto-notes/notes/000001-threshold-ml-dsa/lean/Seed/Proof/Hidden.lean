import Seed.Proof.HiddenShift
import Seed.Proof.HiddenGuess
/-! # Tested seeds and tails stay hidden -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Hide
open Classical Finset Common
open scoped ENNReal
variable {F S U V P K Y α : Type} [Field F] {p : Setup F S U V P}

/-- The draws with another table of H(seed; ·) and other fresh values. -/
def redo (z : More p K Y) (a : S → U → p.Head → Y) (b : S → U → Y) (c : S → (v : V) → p.Tail v) : More p K Y :=
  { z with ω := { z.ω with seed := a, freshSeed := b, freshTail := c } }
section Redo
variable (z : More p K Y) (a : S → U → p.Head → Y) (b : S → U → Y) (c : S → (v : V) → p.Tail v) (σ : p.State K)
theorem rows_redo : SameRows (patch z) (patch (redo z a b c)) := ⟨fun _ _ _ _ => rfl, rfl, rfl⟩
theorem value_redo : value σ (redo z a b c) = value σ z := by
  funext s v; simp only [value, (rows_redo z a b c).point]
theorem shift_redo (C : S → Finset F) (ζ : Amounts p) : shift σ C ζ (redo z a b c) = redo (shift σ C ζ z) a b c := by
  have : coinAt σ (redo z a b c) = coinAt σ z := by funext s; simp only [coinAt, (rows_redo z a b c).coin]
  simp only [shift, rowAmount, amount, unit, this]
  rfl
theorem answer_redo (real : Bool) {x : p.Call K} (hx : Plain x) : answer real (redo z a b c) σ x = answer real z σ x := by
  have r := rows_redo z a b c
  cases x with
  | inspect s h => simp only [answer, reply, r.honest, r.coef, r.part]
  | deal s D => simp only [answer, reply, r.trueFile]
  | fix s X => simp only [answer, reply, r.coin, r.column, r.dealt, r.check]
  | hashKey => rfl
  | hashPad => rfl
  | corrupt => rfl
  | secret => rfl
  | erase => rfl
  | vote => rfl
  | _ => exact hx.elim
end Redo

variable (σ : p.State K) (z : More p K Y)
/-- The shift that takes each tested tail to its fresh value. -/
def toFresh : Amounts p := fun s v => if (s, v) ∈ σ.tailTests then (0, z.ω.freshTail s v - (value σ z s v).2) else 0
/-- The map that trades true and fresh values at the tests of σ. -/
def trade : More p K Y := redo (shift σ σ.exposedTail (toFresh σ z) z)
  (fun s u y => if (s, u) ∈ σ.seedTests ∧ y = (value σ z s (p.row u)).1 then z.ω.freshSeed s u else z.ω.seed s u y)
  (fun s u => if (s, u) ∈ σ.seedTests then z.ω.seed s u (value σ z s (p.row u)).1 else z.ω.freshSeed s u)
  (fun s v => if (s, v) ∈ σ.tailTests then (value σ z s v).2 else z.ω.freshTail s v)

variable {σ} (h0 : ∀ s, 0 ∉ p.committee s) (xs : List (p.Call K))
include h0
theorem fit_tail : Fit (after xs) (after xs).exposedTail (toFresh (after xs) z) :=
  ⟨h0, inv xs, fun s v hv => (safe xs).2 (s, v) (by_contra fun a => hv (if_neg a)), (inv xs).wipes.sub,
    fun _ _ hh => .inl hh⟩
theorem value_trade (s : S) (v : V) :
    value (after xs) (trade (after xs) z) s v = value (after xs) z s v + toFresh (after xs) z s v := by
  rw [trade, value_redo]
  by_cases hD : (after xs).deal s = none
  · have : (s, v) ∉ (after xs).tailTests := fun a => (inv xs).tails _ a hD
    simp [value, hD, toFresh, this]
  · exact (fit_tail z h0 xs).value z hD v
theorem head_trade (s : S) (v : V) : (value (after xs) (trade (after xs) z) s v).1 = (value (after xs) z s v).1 := by
  rw [value_trade z h0]; unfold toFresh; split_ifs <;> simp

theorem trade_trade : trade (after xs) (trade (after xs) z) = z := by
  have e : toFresh (after xs) z + toFresh (after xs) (trade (after xs) z) = 0 := by
    funext s v
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [toFresh.eq_def _ (trade _ z)]
    simp only [value_trade z h0]
    by_cases ht : (s, v) ∈ (after xs).tailTests <;> simp [toFresh, trade, redo, ht]
  rw [trade]
  simp only [head_trade z h0]
  simp only [value_trade z h0]
  rw [trade.eq_def _ z, shift_redo, ← trade.eq_def, shift_shift, e, shift_zero]
  simp only [trade, redo]
  congr 2
  · funext s u y
    split_ifs with a b
    · rw [a.2]
    · exact absurd a.1 b
    · rfl
  · funext s u
    split_ifs <;> simp_all
  · funext s v
    split_ifs with a <;> simp [toFresh, a]

omit h0 in
/-- No call of H(seed; ·) holds the head of P_v(0) for a tested view. -/
def NoHead : Prop := ∀ s u y, .hashSeed s u y ∈ xs → (s, u) ∈ (after xs).seedTests →
  y ≠ (value (after xs) z s (p.row u)).1

theorem ideal_trade (hz : NoHead z xs) {x : p.Call K} {ys : List (p.Call K)} (hs : x :: ys <:+ xs) :
    ideal true (trade (after xs) z) ys x = ideal false z ys x := by
  have g := grows hs
  have pt : ∀ s D v (w : More p K Y), (after (x :: ys)).deal s = some D →
      point (patch w) s D v 0 = value (after xs) w s v := fun s D v w hD => by simp [value, g.deal s D hD]
  by_cases hx : Plain x
  · exact (answer_redo _ _ _ _ _ _ hx).trans ((fit_tail z h0 xs).answer z g true false hx)
  cases x with
  | hashSeed s u y => exact if_neg fun a => hz s u y (hs.subset List.mem_cons_self) a.1 a.2
  | tail s v =>
    simp only [ideal, answer, reply]
    refine Option.bind_congr fun D hD => ?_
    split_ifs with ht
    · rw [pt s D v _ hD, pt s D v _ hD, value_trade z h0, toFresh, if_neg ((inv xs).apart _ (g.tails ht)), add_zero]
    · rfl
  | testSeed s u =>
    simp only [ideal, answer, reply]
    refine Option.bind_congr fun D hD => ?_
    by_cases ht : (s, u) ∈ (after (.testSeed s u :: ys)).seedTests
    · simp only [if_pos ht, if_true, pt s D _ _ hD, head_trade z h0]
      exact congrArg some (if_pos ⟨g.seedTests ht, rfl⟩)
    · simp only [if_neg ht]
  | testTail s v =>
    simp only [ideal, answer, reply]
    refine Option.bind_congr fun D hD => ?_
    by_cases ht : (s, v) ∈ (after (.testTail s v :: ys)).tailTests
    · simp only [if_pos ht, if_true, pt s D _ _ hD, value_trade z h0]
      simp [toFresh, g.tailTests ht, patch]
    · simp only [if_neg ht]
  | _ => exact (hx trivial).elim

omit h0 in
def Good : Prop := NoEarly z xs ∧ NoHead z xs

theorem follows_true : Tree.Follows (fun z : More p K Y => rep true z.ω) (ideal false) Good := fun xs =>
  ⟨swap ∘ trade (after xs), swap_injective.comp (Function.LeftInverse.injective fun z => trade_trade z h0 xs),
    fun z hz _ _ hs => (rep_swap true (trade (after xs) z) (fun x ys a b => hz.1 x ys a (by cases x <;> exact b)) hs).trans
      (ideal_trade z h0 xs hz.2 hs)⟩
omit h0 in
theorem follows_false : Tree.Follows (fun z : More p K Y => rep false z.ω) (ideal false) Good := fun _ =>
  ⟨swap, swap_injective, fun z hz _ _ hs => rep_swap false z hz.1 hs⟩

/-! ## The head of a tested row is uniform -/
omit h0 in
def headAt (s : S) (v : V) (d : p.Head) : Amounts p := fun s' v' => if s' = s ∧ v' = v then (d, 0) else 0

variable {xs}
theorem fit_head {s : S} {u : U} (ht : (s, u) ∈ (after xs).seedTests) (d : p.Head) :
    Fit (after xs) (after xs).exposed (headAt s (p.row u) d) :=
  ⟨h0, inv xs, fun s' v' hv => by
      obtain ⟨rfl, rfl⟩ : s' = s ∧ v' = p.row u := by_contra fun a => hv (if_neg a)
      exact (safe xs).1 _ ht,
    fun _ => subset_rfl, fun _ _ _ => .inr fun v => by unfold headAt; split_ifs <;> rfl⟩

theorem ideal_head {s : S} {u : U} (ht : (s, u) ∈ (after xs).seedTests) (d : p.Head) {x : p.Call K}
    {ys : List (p.Call K)} (hs : x :: ys <:+ xs) :
    ideal false (shift (after xs) (after xs).exposed (headAt s (p.row u) d) z) ys x = ideal false z ys x := by
  have g := grows hs
  have m := fit_head h0 ht d
  by_cases hx : Plain x
  · exact m.answer z g false false hx
  cases x with
  | hashSeed => rfl
  | tail s' v =>
    simp only [ideal, answer, reply]
    refine Option.bind_congr fun D hD => ?_
    have hD := g.deal s' D hD
    have := congrArg Prod.snd (m.value z (s := s') (by simp [hD]) v)
    simp only [value, hD, Option.elim] at this
    rw [this, headAt]
    split_ifs <;> simp
  | testSeed => rfl
  | testTail => rfl
  | _ => exact (hx trivial).elim

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
theorem head_guess_le {A : Finset (More p K Y)} (hA : Tree.Whole (ideal false) xs A) {s : S} {u : U}
    (ht : (s, u) ∈ (after xs).seedTests) (y : p.Head) :
    (#{z ∈ A | y = (value (after xs) z s (p.row u)).1} : ℝ≥0∞) ≤ (Fintype.card p.Head : ℝ≥0∞)⁻¹ * #A := by
  have get : ∀ (z : More p K Y) d, (value (after xs) (shift (after xs) (after xs).exposed (headAt s (p.row u) d) z) s
      (p.row u)).1 = (value (after xs) z s (p.row u)).1 + d := fun z d => by
    rw [(fit_head h0 ht d).value z ((inv xs).seeds _ ht)]; simp [headAt]
  refine le_of_eq_of_le (by congr) <| card_eq_le (fun z => (value (after xs) z s (p.row u)).1) (fun z g => shift (after xs) (after xs).exposed
    (headAt s (p.row u) (g - (value (after xs) z s (p.row u)).1)) z) (fun z g => by rw [get]; simp) (fun z => ?_)
    (fun z g g' => ?_) A (fun z hz g => hA z hz _ fun _ _ hs => ideal_head z h0 ht _ hs) y
  · have : headAt s (p.row u) (0 : p.Head) = 0 := by funext s' v'; unfold headAt; split_ifs <;> rfl
    rw [sub_self, this, shift_zero]
  · rw [shift_shift, get]
    congr 1
    funext s' v'
    simp only [headAt, Pi.add_apply]
    split_ifs <;> simp

/-- A run of the ideal game hashes the head of a tested row with chance m over the count of heads at most. -/
theorem head_le (𝒜 : p.Adversary K Y α) (m : ℕ) (hm : 𝒜.Calls (· matches .hashSeed ..) m) :
    Tree.prob (ideal false) 𝒜 (fun _ z xs => ¬ NoHead z xs) ≤ m * (Fintype.card p.Head : ℝ≥0∞)⁻¹ := by
  set ε := (Fintype.card p.Head : ℝ≥0∞)⁻¹
  have main := Tree.hits_le (ideal (p := p) (K := K) (Y := Y) false) (fun _ _ _ => False) (fun z xs => ¬ NoHead z xs)
    (fun xs => xs.countP (· matches .hashSeed ..) * ε) (· matches .hashSeed ..) ε (fun xs x A hA => ?_)
    (fun xs A hA => ?_) 𝒜 m hm
  · refine le_trans (Tree.prob_mono _ _ fun _ z xs hz => ?_) (main.trans (by simp))
    exact .inl hz
  · cases x <;> simp [add_mul]
  · have all : ∀ ws : List (p.Call K), (#{z ∈ A | ∃ s u y, .hashSeed s u y ∈ ws ∧ (s, u) ∈ (after xs).seedTests ∧
        y = (value (after xs) z s (p.row u)).1} : ℝ≥0∞) ≤ ws.countP (· matches .hashSeed ..) * ε * #A := fun ws => by
      induction ws with
      | nil => simp
      | cons x ws ih =>
        by_cases hx : ∃ s u y, x = .hashSeed s u y
        · obtain ⟨s, u, y, rfl⟩ := hx
          have one : (#{z ∈ A | (s, u) ∈ (after xs).seedTests ∧ y = (value (after xs) z s (p.row u)).1} : ℝ≥0∞) ≤
              ε * #A := by
            by_cases ht : (s, u) ∈ (after xs).seedTests
            · refine le_of_eq_of_le ?_ (head_guess_le h0 hA ht y)
              congr 2; ext; simp [ht]
            · simp [ht]
          refine le_trans ?_ ((add_le_add one ih).trans_eq (by simp [add_mul, add_comm]))
          rw [← Nat.cast_add, Nat.cast_le]
          refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
          obtain ⟨hz, s', u', y', hm, hn⟩ := mem_filter.1 hz
          rcases List.mem_cons.1 hm with e | hm
          · cases e; exact mem_union_left _ (mem_filter.2 ⟨hz, hn⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hz, s', u', y', hm, hn⟩)
        · have e : (x :: ws).countP (· matches .hashSeed ..) = ws.countP (· matches .hashSeed ..) := by
            cases x <;> simp_all
          rw [e]
          refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) ih
          obtain ⟨hz, s, u, y, hm, hn⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨hz, s, u, y, (List.mem_cons.1 hm).resolve_left fun e => hx ⟨s, u, y, e.symm⟩, hn⟩
    refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (all xs)
    simp only [mem_filter, NoHead, not_forall, not_not] at hz
    obtain ⟨hz, s, u, y, h1, h2, h3⟩ := hz
    exact mem_filter.2 ⟨hz, s, u, y, h1, h2, h3⟩
end Seed.Setup.Hide

namespace Seed.Setup
open Common Hide
open scoped ENNReal
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P}
variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
/-- Secrecy on the ideal dealing. It needs no bound on mac. -/
theorem hidden_of {N : ℕ} (h : ∀ s, 0 ∉ p.committee s ∧ (p.committee s).card ≤ N) : p.Hidden K Y N Safe := by
  intro 𝒜 n m hn hm
  have e : ∀ real, play Safe real 𝒜 (fun b _ _ => b = true) =
      (Tree.prob (fun z : More p K Y => rep real z.ω) 𝒜 fun b _ _ => b = true).toReal := fun real =>
    (Tree.chance_eq (fun x σ => step σ Safe x) {} (fun ω σ x => reply σ real ω x) 𝒜 _).trans
      (congrArg ENNReal.toReal (Tree.prob_comp (More.split p K Y) (rep real) 𝒜 fun b _ _ => b = true).symm)
  rw [e, e]
  refine (Tree.close_of_maps (follows_true fun s => (h s).1) follows_false 𝒜 fun b _ => b = true).trans ?_
  have b := (Tree.prob_mono (ideal false) 𝒜 (E := fun _ z xs => ¬ Good z xs) fun _ z xs hz => not_and_or.1 hz).trans
    ((Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add (early_le (fun s => (h s).2) false 𝒜 n hn)
      (head_le (fun s => (h s).1) 𝒜 m hm)))
  have k0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have k1 : (Fintype.card p.Head : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have t0 : ((n : ℝ≥0∞) + Fintype.card S * N ^ 2) * (Fintype.card K : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  have t1 : (m : ℝ≥0∞) * (Fintype.card p.Head : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t0, t1⟩) b).trans_eq ?_
  rw [ENNReal.toReal_add t0 t1, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [div_eq_mul_inv]
theorem hidden {N : ℕ} {ε : ℝ} (h : p.Ok N ε) : p.Hidden K Y N Safe :=
  hidden_of fun s => ⟨(h.2.1 s).1, (h.2.1 s).2.1⟩
end Seed.Setup
