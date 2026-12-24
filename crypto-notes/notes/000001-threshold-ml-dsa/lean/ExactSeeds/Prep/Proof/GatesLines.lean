import ExactSeeds.Prep.Proof.GatesWorld
import ExactSeeds.Prep.Proof.GatesChain
/-! # Gates for the lines of a design, their folds and the digits that open -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Batch Lines Sizes
open Common hiding shown
open ExactSeeds.Proof (bit_num num_bit bit_div bit_mod bit_of_lt)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {S : Finset (Gate (world D))}
/-- The entered bits of a group of lines. -/
def group (v : In D.n D.ι → Bit) (s : Stock) (g : ℕ) (d : D.ι) (i : ℕ) : Bit :=
  D.at' (fun g => if h : i < 23 then v ((s, g, d), ⟨i, h⟩) else 0) g
theorem bit_line (v : In D.n D.ι → Bit) (s : Stock) (l : ℕ) :
    bit (D.line v s l) = (D.chain l).bits s.width (group v s (l / D.M)) ∧ D.line v s l ≤ (D.chain l).most s.width := by
  obtain ⟨T, e, le, -⟩ := ExactSeeds.Proof.rows s.width D.ι (D.chain l) (group v s (l / D.M))
  have : D.line v s l = T := by
    change num _ ((D.chain l).bits _ (group v s (l / D.M))) = T
    rw [e, num_bit, Nat.mod_eq_of_lt (le.trans_lt (Nat.lt_size_self _))]
  rw [this, e]
  exact ⟨rfl, le⟩
/-- The digits of all lines are known, one in each round. -/
def Lined (T : Finset (Gate (world D))) : Prop := ∀ s l, Skew T (D.times.enter s.family) fun ω => bit (D.line ω.v s l)
theorem lines (hb : D.Within b) : Builds S
    (∑ s : Stock, ((b s + D.M - 1) / D.M) • (carries D.chain s.width, carries D.chain s.width)) Lined := by
  refine (Builds.univ fun s => Builds.each _ fun g _ => chains (τ := D.times.enter s.family) D.chain s.width
    (W := world D) (v := fun ω => group ω.v s g) fun d i _ => ?_).imp fun T _ h s l i => ?_
  · by_cases a : g < D.n ∧ i < 23
    · exact (Known.input (W := world D) ((s, ⟨g, a.1⟩, d), ⟨i, a.2⟩) (Nat.le_add_right ..)).congr fun ω =>
        (dif_pos a.1).trans (dif_pos a.2)
    · refine .of_zero fun ω => ?_
      simp only [group, Design.at']
      split_ifs with h₁ h₂
      exacts [absurd ⟨h₁, h₂⟩ a, rfl, rfl]
  · by_cases a : l / D.M < (b s + D.M - 1) / D.M
    · exact (h s _ a l i).congr fun ω => congrFun (bit_line ..).1 i
    · refine (Known.const ((D.chain l).bits s.width 0 i)).congr fun ω => ?_
      refine (congrFun (bit_line ..).1 i).trans (congrArg (Chain.bits s.width · _ i) ?_)
      funext d j
      simp only [group, Design.at']
      split_ifs with h₁ h₂
      · refine ω.clean _ fun e => a ?_
        have lt : D.M * (l / D.M) < b s := e.1.trans_le (hb _ ω.fits s)
        have pos := NeZero.pos D.M
        rw [Nat.lt_div_iff_mul_lt pos, mul_comm]
        omega
      all_goals rfl

/-! ## The folds -/

variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Within b) (h : Lined S)
theorem bit_top (r : ℕ → Bit) (d : Bit) : bit (topDigits r d) 0 = d ∧ bit (topDigits r d) 1 = r 21 + r 20 * (1 + d) ∧
    bit (topDigits r d) 2 = r 22 + r 21 * (1 + (r 21 + r 20 * (1 + d))) := by
  exact (by decide : ∀ d y z : Bit, bit (d.val + 2 * y.val + 4 * z.val) 0 = d ∧ bit (d.val + 2 * y.val + 4 * z.val) 1 = y ∧
    bit (d.val + 2 * y.val + 4 * z.val) 2 = z) _ _ _
include hT hb h in
/-- The folds of nonce lines, and their tops. -/
theorem nonces : Builds S (b .nonce • (20, 20)) fun T =>
    (∀ l e, Opens T (.top l e)) ∧ ∀ l < b .nonce, ∀ i < 20, Known T 44 fun ω => ω.x.digits l i := by
  have line (l) : Skew S 1 fun ω => bit (D.line ω.v .nonce l) := by simpa [hT, schedule, Stock.family] using h .nonce l
  refine (Builds.each _ fun l _ => foldLarge (line l)).imp fun T s k => ⟨fun l e => ?_, fun l hl => (k l hl).1⟩
  have r : (world D).Public 44 fun ω => l.val < D.lines ω.s.r := (public_request 44).map fun r => l.val < D.lines r
  have top (e : ℕ) (he : e < 3) : (world D).Public (45 + e) fun ω => bit (ω.x.top l) e := by
    simpa [hT, schedule] using public_topBit (D := D) l he
  change Known T (D.times.top + e - 1) fun ω => bit (ω.x.top l) e
  rw [hT]
  by_cases hl : l.val < b .nonce
  swap
  · refine .of_zero fun ω => ?_
    rw [show ω.x.top l = 0 from if_neg fun a => hl (lt_of_lt_of_le a (hb _ ω.fits .nonce))]
    exact bit_of_lt (Nat.two_pow_pos _)
  have form (ω : Case D) : ω.x.top l = if l.val < D.lines ω.s.r then topDigits (bit (D.line ω.v .nonce l))
    (bit (D.line ω.v .nonce l) 20 + carry (below 23 (bit (D.line ω.v .nonce l))) (summandQ (bit (D.line ω.v .nonce l))) 0 20) else 0 := rfl
  have t (i) (hi : i ≤ 22) : Known T 44 fun ω => bit (D.line ω.v .nonce l) i := ((line l i).up s).mono (by omega)
  have step (i e : ℕ) (hi : i ≤ 21) (he : e < 2) : Known T (45 + e) fun ω => if l.val < D.lines ω.s.r then
      bit (D.line ω.v .nonce l) (i + 1) + bit (D.line ω.v .nonce l) i * (1 + bit (ω.x.top l) e) else 0 :=
    .ite (r.mono (by omega)) (((t _ (by omega)).mono (by omega)).add
      (((t i (by omega)).mono (by omega)).mul_pub ((top e (by omega)).map (1 + ·)))) .zero
  have zero (e) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
  fin_cases e
  · refine (Known.ite r (k l hl).2 .zero).congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [(bit_top ..).1, zero _]
  · refine (step 20 0 (by omega) (by omega)).congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [by rw [(bit_top ..).1]; exact (bit_top ..).2.1, zero _]
  · refine (step 21 1 (by omega) (by omega)).congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [by rw [(bit_top ..).2.1]; exact (bit_top ..).2.2, zero _]

include hN in
theorem small_le (v : In D.n D.ι → Bit) {s : Stock} (hs : s.width = 10) (l : ℕ) : (D.line v s l + 1024) / 2 ^ 10 ≤ 19 :=
  (Nat.div_le_div_right (Nat.add_le_add_right (hs ▸ (bit_line v s l).2) _)).trans (hN.2.2 _).2
include hT hN hb h in
/-- The folds of digit lines, and their tops in two stages. -/
theorem digits : Builds S (∑ u, b (.digit u) • (15, 15)) fun T => (∀ u l e, Opens T (.high u l e)) ∧
    (∀ u l e, Opens T (.mid u l e)) ∧ ∀ u, ∀ l < b (.digit u), Flat T 20 fun ω => bit (ω.x.ten u l) := by
  have line (u l) : Skew S 1 fun ω => bit (D.line ω.v (.digit u) l) := by
    simpa [hT, schedule, Stock.family] using h (.digit u) l
  refine (Builds.univ fun u => Builds.each _ fun l _ => foldSmall (line u l) fun ω =>
    (Nat.div_le_div_right (Nat.le_add_right ..)).trans (small_le hN ω.v (s := .digit u) rfl l)).imp fun T s k => ?_
  have ten (u l) (hl : l < b (.digit u)) : Flat T 20 fun ω => bit (ω.x.ten u l) := fun i =>
    (Known.cond (p := i < 10) (fun hi => (k u l hl i).mono (by omega)) fun _ => .zero).congr fun ω => congrFun (bit_mod _ 10) i
  have shown {τ} (le : 20 ≤ τ) (u) (l : Fin D.n) (e) {p : Case D → Prop} (hp : (world D).Public τ p)
      (hl : ∀ ω, p ω → l.val < D.digits ω.s.r u) : Known T τ fun ω => if p ω then bit (ω.x.ten u l) e else 0 := by
    by_cases a : l.val < b (.digit u)
    · exact .ite hp ((ten u l a e).mono le) .zero
    · exact .of_zero fun ω => if_neg fun c => a ((hl ω c).trans_le (hb _ ω.fits (.digit u)))
  have zero (e) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
  have form (ω : Case D) (u l) : ω.x.shown u l = if l < D.digits ω.s.r u then
    (if ω.x.ten u l / 64 = 0 then none else some (ω.x.ten u l / 2 ^ u.bits)) else none := rfl
  refine ⟨fun u l e => ?_, fun u l e => ?_, ten⟩
  · change Known T (D.times.high - 1) fun ω => bit ((ω.x.shown u l).getD 0) (6 - u.bits + e)
    rw [hT]
    refine (shown le_rfl u l (6 + e) ((public_request 20).map fun r => l.val < D.digits r u) fun _ => id).congr fun ω => ?_
    rw [form]
    split_ifs with a c
    · exact (zero _).trans ((zero _).symm.trans (c ▸ bit_div _ 6 e))
    · rw [Option.getD_some, bit_div, ← add_assoc, Nat.add_sub_cancel' (bits_le u)]
    · exact zero _
  · change Known T (D.times.high + 1 - 1) fun ω => if e.val < 6 - u.bits then bit ((ω.x.shown u l).getD 0) e else 0
    refine .cond (fun _ => (shown (by rw [hT]; exact Nat.le_succ _) u l (u.bits + e) (public_kept u l) fun ω a => ?_).congr
      fun ω => ?_) fun _ => .zero
    · by_contra c
      exact a (if_neg c)
    · cases c : ω.x.shown u l with
      | none => exact (zero _).trans (if_neg (not_not.2 rfl)).symm
      | some y =>
        rw [if_pos (Option.some_ne_none y), ← bit_div]
        rw [form] at c
        split_ifs at c
        cases c
        rfl
end ExactSeeds.Prep.Gates
