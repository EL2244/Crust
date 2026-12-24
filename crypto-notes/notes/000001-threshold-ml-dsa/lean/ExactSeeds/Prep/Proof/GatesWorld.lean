import ExactSeeds.Prep.Proof.Gates
import ExactSeeds.Prep.Proof.ExistsReads
import ExactSeeds.Prep.Statement.Sized
/-! # The runs of a design, and what is public in them -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Batch Lines
open Common hiding shown
open scoped BigOperators

variable {N : ℕ} (D : Design N)
/-- A run of a request that fits, whose bits out of use are 0. -/
structure Case where
  s : Start D.batch
  ξ : Residues
  v : In D.n D.ι → Bit
  zero : s.b = 0
  fits : ∀ c, D.count s.r c ≤ D.n
  clean : ∀ a, ¬ Proof.Table.Entered D s.r a → v a = 0
variable {D} in
def Case.x (ω : Case D) : Run D.batch := ⟨ω.s, ω.ξ, D.entries ω.v⟩
/-- After a round, the request and the openings of this round and earlier ones are public. -/
@[reducible] def world : World where
  Ω := Case D
  V := BatchReq N × Opened
  A := In D.n D.ι
  view τ ω := (ω.s.r, D.before ω.s.r ω.x.opened (τ + 1))
  input a ω := ω.v a
  enters a := D.times.enter a.1.1.family
variable {D}

theorem public_request (τ : ℕ) : (world D).Public τ fun ω => ω.s.r := fun _ _ _ _ e => congrArg Prod.fst e
theorem before_top (r : BatchReq N) (o : Opened) {ρ l e : ℕ} (hl : l < D.n) (he : e < 3) (h : D.times.top + e < ρ) :
    bit ((D.before r o ρ).top l) e = bit (o.top l) e := by
  simp only [Design.before, Design.decode, Design.at', dif_pos hl, Design.bits, ExactSeeds.Proof.bit_num, below, if_pos he,
    dif_pos he, Times.opens, h, if_true, Design.opened]
theorem top_far (ω : Case D) {l : ℕ} (hl : ¬ l < D.n) : ω.x.top l = 0 :=
  if_neg fun h => hl (lt_of_lt_of_le h (ω.fits .nonce))
theorem public_topBit (l : ℕ) {e : ℕ} (he : e < 3) : (world D).Public (D.times.top + e) fun ω => bit (ω.x.top l) e := by
  intro t ht ω ω' h
  by_cases hl : l < D.n
  · have a := congrArg (fun y : BatchReq N × Opened => bit (y.2.top l) e) h
    simp only [before_top _ _ hl he (Nat.lt_succ_of_le ht)] at a
    exact a
  · simp only [top_far _ hl]
theorem top_lt (x : Run D.batch) (l : ℕ) : x.top l < 2 ^ 3 := by
  unfold Run.top
  split_ifs
  · have (a b c : Bit) : a.val + 2 * b.val + 4 * c.val < 2 ^ 3 := by revert a b c; decide
    exact this ..
  · decide
theorem public_top : (world D).Public (D.times.top + 2) fun ω => ω.x.top := .pi fun l t ht ω ω' h => by
  have a (x : Run D.batch) : x.top l = num 3 (bit (x.top l)) := by rw [ExactSeeds.Proof.num_bit, Nat.mod_eq_of_lt (top_lt x l)]
  exact (a _).trans ((ExactSeeds.Proof.num_congr fun e he => public_topBit l he t (by omega) ω ω' h).trans (a _).symm)
theorem bits_le (u : Use) : u.bits ≤ 6 := by rcases u with ⟨_ | _ | _, _ | _⟩ <;> decide
theorem before_digit (ω : Case D) {ρ : ℕ} (h : D.times.high < ρ) (u : Use) (l : ℕ) :
    (D.before ω.s.r ω.x.opened ρ).digit u l = none ↔ ω.x.shown u l = none := by
  simp only [Design.before, Design.decode, Design.at', ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
  split_ifs with hl
  · simp only [Design.bits, Times.opens, h, if_true, Design.opened]
    rw [ExactSeeds.Proof.num_congr (y := bit ((ω.x.opened.digit u l).getD 0 / 2 ^ (6 - u.bits))) fun i hi => by
      rw [dif_pos hi, ExactSeeds.Proof.bit_div], ExactSeeds.Proof.num_bit]
    change ((ω.x.shown u l).getD 0 / _) % _ = 0 ↔ _
    unfold Run.shown Lines.shown
    have lt : ω.x.ten u l < 2 ^ 10 := Nat.mod_lt _ (by decide)
    split_ifs with a b
    · simp
    · rw [Option.getD_some, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' (bits_le u)]
      simp only [iff_false]
      omega
    · simp
  · exact iff_of_true rfl (if_neg fun a => hl (lt_of_lt_of_le a (ω.fits (.digit u))))
theorem public_kept (u : Use) (l : ℕ) : (world D).Public D.times.high fun ω => ω.x.shown u l ≠ none := by
  intro t ht ω ω' h
  have a := congrArg (fun y : BatchReq N × Opened => y.2.digit u l = none) h
  simp only [before_digit _ (Nat.lt_succ_of_le ht)] at a
  exact congrArg Not a
theorem public_lineAt (P : Part) (i t : ℕ) : (world D).Public (D.times.top + 2) fun ω => lineAt D.batch ω.s.r ω.x.top P i t :=
  ((public_request _).pair public_top).map fun y => lineAt D.batch y.1 y.2 P i t
theorem public_digitAt (u : Use) (i j : ℕ) : (world D).Public D.times.high fun ω => digitAt D.batch ω.s.r ω.x.shown u i j :=
  ((public_request _).pair (.pi (public_kept u))).of fun ω ω' h => by
    obtain ⟨a, b⟩ := Prod.mk.inj h
    unfold digitAt
    rw [a, b]
theorem public_gives (P : Part) (i : ℕ) :
    (world D).Public (max (D.times.top + 2) D.times.high) fun ω => ω.x.opened.Gives D.batch 0 ω.s.r P i := by
  intro t ht ω ω' h
  have r : ω.s.r = ω'.s.r := congrArg Prod.fst h
  have a (u i j) : digitAt D.batch ω'.s.r ω.x.opened.digit u i j = digitAt D.batch ω'.s.r ω'.x.opened.digit u i j :=
    (congrArg (digitAt D.batch · _ u i j) r).symm.trans (public_digitAt u i j t (le_of_max_le_right ht) ω ω' h)
  have b : ω.x.opened.top = ω'.x.opened.top := public_top t (le_of_max_le_left ht) ω ω' h
  simp only [Opened.Gives, Opened.Fills, r, a, b]
/-- The gates give the bits that open, one round before they open. -/
def Opens (T : Finset (Gate (world D))) (y : Opening D.n) : Prop := Known T (D.times.opens y - 1) fun ω => D.opened ω.x.opened y
/-- The gates give the outputs in bits. -/
def Gives (T : Finset (Gate (world D))) (y : Out D.n) : Prop := Known T D.times.depth fun ω =>
  D.value ((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)) .bit y
end ExactSeeds.Prep.Gates
