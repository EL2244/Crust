import ExactSeeds.SlotRuns.Witness.ControlsCarried
import ExactSeeds.Shares.Proof.SumsTruth
/-! # Control: the mask `ζ` read in another slot, at Shift, Mark and Verdict

Parties that take their points of another slot for `ζ` open Shift with an error, which is the moved value less the mask. Mark reads its table
at this false value, and the check passes although the row of Shift on the true values is not zero. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine.Points (Shares)
open Shares.Proof.Setup.Truth (markValue markValue_eq)
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {a : Fin G.most}
  {x : Seat Γ.σ} {s : G.Sl}

/-! ## Sums at Shift and at Mark -/

theorem heard_plain {c y k} (p : ¬ G.packs c y) (h : ∀ n, LiesP c n k fun o => (u.seen a).part A (d.hand t (u.seen a).tag o) c y n)
    (l : k < #(u.senders t₀ a (.plain c y))) :
    heard A t₀ d t u a (.plain c y) = G.pr c (Proof.formOn A (u.seen a) (d.flat t (u.seen a).tag) Γ.fast c y) :=
  (heard_eq (x := .plain c y) p h l).trans (congrArg _ (Proof.sum_part A (u.seen a) (d.flat t (u.seen a).tag) c y))
/-- All online parties send Shift, and their messages sum to its form. -/
theorem heard_shift (V : G.Valid) (q : u.Holds t₀ a (.plain .short (.shift x))) (l : (if Γ.fast then 3 else 2) * Γ.f < #u.req.O) :
    heard A t₀ d t u a (.plain .short (.shift x)) = Proof.formOn A (u.seen a) (d.flat t (u.seen a).tag) Γ.fast .short (.shift x) := by
  have p : ¬ G.packs .short (.shift x) := fun p => (V.packs _ _ p).2
  refine heard_plain p (fun n => ?_) (l.trans_eq (congrArg card ((if_pos q).trans (if_neg p)).symm))
  have z := laid d t (u.seen a).tag n
  refine .add (.ite _ ?_ (.zero ..)) ((lies_less z A _ _ _ _).mono (by split_ifs <;> omega))
  cases Γ.fast
  · exact z.cross _ .short (.shift x)
  · exact Shares.sum _ fun h _ => ((z.wire .short _).mul (z.inner _ x h)).mono (by simp only [if_true]; omega)
/-- All online parties send Mark, and on the true wires their messages sum to the mark at the reply to Shift. -/
theorem heard_mark (V : G.Valid) (q : u.Holds t₀ a (.plain .two (.mark x))) (l : 2 * Γ.f < #u.req.O) (z : Slot)
    (hA : ∀ h, d.val .two (.rows ((u.seen a).owner x.1) x.1 x.2 h) = z.A h) (hB : ∀ h, d.val .two (.columns ((u.seen a).owner x.1) x.1 x.2 h) = z.B h)
    (hl : d.val .two (.lam ((u.seen a).owner x.1) x.1 x.2) = z.lam) (hot : ∃ l < 32, z.B = unit (some l)) :
    heard A t₀ d t u a (.plain .two (.mark x)) = z.mark ((u.seen a).got (.plain .short (.shift x))) := by
  have p : ¬ G.packs .two (.mark x) := fun p => (V.packs _ _ p).2
  rw [heard_plain p (k := 2 * Γ.f) (fun n => .add (.ite _ ((laid d t _ n).cross _ .two (.mark x)) (.zero ..))
    ((lies_less (laid d t _ n) A _ _ _ _).mono (by omega))) (l.trans_eq (congrArg card ((if_pos q).trans (if_neg p)).symm)),
    ← markValue_eq _ _ hot, ← V.bits (markValue ..)]
  refine congrArg G.prE (((sub_zero _).trans (add_zero _)).trans ?_)
  rw [markValue, map_add, map_add, map_sum, map_sum, ← hl, ← funext hA, ← funext hB]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
  simp only [Seen.markPair]
  cases (mixed ((u.seen a).got (.plain .short (.shift x))))[i.val]? with
  | none => simp
  | some h =>
    simp only [Option.map_some, Option.getD_some, map_mul, map_sum]
    rfl
/-- On a test slot with a near place that is live, Mark reads the table at the number of the slot plus the reply to Shift. -/
theorem mark_live {z : Slot} {h l : ℕ} (hh : h < 34) (hl : l < 32) (hA : z.A = unit (some h)) (hB : z.B = unit (some l)) (lam : z.lam = 0) (v : Fp) :
    z.mark v = if Table (((32 * h + l : ℕ) : Fp) + v) then 1 else 0 := by
  rw [Slot.mark, lam, zero_add, hA, hB, sum_eq_single_of_mem h (mem_range.2 hh) fun _ _ ne => by simp [unit, ne.symm],
    sum_eq_single_of_mem l (mem_range.2 hl) fun _ _ ne => by simp [unit, ne.symm]]
  simp [unit]

/-! ## The parties that drop the rule -/

/-- The mask `ζ` of the test slot `x` on a view. -/
abbrev zeta (y : G.Seen) (x : Seat Γ.σ) : ShortWire := .zeta (y.owner x.1) x.1 x.2
variable (d) in
/-- The moved value less the mask, where the points lie in the slot `s` and the layout names another slot. -/
def drift (y : G.Seen) (x : Seat Γ.σ) (s : G.Sl) : Fp := readAt d .short (zeta y x) s (y.lay.1.zeta x.1 x.2) - d.val .short (zeta y x)
/-- The error `δ` at Shift on the test slot `x`, and zeros at all other places. -/
def shiftAt (x : Seat Γ.σ) (δ : Fp) : (c : Rg) → Place Γ.σ c → c.V := Pi.single (.short : Rg) (Pi.single (.shift x : ShortPlace Γ.σ) δ)
/-- On the moved value only the form of this Shift moves. -/
theorem form_moved (y y' : G.Seen) (e : y'.owner x.1 = y.owner x.1) (g b c p) :
    Proof.formOn A y' ((d.moved (zeta y x) s (y.lay.1.zeta x.1 x.2)).flat t g) b c p =
      Proof.formOn A y' (d.flat t g) b c p + G.up c (shiftAt x (drift d y x s) c p) := by
  have l : y'.line A ((d.moved (zeta y x) s (y.lay.1.zeta x.1 x.2)).flat t g) c p =
      y'.line A (d.flat t g) c p + G.up c (shiftAt x (drift d y x s) c p) := by
    cases c
    · rw [shiftAt, Pi.single_eq_of_ne (by decide), Pi.zero_apply, map_zero, add_zero]; cases p <;> rfl
    · rw [shiftAt, Pi.single_eq_same]
      rcases p with _ | p
      · rw [Pi.single_eq_of_ne (by nofun), map_zero, add_zero]; rfl
      · change update (d.val .short) (zeta y x) _ (zeta y' p) = d.val .short (zeta y' p) + _
        by_cases k : p = x
        · subst k
          rw [zeta, zeta, e, update_self, Pi.single_eq_same]
          exact (add_sub_cancel ..).symm
        · rw [Pi.single_eq_of_ne fun z => k (by injection z), map_zero, add_zero, update_of_ne fun z => k ?_]
          injection z with _ q r
          obtain ⟨P, i⟩ := p
          obtain ⟨P', i'⟩ := x
          obtain rfl : P = P' := q
          exact congrArg _ (Fin.ext r)
    · rw [shiftAt, Pi.single_eq_of_ne (by decide), Pi.zero_apply, map_zero, add_zero]; cases p <;> rfl
  rw [Proof.formOn, Proof.formOn, l, ← cross_blank, ← masked_blank, Dealt.flat, moved_blank, cross_blank, masked_blank, Dealt.flat]
  ring
variable (A t₀ d t u a x s) in
/-- The message of `j` if it takes its point of the slot `s` for this mask. -/
def misspoken (j : G.H) : G.Sent := message A t₀ (misread (zeta (u.seen a) x) s (d.at (some j))) t u j
section Moves
variable (V : G.Valid) (h : ∀ b, (u.seen b).owner x.1 = (u.seen a).owner x.1 → (u.seen b).lay.1.zeta x.1 x.2 = (u.seen a).lay.1.zeta x.1 x.2)
include V h
theorem misspoken_sum (y : G.Spot) : ∑ j ∈ u.senders t₀ a y, (misspoken A t₀ d t u a x s j).1 a y =
    heard A t₀ (d.moved (zeta (u.seen a) x) s ((u.seen a).lay.1.zeta x.1 x.2)) t u a y :=
  sum_congr rfl fun j _ => by rw [misspoken, (misread_message V h j).1]
/-- **Control, at Shift.** The messages sum to the true reply plus the moved value less the mask. -/
theorem misread_shift (q : u.Holds t₀ a (.plain .short (.shift x))) (l : (if Γ.fast then 3 else 2) * Γ.f < #u.req.O) :
    ∑ j ∈ u.senders t₀ a (.plain .short (.shift x)), (misspoken A t₀ d t u a x s j).1 a (.plain .short (.shift x)) =
      heard A t₀ d t u a (.plain .short (.shift x)) + drift d (u.seen a) x s := by
  rw [misspoken_sum V h, heard_shift V q l, heard_shift V q l, form_moved _ _ rfl, shiftAt, Pi.single_eq_same, Pi.single_eq_same]; rfl
/-- **Control, at Mark.** The messages sum to the mark of the test slot at the reply to Shift, as they do under the rule. -/
theorem misread_mark {ρ : Rule} {key : Pair} {held : Held ρ} (true : d.val = Wire.value A key held) (q : u.Holds t₀ a (.plain .two (.mark x)))
    (l : 2 * Γ.f < #u.req.O) (hot : ∃ l < 32, (held.slot ((u.seen a).owner x.1) x.1 x.2).B = unit (some l)) :
    ∑ j ∈ u.senders t₀ a (.plain .two (.mark x)), (misspoken A t₀ d t u a x s j).1 a (.plain .two (.mark x)) =
      (held.slot ((u.seen a).owner x.1) x.1 x.2).mark ((u.seen a).got (.plain .short (.shift x))) := by
  rw [misspoken_sum V h]
  exact heard_mark V q l _ (fun _ => congrFun₂ true .two _) (fun _ => congrFun₂ true .two _) (congrFun₂ true .two _) hot
/-- **Control, at Verdict.** Let a check not fold, with more than `3f` parties online. Let the reply to this Shift exceed the true one by the
moved value less the mask, and let all other rows under the check be zero. Then the sums of the parties pass at each online party. -/
theorem misread_passes {k} (q : u.check t₀ = some (k, a.val)) (f : ∀ c, ¬ Folds Γ k c) (l : 3 * Γ.f < #u.req.O)
    (rows : ∀ c, Rows A d t (u.seen a) (Γ.short u.req) k c (shiftAt x (-drift d (u.seen a) x s) c)) {v} (hv : v ∈ u.req.O) (c) (w : u.Tests t₀ c) :
    (∑ j ∈ u.req.O.erase v, (misspoken A t₀ d t u a x s j).2.1 v) c +
      toward A t₀ (misread (zeta (u.seen a) x) s (d.at (some v))) t u v v c = 0 := by
  simp only [misspoken, (misread_message V h _).1, (misread_message V h _).2]
  refine (cancel_passes q f l (e := 0) (fun c => ⟨⟨fun p hp => ?_, fun _ _ => rfl⟩, by simp [weighed]⟩) hv).2 c w
  have e := (rows c).under p hp
  rw [rowAt, Dealt.hand_none, Proof.sum_row] at e ⊢
  rw [form_moved _ _ rfl, add_sub_right_comm, e, ← map_add, shiftAt, shiftAt, ← Pi.add_apply, ← Pi.add_apply, ← Pi.single_add, ← Pi.single_add,
    neg_add_cancel, Pi.single_zero, Pi.single_zero]
end Moves
/-- **A mark is lost.** Let the layout name another slot than `s` for the mask of a live test slot. For each true reply `v` to Shift, a member of
`C⁺` has a named point under which the mark at the false reply is zero. -/
theorem misread_unmarks (y : G.Seen) (ne : y.lay.1.zeta x.1 x.2 ≠ s) {l : G.H} (hl : l ∈ G.plus.1) {z : Slot} {i j : ℕ} (hi : i < 34) (hj : j < 32)
    (hA : z.A = unit (some i)) (hB : z.B = unit (some j)) (lam : z.lam = 0) (v : Fp) :
    ∃ p, z.mark (v + drift (d.rename .short (zeta y x) s l p) y x s) = 0 := by
  obtain ⟨p, hp⟩ := (readAt_any d .short (zeta y x) ne hl).2 (d.val .short (zeta y x) - v - (32 * i + j : ℕ) + 500 : Fp)
  refine ⟨p, (mark_live hi hj hA hB lam _).trans (if_neg ?_)⟩
  rw [drift, show readAt _ _ _ _ _ = _ from hp, show (d.rename .short (zeta y x) s l p).val = d.val from rfl,
    show ∀ m v z : Fp, m + (v + (z - v - m + 500 - z)) = 500 from fun _ _ _ => by ring]
  unfold Table; decide
/-- **Contrast.** In its own slot the mask does not move, whatever points are named. -/
theorem drift_own (y : G.Seen) : drift d y x (y.lay.1.zeta x.1 x.2) = 0 := by
  rw [drift, readAt, SeedEngine.Points.phi_slot ((G.slots .short).slot _), mul_one,
    sum_eq_zero fun l _ => by rw [factor, sub_self, zero_mul, zero_mul, mul_zero], add_zero]
  exact sub_self _
end ExactSeeds.SlotRuns.Witness
