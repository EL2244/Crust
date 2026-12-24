import Aggregate.Circuit.Proof.Fidelity.PathPos
import Aggregate.Circuit.Statement.Fidelity.OpeningMeaning
import Aggregate.Circuit.Statement.Fidelity.Parameters
import Aggregate.Inner.Statement.RingPinned
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner.Tables

open Finset

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fields Aggregate.Iop.Inner

def columnsC1 : Finset ℕ := (range 64).erase 55

def PinnedFitsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), (∀ n < 2 ^ 64, X.wd n = word n) →
    ∀ c ∈ [Pins.c8, Pins.c10, Pins.c12].zip pinnedClasses, ∀ l s msg,
      let Z := pinnedInner c.2 columnsC1 l s msg
      Fits X c.1.sched (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃

variable {R : Type} [Field R] [Algebra K R] {X : Model K R}

theorem wd_squares (k : ℕ) (w : UInt64) : wd (Nat.repeat (fun x => kmul x x) k w) = wd w ^ 2 ^ k := by
  induction k with
  | zero => simp [Nat.repeat]
  | succ k ih => rw [Nat.repeat, wd_kmul, ih, pow_succ, pow_mul, pow_two]

theorem pow_card_K (a : K) : a ^ 2 ^ 64 = a := by
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.pow_card a
  rwa [Fintype.card_eq_nat_card, Fields.words.2.1] at h

theorem unfrob_ok (h : ∀ n < 2 ^ 64, X.wd n = word n) : ∀ i < 64, (Pins.unfrob i).length = 64 ∧
    ∀ z : Fin 64, X.wd ((Pins.unfrob i).getD z 0) ^ 2 ^ i = β z := by
  intro i hi
  refine ⟨by simp [Pins.unfrob], fun z => ?_⟩
  rw [Pins.unfrob, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range z.2,
    Option.map_some, Option.getD_some, h _ (UInt64.toNat_lt _)]
  change wd _ ^ _ = _
  rw [wd_squares, wd_toUInt64, word_two_pow z.2, β_apply, ← pow_mul, ← pow_add]
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · rw [show (64 - i) % 64 + i = 64 by omega, pow_card_K]

theorem basis_ok (h : ∀ n < 2 ^ 64, X.wd n = word n) (x : ℕ) :
    omega X (cantor.take 64) x = cm x := by
  rw [List.take_of_length_le cantor_length.le, omega, cm, cantor_length]
  refine sum_congr rfl fun i hi => ?_
  have := cantor_cb (mem_range.1 hi)
  rw [h _ this.1, this.2]

def Numbers (S : Sched) (P : Pins) (n₂ : ℕ) : Prop :=
  S.ok = true ∧ [P.g₀.kappa, P.g₀.logMsg, P.g₀.rate, P.queries₀, P.g₁.kappa, P.g₁.logMsg, P.g₁.rate,
    P.queries₁, P.pow.getD 0 0, P.pow.getD 1 0, P.pow.getD 2 0] = [S.g0.kappa, S.g0.logMsg, S.g0.rate,
    S.g0.queries, S.g1.kappa, S.g1.logMsg, S.g1.rate, S.g1.queries, S.pow0, S.pow1, S.pow2] ∧
  (P.toOpen ∅ ∅).levels.map (fun l => (l.fold, l.rate, l.queries)) =
    [(S.a.fold, S.a.rate, S.a.queries), (S.b.fold, S.b.rate, S.b.queries)] ∧
  (0 < S.pow0 ∧ 0 < S.pow1 ∧ 0 < S.pow2) ∧ n₂ ≤ 64 ∧
  SetFits S.g0.logMsg S.g0.rate S.g0.queries ∧ SetFits S.g1.logMsg S.g1.rate S.g1.queries ∧
  SetFits S.g1.logMsg S.a.rate S.a.queries ∧ SetFits S.last S.b.rate S.b.queries

theorem fits_of (h : ∀ n < 2 ^ 64, X.wd n = word n) (c : Pins.Cls) (P : Pins)
    (hn : Numbers c.sched P c.c2) :
    Fits X c.sched (P.toOpen columnsC1 (range c.c2 ∪ Ico 64 103)) (range c.c2) (Ico 64 103) := by
  obtain ⟨ok, num, lv, pw, le, sets⟩ := hn
  simp only [List.cons.injEq, and_true] at num
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, p0, p1, p2⟩ := num
  refine ⟨ok, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, lv, ⟨p0, p1, p2, pw⟩,
    ⟨show 0 < 6 by omega, show 0 < 7 by omega⟩,
    ⟨_, _, _, rfl, rfl, ?_, ⟨List.pairwise_lt_range, List.toFinset_range _, fun x hx => ?_⟩, ?_, ?_, rfl⟩,
    sets, fun x _ => basis_ok h x, unfrob_ok h⟩
  · exact (by unfold Lists; decide : Lists (List.range 55 ++ List.range' 56 8) columnsC1 6)
  · have := List.mem_range.1 hx
    change x < 2 ^ 7
    omega
  · exact (by unfold Lists; decide : Lists (List.range' 64 39) (Ico 64 103) 7)
  · exact disjoint_left.2 fun x hx hx' => by
      have := mem_range.1 hx
      have := (mem_Ico.1 hx').1
      omega

def keptCount (le hc lr n nclear : ℕ) : ℕ :=
  (((List.range 4).flatMap fun g => (List.range (if g % 2 = 0 then 5 else 8)).flatMap fun w =>
    (List.range (2 ^ (le - hc))).map fun h => (g, w, h)).filter fun x =>
      if x.1 < 2 then x.2.2 * 2 ^ hc < 2 ^ lr
      else if x.1 = 2 then x.2.2 * 2 ^ hc < 2 ^ n else x.2.2 * 2 ^ hc * 8 < nclear).length

theorem columns_of (T : Tabs) (bm : Finset ℕ) (s n₂ : ℕ)
    (h : 14 * 2 ^ (T.n + 4 - T.hc) = n₂ ∧ keptCount T.le T.hc T.lr T.n T.nclear = 39) :
    (T.rm β bm s).ids₂ = range n₂ ∧ (T.rm β bm s).ids₃ = Ico 64 103 := by
  refine ⟨h.1 ▸ rfl, ?_⟩
  have : (T.rm β bm s).kept.length = 39 := h.2
  rw [Rm.ids₃, this]
  rfl

theorem pinned_fits : PinnedFitsStmt := by
  intro R _ _ X h c hc l s msg
  simp only [pinnedClasses, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  simp only [pinnedInner]
  rcases hc with rfl | rfl | rfl
  · have e := columns_of tabs8 l.bm s 28 (by decide +kernel)
    rw [e.1, e.2]
    exact fits_of h Pins.c8 pins8 (by unfold Numbers SetFits; decide)
  · have e := columns_of tabs10 l.bm s 56 (by decide +kernel)
    rw [e.1, e.2]
    exact fits_of h Pins.c10 pins10 (by unfold Numbers SetFits; decide)
  · have e := columns_of tabs12 l.bm s 56 (by decide +kernel)
    rw [e.1, e.2]
    exact fits_of h Pins.c12 pins12 (by unfold Numbers SetFits; decide)

end Aggregate.Iop.Fidelity.Opening
