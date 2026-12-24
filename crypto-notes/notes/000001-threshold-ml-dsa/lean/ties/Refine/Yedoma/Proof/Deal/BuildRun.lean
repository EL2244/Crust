import Refine.Yedoma.Proof.Deal.BuildEntry
import Refine.Yedoma.Proof.Lines.Codes
import Refine.Yedoma.Proof.Sets
/-! # The entries of a run -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Family)
open yedoma.deal (Late)
open Refine.SeedEngine (Words64)

theorem sizes {k : Code} (h : k.Known) : 0 < k.lines ∧ k.lines ≤ 25 ∧ 0 < k.words ∧ k.words ≤ 4 ∧ k.dealers ≤ 25 ∧
    (k.lines = 1 ∧ k.leadersOf = k.dealers ∨ k.lines ≠ 1 ∧ k.leadersOf = 0) := by
  have := h.cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem lines_spec {d D} (h : Is d D) : profile.Code.lines d.code ⦃ r => r.val = D.code.lines ⦄ := (Proof.onCodes.2.2 _ _ h.1 h.2.1).2.1
theorem dealers_spec {d D} (h : Is d D) : profile.Code.dealers d.code ⦃ r => r.val = D.code.dealers ⦄ :=
  (Proof.onCodes.2.2 _ _ h.1 h.2.1).2.2.2.1
theorem late_eq (a b : Late) : deal.Late.Insts.CoreCmpPartialEqLate.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [deal.Late.Insts.CoreCmpPartialEqLate.eq, read_discriminant, deal.Late.read_discriminant]
theorem late_ne (a b : Late) : core.cmp.PartialEq.ne.trait_default deal.Late.Insts.CoreCmpPartialEqLate a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, late_eq]

theorem family_spec {d D} (h : Is d D) (ds : Slice Usize) (w i : Usize) (U : U32) (len : ds.val.length = D.code.dealers)
    (hw : w.val < D.code.words) (hi : i.val < D.code.lines) (hU : D.code.leadersOf = 0 → U = 0#u32) :
    deal.family d.code ds w i U ⦃ f first => ∃ dealer : Option Usize, dealer.map (·.val) = D.dealerOf (nats ds.val) w.val i.val ∧
      f = dealer.elim (.One U) (.Known · U) ∧ first = decide (w.val = D.code.leadersOf) ⦄ := by
  have code := h.1
  unfold deal.family Dealing.dealerOf
  cases hc : d.code with
  | Leaders f =>
    rw [hc] at code
    have code : D.code = .leaders f.val := code
    simp only [code, Code.dealers, Code.words, Code.leadersOf] at len hw ⊢
    by_cases lt : w.val < f.val
    · refine if_yes lt ?_
      step as ⟨j, hj⟩
      exact ⟨some j, by simp [nats, hj, len, lt], rfl, by simp; omega⟩
    · exact if_no lt (spec_of_eq rfl ⟨none, by simp [nats]; omega, rfl, by simp; omega⟩)
  | Circulant x =>
    rw [hc] at code
    obtain ⟨-, code⟩ := code
    simp only [code, Code.dealers, Code.lines, Code.leadersOf] at len hi hU ⊢
    step as ⟨j, hj⟩
    exact ⟨some j, by simp [nats, hj, len, hi], by simp [hU], by simp [UScalar.eq_equiv]⟩

theorem setOf_next {l : List ℕ} {k : ℕ} (hk : k < l.length) (hl : l[k] < 32) (x : U32) (hx : x.val = 2 ^ l[k]) :
    setOf (l.take k) ||| x = setOf (l.take (k + 1)) := by
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UScalar.val_or, Nat.testBit_or, hx, Nat.testBit_two_pow, Bool.eq_iff_iff, Bool.or_eq_true, testBit_setOf, testBit_setOf,
    List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton, decide_eq_true_eq]
  constructor
  · rintro (⟨a, b⟩ | rfl)
    exacts [⟨a, .inl b⟩, ⟨hl, .inr rfl⟩]
  · rintro ⟨a, b | rfl⟩
    exacts [.inl ⟨a, b⟩, .inr rfl]

variable [X : Engine]
theorem run_spec (w : Words64) {d D} (h : Is d D) (c : gates.Builder) (turn n s s' : Usize) (long : Bool) (late : Late) {y b}
    (run : D.run turn.val n.val s.val s'.val long late (.of c) = some (y, b)) :
    deal.Dealing.run d c turn (n, (s, s'), long) late ⦃ v d' c' => nats v.val = y.1 ∧ y.1.length = D.code.words * D.code.lines ∧
      IsDealing d' y.2 ∧ Builder.of c' = b ∧ y.2.code = D.code ∧ y.2.preparers = D.preparers ⦄ := by
  obtain ⟨_, t, e0, run⟩ := run_bind.1 run
  obtain ⟨⟨some', small⟩, e0⟩ := run_need.1 e0
  cases e0
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes h.2.1
  have := usize_big
  have prod : D.code.words * D.code.lines ≤ 4 * 25 := Nat.mul_le_mul s4 s2
  have pos : 0 < D.code.words * D.code.lines := Nat.mul_pos s3 s1
  unfold deal.Dealing.run
  step with dealers_spec h as ⟨m, hm⟩
  step with in_turn_spec w d.preparers turn m (.inr (h.preparers ▸ some')) (by simp only [lanes] at small; omega) as ⟨ds, hds⟩
  step with lines_spec h as ⟨each, he⟩
  rw [hm, ← h.preparers] at hds
  rw [← hds] at run
  have len : ds.val.length = D.code.dealers := by simpa [nats, inTurn_length] using congrArg List.length hds
  have low : ∀ j ∈ nats ds.val, j < 32 := fun j hj => (mem_listed.1 (mem_inTurn some' (hds ▸ hj))).1
  refine spec_bind (words_spec h.1 h.2.1) fun words hw => ?_
  step as ⟨all, hall⟩
  rw [hw, he] at hall
  unfold deal.Dealing.run_loop
  refine range_follows _ _ (fun k x y t => nats x.2.2.1.val = y.1 ∧ y.1.length = k ∧ Is x.1 y.2 ∧ (0 < k → y.2.Small) ∧
    Builder.of x.2.1 = t ∧ y.2.code = D.code ∧ y.2.preparers = D.preparers ∧
    x.2.2.2 = setOf ((nats ds.val).take (min k D.code.leadersOf))) _ _ _ hall run ⟨rfl, rfl, h, nofun, rfl, rfl, rfl, by simp; rfl⟩ ?_ ?_
  · rintro k it it' ⟨d1, c1, out, U⟩ ⟨y1, D1⟩ t z u hk e ⟨h1, h2, h3, -, rfl, h5, h6, h7⟩ run
    dsimp only at h1 h2 h3 h5 h6 h7 run
    obtain ⟨D2, t2, e1, run⟩ := run_bind.1 run
    cases run
    have ho : out.val.length = k.val := by simpa [← h1, nats] using h2
    simp only [deal.Dealing.run_loop.body, e, bind_tc_ok, late_eq, late_ne]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [he] at hi hi1
    step with family_spec h (alloc.vec.Vec.deref ds) i i1 U (by simpa using len) (by rw [hi]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
      (by rw [hi1]; exact Nat.mod_lt _ s1) (fun g => by rw [h7, g]; simp; rfl) as ⟨f, first, dealer, g1, g2, g3⟩
    refine spec_bind (Pₘ := (· = (it', decide (late = .All ∨ late = .First ∧ i.val = D.code.leadersOf)))) ?_ ?_
    · subst g3
      by_cases a : late = .All <;> by_cases a' : late = .First <;> simp [a, a']
    rintro _ rfl
    rw [deref_val] at g1
    rw [← hi, ← hi1, ← h7, ← g1] at e1
    subst g2
    refine spec_bind (entry_spec h3 c1 dealer U ⟨.Outside U, n, (s, s'), long, _, none, none, .new _⟩ _ rfl e1) ?_
    rintro ⟨j, d2, c2⟩ ⟨g4, g5, g6, g7, g8⟩
    step as ⟨out1, hout⟩
    have fin (V : U32) (hV : V = setOf ((nats ds.val).take (min (k.val + 1) D.code.leadersOf))) :
        nats out1.val = y1 ++ [D2.entries.length - 1] ∧ (y1 ++ [D2.entries.length - 1]).length = k.val + 1 ∧ Is d2 D2 ∧
        (0 < k.val + 1 → D2.Small) ∧ Builder.of c2 = u ∧ D2.code = D.code ∧ D2.preparers = D.preparers ∧
        V = setOf ((nats ds.val).take (min (k.val + 1) D.code.leadersOf)) :=
      ⟨by simp [hout, nats, ← h1, ← g4], by simp [h2], g5.is, fun _ => g5.2.2.1, g6, g7.trans h5, g8.trans h6, hV⟩
    rcases s6 with ⟨one, lead⟩ | ⟨other, lead⟩
    · refine if_yes (UScalar.eq_of_val_eq (by simp [he, one])) ?_
      by_cases lt : k.val < ds.val.length
      · refine if_yes (by simpa using lt) ?_
        step as ⟨a, ha⟩
        have lt' : k.val < (nats ds.val).length := by simpa [nats] using lt
        have at' : (nats ds.val)[k.val] = a.val := by simp [nats, ha]
        have low' : a.val < 32 := at' ▸ low _ (List.getElem_mem lt')
        have p : 2 ^ a.val < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) low'
        step as ⟨x, hx, _⟩
        simp only [lift, bind_tc_ok, spec_ok]
        refine ⟨(d2, c2, out1, U ||| x), rfl, fin _ ?_⟩
        rw [h7, min_eq_left (by omega), min_eq_left (by omega)]
        exact setOf_next lt' (at' ▸ low') x (by rw [hx, at']; simpa [Nat.shiftLeft_eq, U32.size, U32.numBits] using p)
      · exact if_no (by simpa using lt) (spec_of_eq rfl ⟨_, rfl, fin _ (by rw [h7, min_eq_right (by omega), min_eq_right (by omega)])⟩)
    · exact if_no (fun g => other (by simp [← he, g])) (spec_of_eq rfl ⟨_, rfl, fin _ (by rw [h7, lead]; simp)⟩)
  · rintro it it' ⟨d1, c1, out, U⟩ e ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    simp only [deal.Dealing.run_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, h1, h2, h3.small (h4 pos), h5, h6, h7⟩

end Refine.Yedoma.Deal
