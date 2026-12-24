import Refine.MoulinMajority.Proof.Key.Read
open Moulin MoulinMajority
/-! # From one round of the program to the next -/
noncomputable section
namespace Refine.Moulin.Key
open Rust hiding le span_loop
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ Refine.Moulin.Pts
variable {G : Setup} {role : Role} {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {s : keygen.KeyGen} {e : ℕ → Affine} {seen : List OpenedRelation} {a : Bool → ℕ}

/-- The reading of held values at the party's points. -/
abbrev atPts (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Affine → Fp := fun x => x (ptsOf t i o)
/-- The abort after round m, on the opened values y. -/
def refusal (m : ℕ) (y : ℕ → Fp) : Abort := if m = 5 then .NoSquare else if ∀ c < 6, y c = 0 ∨ y c = 1 then .Retry else .NoBit
/-- The tests of round rd gave r, where the program goes on as f. If they pass, a dealer writes the claims of f. -/
def Advances (role : Role) (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (e : ℕ → Affine) (seen : List OpenedRelation) (a : Bool → ℕ) (s : keygen.KeyGen) (rd : Usize)
    (f : Program Affine (Outputs Affine)) (bad : Abort) (shown out : Slice U64) (r : core.result.Result Unit Abort × keygen.KeyGen) : Prop :=
  (∃ op td gm, r.2 = { s with opened := op, tied := td, gram := gm }) ∧ (f = .fail ∧ r.1 = .Err bad ∨ ∃ c k, Unrolls f c k ∧ r.1 = .Ok () ∧
    (Deals role t i → key.Program.step s.program s.engine rd shown out r.2.opened ⦃ z => EngineAt role z.2 t i o seen a c 0 [] false ∧
      ProgAt role (Deals role t i) (atPts t i o) e z.1 r.2.opened r.2.tied r.2.gram rd.val c k ⦄) ∧
    (¬ Deals role t i → ProgAt role (Deals role t i) (atPts t i o) e s.program r.2.opened r.2.tied r.2.gram rd.val c k))
theorem usize_eq {x y : Usize} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h
theorem Lens.next {n len : ℕ} {L} (h : Lens n len L) (r : List Affine) : Lens n (len - len / 2) (cmpNext L r) := fun c hc => by rw [cmpNext_length, h c hc]
theorem Lens.two {n len : ℕ} {L} (h : Lens n len L) (h2 : 2 ≤ len) : ∀ c < n, 2 ≤ (L c).length := fun c hc => h c hc ▸ h2

variable (hg : EngineAt role s.engine t i o seen a [] 0 [] false) (hK : 10147 ≤ (t.plan.count t true).1)
include hg hK
omit hK in
theorem kept_at (hd : Deals role t i) : Fps s.engine.kept.1.val (t.plan.count t true).1 fun k => atPts t i o (cell true k) := hg.keptP hd.1
/-- Round 4, on the signs. -/
theorem advance_first (hp : a false + 5764 ≤ (t.plan.count t false).1) (ht : s.program.tested.val = []) (shown out : Slice U64)
    (ho : Deals role t i → Fps out.val 30984 fun k => atPts t i o (e k)) (bad : Abort) (rd : Usize) (hr : rd = 4#usize) :
    keygen.KeyGen.read s rd shown ⦃ Advances role t i o e seen a s rd (keygenProgram row (cell true) e) bad shown out ⦄ := by
  subst hr
  refine spec_mono (read_idle _ (by decide) shown) ?_
  rintro _ rfl
  refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_four .., rfl, fun d => ?_, fun d => .four fun q => absurd q d⟩⟩
  refine spec_mono (step_four (evals_at _) (writer d seen a) hg (by omega) (kept_at hg d) (by omega) shown out _ (ho d)) ?_
  rintro z ⟨u, b, q, hb⟩
  exact ⟨u, .four fun _ => by rw [q]; exact ⟨hb, ht⟩⟩
/-- Rounds 5 to 16, on the answers R to the claims c of the round before. -/
theorem advance {m c k} (h : ProgAt role (Deals role t i) (atPts t i o) e s.program s.opened s.tied s.gram m c k) (rd : Usize) (hr : rd.val = m + 1)
    (hm : m < 16) (hp : a false + plainSteps.getD (m - 3) 0 ≤ (t.plan.count t false).1) (hk : a true + keptSteps.getD (m - 3) 0 ≤ 10147)
    {R : List (Fp × Affine)} {y : ℕ → Fp} (hR : ∀ j < c.length, shownOf R j = y j) (hl : R.length = c.length)
    (h6 : m = 6 → ∀ j < 4480, heldOf R j (ptsOf t i o) = ptsOf t i o true (5665 + j) + y j) (shown out : Slice U64)
    (hy : Fps shown.val c.length y) (ho : Deals role t i → Fps out.val c.length fun j => atPts t i o (heldOf R j)) :
    keygen.KeyGen.read s rd shown ⦃ Advances role t i o e seen a s rd (k R) (refusal m y) shown out ⦄ := by
  have E := evals_at (ptsOf t i o)
  obtain ⟨-, -, hc, -⟩ := h.counts
  have hy' : Fps shown.val c.length (shownOf R) := hy.congr fun j hj => (hR j hj).symm
  rw [hc] at hy hy' ho hR hl
  have kp := kept_at hg
  cases h with
  | four hD =>
    obtain rfl : rd = 5#usize := usize_eq hr
    refine spec_mono (read_idle _ (by decide) shown) ?_
    rintro _ rfl
    refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_five .., rfl, fun d => ?_, fun d => .five _ _ fun q => absurd q d⟩⟩
    exact spec_mono (step_five E (writer d seen a) hg (by omega) (kp d) (Nat.le_sub_of_add_le' hp) (hD d).1 shown out _ (ho d))
      fun z ⟨u, h1, h2, h3, h4⟩ => ⟨u, .five _ _ fun _ => ⟨h1, h2, h3 ▸ (hD d).2, h4⟩⟩
  | five sq p hD =>
    obtain rfl : rd = 6#usize := usize_eq hr
    have sg : Lens 6 22 fun c => (num e p c).segments P := fun c _ => segments_length ..
    refine spec_mono (read_six shown hy (by decide)) ?_
    rintro _ rfl
    have q : (∀ j < 5632, shownOf (R.take 5632) j ≠ 0) ↔ ∀ j < 5632, y j ≠ 0 :=
      forall₂_congr fun j hj => by rw [shownOf_take _ _ _ hj, hR j (hj.trans (by decide))]
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    by_cases z : ∀ j < 5632, y j ≠ 0
    · refine .inr ⟨_, _, by dsimp only; rw [if_pos (q.2 z)]; exact opens_six _ _ _ _ _ ((sg.next _).two (by decide)), if_pos z, fun d => ?_,
        fun d => .six _ _ _ (sg.next _) fun q => absurd q d⟩
      obtain ⟨h1, h2, h3, h4⟩ := hD d
      refine spec_mono (step_six E (writer d seen a) hg (by omega) (kp d) (Nat.le_sub_of_add_le' hp) (Nat.le_sub_of_add_le' (hk.trans hK))
        h1.bits h2 h4 sg shown out _ hy' (ho d)) ?_
      rintro z ⟨u, c, w, hc⟩
      exact ⟨u, .six _ _ _ (sg.next _) fun _ => by rw [w]; exact ⟨⟨h1.bits, h1.pairs⟩, h3, hc⟩⟩
    · exact .inl ⟨if_neg fun u => z (q.1 u), if_neg z⟩
  | six x p L hL hD =>
    obtain rfl : rd = 7#usize := usize_eq hr
    refine spec_mono (read_seven hg.toDealt (by omega) shown hy (x := heldOf (R.take 4352)) (half := heldOf ((R.take 4480).drop 4352))
      (fun j hj => by rw [heldOf_take _ _ _ hj, h6 rfl j (by omega)])
      fun j hj => by rw [heldOf_drop, heldOf_take _ _ _ (by omega), h6 rfl _ (by omega), ← Nat.add_assoc]) ?_
    rintro _ ⟨td, gm, rfl, T⟩
    refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_seven _ _ _ _ _ _ ((hL.next _).two (by decide)), rfl, fun d => ?_,
      fun d => .seven _ _ _ _ (hL.next _) T fun q => absurd q d⟩⟩
    obtain ⟨h1, h3, h4⟩ := hD d
    refine spec_mono (step_seven E (writer d seen a) hg (by omega) (kp d) (Nat.le_sub_of_add_le' hp) h3 h4 hL shown out _ (ho d)) ?_
    rintro z ⟨u, c, v, w, hv, hc⟩
    exact ⟨u, .seven _ _ _ _ (hL.next _) T fun _ => by rw [w]; exact ⟨⟨h1.bits, h1.pairs⟩, hv, hc⟩⟩
  | seven x z p L hL T hD =>
    obtain rfl : rd = 8#usize := usize_eq hr
    refine spec_mono (read_idle _ (by decide) shown) ?_
    rintro _ rfl
    refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_middle _ _ _ _ _ ((hL.next _).two (by decide)) 1, rfl, fun d => ?_,
      fun d => .middle (x, z, _) _ _ 1 (by omega) (hL.next _) T fun q => absurd q d⟩⟩
    obtain ⟨h1, h3, h4⟩ := hD d
    refine spec_mono (step_eight (tied := x) E (writer d seen a) hg (by omega) (kp d) (Nat.le_sub_of_add_le' hp) h3 h4 hL shown out _ (ho d)) ?_
    rintro z ⟨u, c, v, w, hv, hc⟩
    exact ⟨u, .middle (x, _, _) _ _ 1 (by omega) (hL.next _) T fun _ => by rw [w]; exact ⟨⟨h1.bits, h1.pairs⟩, hv, hc⟩⟩
  | middle x p L n hn hL T hD =>
    refine spec_mono (read_idle _ (by rw [hr]; interval_cases n <;> decide) shown) ?_
    rintro _ rfl
    interval_cases n
    · obtain rfl : rd = 10#usize := usize_eq hr
      refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_ten .., rfl, fun d => ?_, fun d => .ten _ _ _ T fun q => absurd q d⟩⟩
      obtain ⟨h1, h3, h4⟩ := hD d
      refine spec_mono (step_ten E (writer d seen a) hg (by omega) (kp d) h4 hL shown out _ (ho d)) ?_
      rintro z ⟨u, c, w⟩
      exact ⟨u, .ten _ _ _ T fun _ => by rw [w]; exact ⟨⟨h1.bits, h1.pairs⟩, h3⟩⟩
    · obtain rfl : rd = 9#usize := usize_eq hr
      refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_middle _ _ _ _ _ ((hL.next _).two (by decide)) 0, rfl, fun d => ?_,
        fun d => .middle _ _ _ 0 (by omega) (hL.next _) T fun q => absurd q d⟩⟩
      obtain ⟨h1, h3, h4⟩ := hD d
      refine spec_mono (step_joins E (writer d seen a) hg (by omega) (kp d) _ (by decide) (Nat.le_sub_of_add_le' hp) (by decide) h4 hL shown out _ (ho d)) ?_
      rintro z ⟨u, c, w, hc⟩
      exact ⟨u, .middle _ _ _ 0 (by omega) (hL.next _) T fun _ => by rw [w]; exact ⟨⟨h1.bits, h1.pairs⟩, h3, hc⟩⟩
  | ten x p L T hD =>
    obtain rfl : rd = 11#usize := usize_eq hr
    have ey : found (shownOf R) = found y := List.filter_congr fun j hj => by rw [hR j (List.mem_range.1 hj)]
    have q : (∀ c < 6, shownOf R c = 0 ∨ shownOf R c = 1) ↔ ∀ c < 6, y c = 0 ∨ y c = 1 := forall₂_congr fun j hj => by rw [hR j hj]
    refine spec_mono (read_eleven shown hy) ?_
    rintro ⟨r, _⟩ ⟨op, rfl, w⟩
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    simp only [ey, q]
    split_ifs at w ⊢ with z b
    · refine .inr ⟨_, _, opens_eleven .., w.1, fun d => ?_, fun d => .eleven _ _ _ T w.2 fun q => absurd q d⟩
      refine spec_mono (step_eleven E (writer d seen a) hg (by omega) (kp d) (hD d).1 (hD d).2 shown out w.2 (ho d)) ?_
      rintro z ⟨v, u⟩
      exact ⟨u, .eleven _ _ _ T w.2 fun _ => v ▸ (hD d).1⟩
    · exact .inl ⟨rfl, by rw [refusal, if_neg (by decide), if_pos b]; exact w⟩
    · exact .inl ⟨rfl, by rw [refusal, if_neg (by decide), if_neg b]; exact w⟩
  | eleven x p good T hG hD =>
    obtain rfl : rd = 12#usize := usize_eq hr
    have sg : Lens 4 22 fun n => (num e p (good (n / 2))).segments (bound row (shownOf R) n) := fun c _ => segments_length ..
    refine spec_mono (read_twelve shown) ?_
    rintro _ ⟨v, rfl, hv⟩
    have mk : Fps v.val 2 (shownOf R) := hv ▸ hy'
    refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_late _ _ _ _ (sg.two (by decide)) 3, rfl, fun d => ?_,
      fun d => .late _ _ _ 3 (by omega) sg T mk fun q => absurd q d⟩⟩
    refine spec_mono (step_twelve (o := { s.opened with masked := v }) E (writer d seen a) hg (by omega) (kp d) (Nat.le_sub_of_add_le' hp) (hD d)
      shown out hG mk (ho d)) ?_
    rintro z ⟨u, c, w, hc⟩
    exact ⟨u, .late _ _ _ 3 (by omega) sg T mk fun _ => by rw [w]; exact hc⟩
  | late x z L n hn hL T mk hD =>
    refine spec_mono (read_idle _ (by rw [hr]; interval_cases n <;> decide) shown) ?_
    rintro _ rfl
    rcases n with _ | n
    · obtain rfl : rd = 16#usize := usize_eq hr
      refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_sixteen .., rfl, fun d => ?_, fun d => .sixteen _ _ _ T⟩⟩
      exact spec_mono (step_sixteen E (writer d seen a) hg (by omega) (kp d) (Nat.le_sub_of_add_le' (hk.trans hK)) (hD d) hL shown out mk (ho d))
        fun z u => ⟨u, .sixteen _ _ _ T⟩
    · have e1 : rd.val = 15 - n := by omega
      have f : rd.val ∈ [9, 13, 14, 15] ∧ lateLen (n + 1) - lateLen (n + 1) / 2 = lateLen n ∧ 2 ≤ lateLen n ∧ 4 * (lateLen n - 1) ≤ 2 ^ 13 ∧
          plainSteps.getD (15 - (n + 1) - 3) 0 = 4 * (lateLen n - 1) ∧ allSteps.getD (15 - (n + 1) - 4) 0 = 4 * (lateLen (n + 1) - 1) := by
        rw [e1]; have : n < 3 := by omega
        interval_cases n <;> decide
      have hL' : Lens 4 (lateLen n) (cmpNext L (R.map (·.2))) := f.2.1 ▸ hL.next _
      refine ⟨⟨_, _, _, rfl⟩, .inr ⟨_, _, opens_late _ _ _ _ (hL'.two f.2.2.1) n, rfl, fun d => ?_,
        fun d => by rw [e1]; exact .late _ _ _ n (by omega) hL' T mk fun q => absurd q d⟩⟩
      refine spec_mono (step_joins E (writer d seen a) hg (by omega) (kp d) rd f.1 (by rw [f.2.1]; omega) (by rw [f.2.1]; omega) (hD d) hL
        shown out _ (f.2.2.2.2.2 ▸ ho d)) ?_
      rintro z ⟨u, c, w, hc⟩
      exact ⟨u, by rw [e1]; exact .late _ _ _ n (by omega) hL' T mk fun _ => by rw [w]; exact hc⟩
  | sixteen => omega
end Refine.Moulin.Key
