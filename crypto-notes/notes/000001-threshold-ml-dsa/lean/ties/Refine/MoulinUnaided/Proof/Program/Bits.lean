import Refine.MoulinUnaided.Proof.CoreMaps
import Refine.MoulinUnaided.Proof.Program.Access
import Refine.MoulinUnaided.Proof.Program.Steps
/-! # src/gadgets.rs: signs, bits, numbers and comparisons -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

deriving instance Inhabited for gadgets.Segment

/-- A square other than 0, and the inverse of its root below P/2, or 0. -/
def Sq (y : Fp) : Prop := IsSquare y ∧ y ≠ 0
def invRoot (y : Fp) : Fp := if Sq y then (MoulinUnaided.Box.root y)⁻¹ else 0
variable (V : View) (R : Run) (p : program.Program)
structure SignsAre (s : gadgets.Signs) (n : ℕ) (σ : ℕ → Sign) : Prop where
  a : Names V p s.a n fun i => .sign (σ i)
  inverses : Holds p s.inverses n fun i => invRoot (V.sq (σ i))
/-- The wires lie in a row. -/
def InRow (ws : program.Wires) : Prop := ws.listed.val = 0 ∧ ws.step.val = 1
/-- Bit j and the product of pair i of a number. -/
def bitOf (x : NumId) (j : ℕ) : Lin := V.bit (.bit x (.ofNat _ (j / 2)) (.ofNat _ j))
def pairOf (x : NumId) (i : ℕ) : Lin := (V.num x).pair (.ofNat _ i)
/-- The masks are the total free slots from first on, of which used are taken. -/
def MasksAt (m : gadgets.Masks) (total first used : ℕ) : Prop := FreeAt V p m.slots total first ∧ m.used.val = used
/-- The segments of one comparison. The equal of the last one is never read. -/
def SegsAre (l : List gadgets.Segment) (x : List (Lin × Lin)) (rdy : Prop) : Prop := l.length = x.length ∧ ∀ j < l.length,
  (IsL V R p l[j]!.below (x.getD j 0).1 ∧ (rdy → Rdy p l[j]!.below.val)) ∧
    (j + 1 < l.length → IsL V R p l[j]!.equal (x.getD j 0).2 ∧ (rdy → Rdy p l[j]!.equal.val))
/-- The comparisons cs before round r. If rdy, no wire of them waits. -/
def CmpsAre (C : gadgets.Comparisons) (cs : List Cmp) (r : ℕ) (rdy : Prop) : Prop :=
  List.Forall₂ (fun l c => SegsAre V R p l.val (V.segs c r) rdy) C.lists.val cs

variable {V R p} {p' : program.Program} {ls : List Lab} {h c n : ℕ} {u v : program.Wires} {σ : ℕ → Sign} {X : ℕ → Lin}
  {C : gadgets.Comparisons} {cs : List Cmp} {r total first used : ℕ} {rdy : Prop} {m : gadgets.Masks}
theorem SignsAre.mono {s} (a : SignsAre V p s n σ) (l : Later R p p') : SignsAre V p' s n σ := ⟨a.a.mono l, a.inverses.mono l⟩
theorem MasksAt.mono (a : MasksAt V p m total first used) (l : Later R p p') : MasksAt V p' m total first used := ⟨a.1.mono l, a.2⟩
theorem SegsAre.mono {l x} (a : SegsAre V R p l x rdy) (e : Later R p p') : SegsAre V R p' l x rdy :=
  ⟨a.1, fun j hj => ⟨⟨(a.2 j hj).1.1.mono e, fun r => e.rdy _ (a.2 j hj).1.1.1 ((a.2 j hj).1.2 r)⟩, fun h =>
    ⟨((a.2 j hj).2 h).1.mono e, fun r => e.rdy _ ((a.2 j hj).2 h).1.1 (((a.2 j hj).2 h).2 r)⟩⟩⟩
theorem SegsAre.weaken {l x} (a : SegsAre V R p l x rdy) : SegsAre V R p l x False :=
  ⟨a.1, fun j hj => ⟨⟨(a.2 j hj).1.1, nofun⟩, fun h => ⟨((a.2 j hj).2 h).1, nofun⟩⟩⟩
theorem CmpsAre.mono (a : CmpsAre V R p C cs r rdy) (l : Later R p p') : CmpsAre V R p' C cs r rdy := a.imp fun _ _ b => b.mono l
theorem CmpsAre.ready (a : CmpsAre V R p C cs r rdy) (w : p.waiting.val = []) : CmpsAre V R p C cs r True := a.imp fun _ _ b =>
  ⟨b.1, fun j hj => ⟨⟨(b.2 j hj).1.1, fun _ => rdy_of_none w _⟩, fun h => ⟨((b.2 j hj).2 h).1, fun _ => rdy_of_none w _⟩⟩⟩
theorem CmpsAre.get (a : CmpsAre V R p C cs r rdy) {i : ℕ} {x} (hi : cs[i]? = some x) :
    i < C.lists.val.length ∧ SegsAre V R p C.lists.val[i]!.val (V.segs x r) rdy := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  have len := a.length_eq
  exact ⟨len ▸ lt, getElem!_pos C.lists.val i (len ▸ lt) ▸ List.Forall₂.get a (len ▸ lt) lt⟩
theorem round_length (x : Cmp) (r : Fin 5) : ∀ (j : ℕ) (l : List (Lin × Lin)), (V.round x r j l).length = (l.length + 1) / 2
  | _, [] => rfl
  | _, [_] => by simp [View.round]
  | j, _ :: _ :: l => by rw [View.round, List.length_cons, round_length x r (j + 1) l]; simp only [List.length_cons]; omega
theorem segs_length (x : Cmp) (r : ℕ) : (V.segs x r).length = x.len r := by
  induction r with
  | zero => cases x <;> simp [View.segs, View.start, Cmp.len]
  | succ r ih =>
    have pos : 0 < 2 ^ r := Nat.two_pow_pos r
    rw [View.segs, round_length, ih, Cmp.len, Cmp.len, ← Nat.add_div_right _ pos, Nat.div_div_eq_div_mul, pow_succ]
    congr 1; omega
theorem FreeAt.blinds (a : FreeAt V p u n first) {β : ℕ → Blind} (hb : ∀ i < n, (β i).Uses V.k ∧ V.k.blindNo (β i) = first + i) :
    Names V p u n fun i => .mask (.blind (β i)) := ⟨a.congr fun i hi => by rw [← (hb i hi).2]; rfl, fun i hi => (hb i hi).1⟩
theorem FreeAt.signs (a : FreeAt V p u n first)
    (hb : ∀ i < n, (σ i).Uses V.k ∧ V.k.fixed (.sign (σ i)) = none ∧ V.k.signNo (σ i) = first + i) :
    Names V p u n fun i => .sign (σ i) := ⟨a.congr fun i hi => by rw [Kind.address, (hb i hi).2.1, (hb i hi).2.2]; rfl, fun i hi => (hb i hi).1⟩

theorem below_max {n : ℕ} (h : n < 2 ^ 31) : n < Usize.max := by scalar_tac
theorem root_ne {y : Fp} (h : Sq y) : MoulinUnaided.Box.root y ≠ 0 := fun e => by
  obtain ⟨⟨a, ha⟩, ne⟩ := h
  have ex : ∃ s : Fp, 2 * s.val < Moulin.P ∧ s * s = y := by
    have a0 : a ≠ 0 := fun z => ne (by rw [ha, z, mul_zero])
    by_cases lt : 2 * a.val < Moulin.P
    · exact ⟨a, lt, ha.symm⟩
    · refine ⟨-a, ?_, by rw [neg_mul_neg, ha]⟩
      have : NeZero a := ⟨a0⟩
      rw [ZMod.val_neg_of_ne_zero]
      have := a.val_lt
      simp only [Moulin.P, Moulin.P] at *
      omega
  have := (epsilon_spec ex).2
  rw [show epsilon _ = MoulinUnaided.Box.root y from rfl, e, mul_zero] at this
  exact ne this.symm

variable [Ext]
theorem inverse_roots_spec {s : Slice U64} {x} (hs : Fps s.val n x) :
    moulin_core.field.Fp.inverse_roots s ⦃ y => Fps y.val n fun i => invRoot (x i) ⦄ := by
  refine spec_mono (inverse_roots hs.1 hs.2) fun y hy => ⟨hy.1, fun i hi => (hy.2 i hi).congr ?_⟩
  show _ = invRoot (x i)
  rw [invRoot]
  by_cases c : IsSquare (x i) ∧ x i ≠ 0
  · rw [if_pos c, if_pos (show Sq (x i) from c)]; rfl
  · rw [if_neg c, if_neg (show ¬ Sq (x i) from c)]
theorem formed_spec (b : Bool) : gadgets.formed b = ok (if b then .Ok () else .Err .OpenedValue) := by
  cases b <;> simp [gadgets.formed, error.check, ct.open]
theorem take_spec (g : Formed R p) (a : MasksAt V p m total first used) {k : Usize} (hk : used + k.val ≤ total) :
    m.take k ⦃ y => FreeAt V p y.1 k.val (first + used) ∧ MasksAt V p y.2 total first (used + k.val) ⦄ := by
  have len := a.1.len
  have u := a.2
  have : m.slots.len.val < 2 ^ 32 := by scalar_tac
  unfold gadgets.Masks.take
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (slice_spec g a.1.valid (by omega) (by omega)) fun w ⟨b, _⟩ => (spec_ok _).2 ⟨?_, a.1, by simpa [u] using hi⟩
  rw [show i.val - j.val = k.val by omega] at b
  exact b.congr fun t ht => by rw [a.1.wire _ (by omega)]; congr 1; omega
theorem signs_times {s} (a : SignsAre V p s n σ) {f : U64} {t : Fp} (hf : Word f t) (top : ℕ) :
    s.times f ⦃ x => x.wires = s.a ∧ Scales R p x.factor top n fun i => t * invRoot (V.sq (σ i)) ⦄ := by
  unfold gadgets.Signs.times
  exact spec_bind (factor_stored R top hf a.inverses) fun x hx => (spec_ok _).2 ⟨rfl, hx⟩
theorem result_spec (a : CmpsAre V R p C cs 5 rdy) {i : Usize} {x} (hi : cs[i.val]? = some x) :
    C.result i ⦃ w => IsL V R p w (V.less x) ∧ (rdy → Rdy p w.val) ⦄ := by
  obtain ⟨lt, b⟩ := a.get hi
  have len : C.lists.val[i.val]!.val.length = 1 := by rw [b.1, segs_length]; cases x <;> simp [Cmp.len, Cmp.g]
  unfold gadgets.Comparisons.result
  refine spec_bind (vec_read _ lt) fun v e => ?_
  subst e
  simp only [massert, show alloc.vec.Vec.len C.lists.val[i.val]! = 1#usize by scalar_tac, ↓reduceIte, bind_tc_ok]
  refine spec_bind (vec_read _ lt) fun v e => ?_
  subst e
  refine spec_bind (vec_read _ (by rw [len]; decide)) fun s e => (spec_ok _).2 ?_
  subst e
  have := (b.2 0 (by omega)).1
  rwa [show (V.segs x 5).getD 0 0 = (V.segs x 5).headD 0 by cases V.segs x 5 <;> rfl] at this
theorem first_one_spec {s : Slice U64} {x} (hs : Fps s.val n x) (start : Usize) (sound : Bool) :
    gadgets.first_one s start sound ⦃ y => (y.2 = true ↔ sound = true ∧ ∀ i < n, x i = 0 ∨ x i = 1) ∧ y.1.val ≤ n ∧
      (y.1.val < n → start.val ≤ y.1.val ∧ x y.1.val = 1) ∧ ∀ i, start.val ≤ i → i < y.1.val → x i ≠ 1 ⦄ := by
  have eq (i : Usize) (hi : i.val < n) {b : U64} {y : Fp} (hb : Word b y) :
      moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq s.val[i.val]! b = ok (decide (x i = y)) := by
    have := hs.2 i hi
    simp only [moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq, ok.injEq, decide_eq_decide]
    rw [UScalar.eq_equiv, this, hb, (ZMod.val_injective _).eq_iff]
  have len : s.len.val = n := hs.1
  unfold gadgets.first_one gadgets.first_one_loop
  refine index_loop _ (fun k (y : Bool × Usize) => (y.1 = true ↔ sound = true ∧ ∀ i < k, x i = 0 ∨ x i = 1) ∧
    (y.2.val = n ∧ (∀ i, start.val ≤ i → i < k → x i ≠ 1) ∨ y.2.val < k ∧ start.val ≤ y.2.val ∧ x y.2.val = 1 ∧
      ∀ i, start.val ≤ i → i < y.2.val → x i ≠ 1)) _ _ _ _ (by simp) ⟨by simp, .inl ⟨len, by simp⟩⟩ ?_ ?_
  · rintro i it it' ⟨b, f⟩ hi e ⟨hb, hf⟩
    rw [len] at hi
    have rd : s.index_usize i = ok s.val[i.val]! := by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (slice_read s (hs.1 ▸ hi)); exact e
    have step : (b && decide (x i = 0 ∨ x i = 1)) = true ↔ sound = true ∧ ∀ j < i.val + 1, x j = 0 ∨ x j = 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.forall_lt_succ_right]; dsimp only at hb; tauto
    have top : (if b then (do
        let f ← s.index_usize i
        let b ← moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f moulin_core.field.Fp.ZERO
        let b1 : Bool ← if b then ok true else do
          let f1 ← s.index_usize i
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f1 moulin_core.field.Fp.ONE
        ok (it', b1)) else ok (it', false)) = ok (it', b && decide (x i = 0 ∨ x i = 1)) := by
      cases b
      · rfl
      · simp only [rd, bind_tc_ok, eq i hi fp_zero, eq i hi fp_one, if_true]
        by_cases h0 : x i = 0 <;> simp [h0]
    simp only [gadgets.first_one_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [top]
    simp only [bind_tc_ok, Std.uncurry_apply_pair, rd, eq i hi fp_one]
    dsimp only at hf
    split_ifs with c1 c2 c3 <;> refine spec.ret ⟨_, rfl, step, ?_⟩ <;> dsimp only
    · have := congrArg UScalar.val c1
      exact .inr ⟨by omega, c2, of_decide_eq_true c3, hf.elim (·.2) fun h => by omega⟩
    · have := congrArg UScalar.val c1
      refine .inl ⟨by omega, fun j h1 h2 => ?_⟩
      by_cases e : j = i.val
      · subst e; simpa using c3
      · exact hf.elim (fun h => h.2 j h1 (by omega)) fun h => by omega
    · have := congrArg UScalar.val c1
      have c2 : ¬ start.val ≤ i.val := c2
      exact .inl ⟨by omega, fun j h1 h2 => hf.elim (fun h => h.2 j h1 (by omega)) fun h => by omega⟩
    · exact hf.elim (fun h => absurd (UScalar.eq_of_val_eq (h.1.trans len.symm)) c1) fun h => .inr ⟨by omega, h.2⟩
  · rintro it it' ⟨b, f⟩ e ⟨hb, hf⟩
    rw [len] at hb hf
    simp only [gadgets.first_one_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, hb, ?_⟩
    dsimp only at hf ⊢
    rcases hf with ⟨a, b⟩ | ⟨a, b, c, d⟩
    · exact ⟨a.le, fun h => by omega, a ▸ b⟩
    · exact ⟨a.le, fun _ => ⟨b, c⟩, d⟩

variable (T : Told V R) (s : St V R p ls h c)
include T s
theorem signs_new (a : Names V p u n fun i => .sign (σ i)) (sound : Bool) (hc : c + n < 2 ^ 31) :
    gadgets.Signs.new p u sound ⦃ y => Go V R p y.2.1 ls [] h c n ∧ SignsAre V y.2.1 y.1 n σ ∧
      (y.2.2 = true ↔ sound = true ∧ ∀ i < n, Sq (V.sq (σ i))) ⦄ := by
  have len := a.wires.len
  have f := s.good.toFormed
  have small : n < 2 ^ 31 := by omega
  unfold gadgets.Signs.new gadgets.Signs.new_loop0 gadgets.Signs.new_loop1
  refine spec_bind (len_spec _) fun i hi => spec_bind (len_spec _) fun j hj => ?_
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => Fps v.val k fun i => V.sq (σ i))
    (fun y : program.Program × alloc.vec.Vec U64 => y.1 = p ∧ Fps y.2.val n fun i => V.sq (σ i)) _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ (fun i it it' v hi e hv => ?_) fun it it' v e hv => ?_) ?_
  · rw [hj, len] at hi
    simp only [gadgets.Signs.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    refine spec_bind (at_spec f a.wires.valid (len ▸ hi)) fun w ⟨hw, _⟩ => ?_
    refine spec_bind (opened_square T s (a.uses i hi) (a := UScalar.cast .Usize w) (by simp [hw, a.wires.wire i hi])) fun q hq => ?_
    refine spec_bind hq fun y hy => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v y (by have := hv.1; scalar_tac)) fun v' e' => ?_
    exact spec.ret ⟨_, rfl, e' ▸ hv.push hy⟩
  · simp only [gadgets.Signs.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, rfl, by rwa [hj, len] at hv⟩
  rintro ⟨_, sq⟩ ⟨rfl, hsq⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (inverse_roots_spec (s := sq.deref) (deref_val sq ▸ hsq)) fun inv hinv => ?_
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ sound = true ∧ ∀ i < k, Sq (V.sq (σ i)))
    (fun b : Bool => b = true ↔ sound = true ∧ ∀ i < n, Sq (V.sq (σ i))) _ _ _ (by simp) (by simp)
    (fun i it it' b hi e hb => ?_) fun it it' b e hb => ?_) fun b hb => ?_
  · have lt : i.val < n := hinv.1 ▸ hi
    simp only [gadgets.Signs.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs with hs
    · refine spec_bind (vec_read _ hi) fun y ey => ?_
      rw [ne_of_eq moulin_core.field.Fp.Insts.CoreCmpPartialEqFp (c := decide _) rfl, bind_tc_ok]
      refine spec.ret ⟨_, rfl, ?_⟩
      have w : Word y (invRoot (V.sq (σ i))) := ey ▸ hinv.2 i lt
      have z : y = moulin_core.field.Fp.ZERO ↔ ¬ Sq (V.sq (σ i)) := by
        rw [UScalar.eq_equiv, w, fp_zero, (ZMod.val_injective _).eq_iff, invRoot]
        split_ifs with q
        · exact iff_of_false (inv_ne_zero (root_ne q)) (not_not.2 q)
        · exact iff_of_true rfl q
      simp only [Nat.forall_lt_succ_right, Bool.not_eq_true', decide_eq_false_iff_not, z, not_not, ← and_assoc, ← hb, hs, true_and]
    · exact spec.ret ⟨_, rfl, iff_of_false nofun fun h => hs (hb.2 ⟨h.1, fun j hj => h.2 j (by omega)⟩)⟩
  · simp only [gadgets.Signs.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, by rwa [show inv.len.val = n from hinv.1] at hb⟩
  refine spec_bind (store_spec s.good (s := inv.deref) (deref_val inv ▸ hinv) (s.room hc)) fun ⟨k, q⟩ ⟨g, hk⟩ => ?_
  exact spec.ret ⟨s.quiet g, ⟨a.mono g.toLater, hk⟩, hb⟩
omit T in
theorem signs_bits {g : gadgets.Signs} (T : Told V R) (a : SignsAre V p g n σ) (hc : c + (n + 3) < 2 ^ 31) :
    g.bits p ⦃ y => Go V R p y.2 ls [] h c (n + 3) ∧ Rdys y.2 y.1 ∧ InRow y.1 ∧ Has R y.2 y.1 n fun i =>
      ev V.k ((2 : Fp)⁻¹ • (1 + invRoot (V.sq (σ i)) • atom (.cell (.sign (σ i))))) ⦄ := by
  have len := a.a.wires.len
  have f := s.good.toFormed
  have small : n < 2 ^ 31 := by omega
  obtain ⟨m, rdy⟩ := a.a.means T s
  unfold gadgets.Signs.bits
  refine spec_bind (len_spec _) fun i hi => ?_
  refine spec_bind (ones_spec f (by omega)) fun o ⟨ho, ro⟩ => ?_
  refine spec_bind half_spec fun x hx => ?_
  refine spec_bind (factor_number R p 0 n hx) fun y hy => ?_
  refine spec_bind half_spec fun x' hx' => ?_
  refine spec_bind (signs_times (R := R) a hx' 0) fun z ⟨e, hz⟩ => ?_
  rw [hi, len] at ho
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (lanes_spec s.good (m := 2) (n := n) (top := 0) rfl (by omega)
    (F := fun j i => if j = 0 then 2⁻¹ else 2⁻¹ * invRoot (V.sq (σ i)))
    (Y := fun j i => if j = 0 then unit p else ev V.k (atom (.cell (.sign (σ i))))) (Nat.zero_le _) (fun j hj => ?_)
    (s.room (by omega))) fun w ⟨q, b, r1, r2, r⟩ => ⟨(s.quiet q).weaken (by omega), r (Nat.zero_le _) fun j hj => ?_, ⟨r1, r2⟩,
      b.congr fun i _ => ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨ho, hy⟩
    · exact ⟨e ▸ m, hz⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ro
    · exact e ▸ rdy
  · simp only [sum_range_succ, sum_range_zero, zero_add, if_true, one_ne_zero, if_false, s.unit, map_smul, map_add, smul_add, mul_smul]
theorem bits_spec (a : Names V p u n fun i => .sign (σ i)) (sound : Bool) (hc : c + (2 * n + 3) < 2 ^ 31) :
    gadgets.bits p u sound ⦃ y => Go V R p y.2.1 ls [] h c (2 * n + 3) ∧ Rdys y.2.1 y.1 ∧ InRow y.1 ∧
      (y.2.2 = true ↔ sound = true ∧ ∀ i < n, Sq (V.sq (σ i))) ∧
      ((∀ i < n, Sq (V.sq (σ i))) → Means V R y.2.1 y.1 n fun i => V.bit (σ i)) ⦄ := by
  unfold gadgets.bits
  refine spec_bind (signs_new T s a sound (by omega)) fun ⟨g, q, b⟩ ⟨go, hg, hb⟩ => ?_
  refine spec_bind (signs_bits go.st0 T hg (by omega)) fun ⟨w, q'⟩ ⟨go', r, row, m⟩ => ?_
  refine spec.ret ⟨Go.of0 (go.later.trans go'.later) go'.st0 (by omega), r, row, hb, fun sq => m.congr fun i hi => ?_⟩
  rw [invRoot, if_pos (sq i hi)]; rfl
theorem numbers_spec {width : Usize} (hw : 0 < width.val ∧ width.val ≤ 62) (a : Means V R p u (n * width.val) X) (rdy : Rdys p u)
    (hc : c + (n + 2) * (width.val + 1) < 2 ^ 31) :
    gadgets.numbers p u width ⦃ y => Go V R p y.2 ls [] h c ((n + 2) * (width.val + 1)) ∧ Rdys y.2 y.1 ∧
      Means V R y.2 y.1 n fun i => ∑ j ∈ range width.val, (2 : Fp) ^ j • X (width.val * i + j) ⦄ := by
  have len := a.len
  have big : (n + 2) * (width.val + 1) = width.val * (n + 1) + (width.val + n + 1) + 1 := by ring
  unfold gadgets.numbers gadgets.numbers_loop
  refine spec_bind (len_spec _) fun i hi => ?_
  step as ⟨count, hcount⟩
  have cn : count.val = n := by rw [hcount, hi, len, Nat.mul_div_cancel _ hw.1]
  refine spec_bind (index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Input) =>
      Go V R p y.1 ls [] h c (k * (n + 1)) ∧ y.2.val.length = k ∧ ∀ j < k,
        Means V R y.1 y.2.val[j]!.wires n (fun i => X (width.val * i + j)) ∧ Scales R y.1 y.2.val[j]!.factor 0 n (fun _ => 2 ^ j) ∧
          Rdys y.1 y.2.val[j]!.wires)
    (fun y => Go V R p y.1 ls [] h c (width.val * (n + 1)) ∧ y.2.val.length = width.val ∧ ∀ j < width.val,
        Means V R y.1 y.2.val[j]!.wires n (fun i => X (width.val * i + j)) ∧ Scales R y.1 y.2.val[j]!.factor 0 n (fun _ => 2 ^ j) ∧
          Rdys y.1 y.2.val[j]!.wires) _ _ _ (by simp)
    ⟨by simpa using Go.refl s, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro j it it' ⟨q, v⟩ hj e ⟨go, lv, hv⟩
    dsimp only at go lv hv
    have le : (j.val + 1) * (n + 1) ≤ width.val * (n + 1) := Nat.mul_le_mul_right _ hj
    have s' := go.st0
    have a' := a.mono go.later
    have inside (t) (ht : t < n) : j.val + width.val * t < n * width.val := by nlinarith
    simp only [gadgets.numbers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (stride_spec s'.good a'.valid (fun pos => by rw [len, cn]; exact inside _ (by omega))
      (s'.room (by rw [cn]; nlinarith))) fun ⟨w, q'⟩ ⟨g, b⟩ => ?_
    rw [cn] at g b
    have go' := s'.quiet g
    step as ⟨z, hz⟩
    refine spec_bind (fp_from_i64 z) fun f hf => ?_
    refine spec_bind (factor_number R q' 0 n hf) fun f' hf' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega)))
      fun v' e' => spec.ret ⟨_, rfl, ?_, ?_, fun t ht => ?_⟩
    · exact Go.of0 (go.later.trans go'.later) go'.st0 (by nlinarith)
    · simp [e', lv]
    dsimp only
    by_cases et : t = j.val
    · subst et
      rw [show v'.val[j.val]! = ⟨w, f'⟩ by rw [e', ← lv]; simp]
      have z2 : (z.val : Fp) = 2 ^ j.val := by
        have : z.val = 2 ^ j.val := by
          have : (2 : ℤ) ^ j.val < 2 ^ 62 := pow_lt_pow_right₀ (by norm_num) (by omega)
          rw [hz, Int.shiftLeft_eq, one_mul, Int.bmod_eq_of_le] <;> simp only [I64.size, I64.numBits, IScalarTy.I64_numBits_eq] <;>
            have := pow_pos (show (0 : ℤ) < 2 by norm_num) j.val <;> omega
        rw [this]; push_cast; rfl
      refine ⟨b.has fun t ht => ?_, z2 ▸ hf', fun t ht => ?_⟩
      · rw [g.den _ (a'.valid.below _ (len ▸ inside t ht)), a'.den _ (inside t ht), Nat.add_comm]
      · rw [b.len] at ht
        rw [b.wire t ht]
        exact g.rdy _ (a'.valid.below _ (len ▸ inside t ht)) ((rdy.mono a.valid go.later) _ (len ▸ inside t ht))
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      obtain ⟨m, sc, r⟩ := hv t (by omega)
      exact ⟨m.mono g.toLater, sc.mono g.toLater le_rfl, r.mono m.valid g.toLater⟩
  · rintro it it' ⟨q, v⟩ e hv
    simp only [gadgets.numbers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hv⟩
  rintro ⟨q, v⟩ ⟨go, lv, hv⟩
  simp only [Std.uncurry_apply_pair]
  dsimp only at go lv hv
  rw [← deref_val v] at lv hv
  refine spec_mono (m_lanes go.st0 (inputs := v.deref) lv hw.1 (Nat.zero_le _) (fun j hj => ⟨(hv j hj).1, (hv j hj).2.1⟩) (by omega))
    fun y ⟨go', m, r⟩ => ⟨Go.of0 (go.later.trans go'.later) go'.st0 (by omega), r (Nat.zero_le _) fun j hj => (hv j hj).2.2, m⟩
theorem bit_pairs_spec {x : NumId} (a : Means V R p u (2 * x.g) (bitOf V x)) (rdy : Rdys p u) (row : InRow u)
    (hv : Names V p v x.g fun i => .mask (.blind (.pair x (.ofNat _ i)))) (hp : ls ++ pairTies x <+: plan V)
    (hc : c + 2 ^ 8 < 2 ^ 31) :
    gadgets.bit_pairs p u v ⦃ y => Go V R p y.2 ls (pairTies x) h c (2 ^ 8) ∧ Means V R y.2 y.1 x.g (pairOf V x) ⦄ := by
  have f := s.good.toFormed
  have g : x.g = 22 ∨ x.g = 23 := by cases x <;> simp [NumId.g]
  have len := a.len
  unfold gadgets.bit_pairs
  refine spec_bind (len_spec _) fun i hi => ?_
  refine spec_bind (slice_spec f a.valid (s := 1#usize) (by simp; omega) hi.le) fun w ⟨b, l1, l2⟩ => ?_
  refine spec_bind (every_other_spec f b.valid (l1 ▸ row.1) (l2 ▸ row.2.le)) fun w1 b1 => ?_
  refine spec_bind (every_other_spec f a.valid row.1 row.2.le) fun w2 b2 => ?_
  have e1 : (w.len.val + 1) / 2 = x.g := by rw [b.len, hi]; simp; omega
  have e2 : (u.len.val + 1) / 2 = x.g := by omega
  rw [e1] at b1; rw [e2] at b2
  have at1 (j) (hj : j < x.g) : wireAt p w (2 * j) = wireAt p u (2 * j + 1) := by
    rw [b.wire _ (by rw [hi]; simp; omega)]; simp [Nat.add_comm]
  have bit (j e) (hj : j < x.g) (he : e < 2) : bitOf V x (2 * j + e) = V.bit (.bit x (.ofNat _ j) (.ofNat _ e)) := by
    rw [bitOf, show (2 * j + e) / 2 = j by omega, show Fin.ofNat 2 (2 * j + e) = .ofNat 2 e from Fin.ext (by simp)]
  refine spec_mono (and_ties T s (X := fun j => V.bit (.bit x (.ofNat _ j) 1)) (Y := fun j => V.bit (.bit x (.ofNat _ j) 0))
    (b1.has fun j hj => by rw [at1 j hj, a.den _ (by omega), bit j 1 hj (by omega)]; rfl)
    (b2.has fun j hj => by rw [a.den _ (by omega), ← Nat.add_zero (2 * j), bit j 0 hj (by omega)]; rfl)
    (fun j hj => by rw [b1.len] at hj; rw [b1.wire j hj, at1 j hj]; exact rdy _ (by omega))
    (fun j hj => by rw [b2.len] at hj; rw [b2.wire j hj]; exact rdy _ (by omega))
    hv hp (fun _ _ => rfl) (by omega)) fun y ⟨go, m⟩ => ⟨go.weaken (by omega), m⟩
omit T in
theorem form_spec {a : Array I64 4#usize} {ws : Array U32 4#usize} (hw : Wired V R p ws.val 4 X True) (hc : c + 6 < 2 ^ 31) :
    gadgets.form p a ws ⦃ y => Go V R p y.2 ls [] h c 6 ∧
      IsL V R y.2 y.1 (∑ j ∈ range 4, (a.val[j]!.val : Fp) • X j) ∧ Rdy y.2 y.1.val ⦄ := by
  unfold gadgets.form gadgets.form_loop
  refine spec_bind (push_loop (fun (t : program.Term) (j : ℕ) => Word t.factor (a.val[j]!.val : Fp) ∧ t.wire = ws.val[j]!)
    (fun v : alloc.vec.Vec program.Term => v.val) (fun j : Fin 4 => j.val) _ rfl rfl (fun i it it' v lt e hv => ?_)
    fun it it' v e => ?_) fun v hv => ?_
  · simp only [gadgets.form_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, program.Wire.times]
    refine spec_bind (Array.index_usize_spec ws i (by simpa using lt)) fun w hw => ?_
    refine spec_bind (Array.index_usize_spec a i (by simpa using lt)) fun z hz => ?_
    refine spec_bind (fp_from_i64 z) fun f hf => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v' e' => spec.ret ⟨_, _, rfl, e', ?_, ?_⟩
    · rwa [hz, ← getElem!_pos a.val _ (by simpa using lt)] at hf
    · rw [hw, getElem!_pos ws.val _ (by simpa using lt)]
  · simp only [gadgets.form_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  rw [← deref_val v] at hv
  exact spec_mono (m_sum s (terms := v.deref) hv.1 (fun i hi => ⟨(hv.2 ⟨i, hi⟩ hi).1, (hv.2 ⟨i, hi⟩ hi).2 ▸ (hw.2 i hi).1⟩) hc)
    fun y ⟨go, m, r⟩ => ⟨go, m, r fun i hi => (hv.2 ⟨i, hi⟩ hi).2 ▸ (hw.2 i hi).2 trivial⟩
omit T s in
theorem digits {g : ℕ} (x : MoulinUnaided.Box.Num g Lin) (k : ℕ) (i : Fin g) {d : U64} (hd : d.val = k / 4 ^ i.val % 4) :
    let Y (j : ℕ) : Lin := [1, x.bit (i, 1), x.bit (i, 0), x.pair i].getD j 0
    gadgets.digit_below d ⦃ a => ∑ j ∈ range 4, (a.val[j]!.val : Fp) • Y j = (x.segment k i).1 ⦄ ∧
      gadgets.digit_is d ⦃ a => ∑ j ∈ range 4, (a.val[j]!.val : Fp) • Y j = (x.segment k i).2 ⦄ := by
  have e : Fin.ofNat 4 (k / 4 ^ i.val) = ⟨d.val, by omega⟩ := Fin.ext hd.symm
  simp only [MoulinUnaided.Box.Num.segment, e, sum_filter, Fin.sum_univ_four]
  obtain h | h | h | h : d = 0#u64 ∨ d = 1#u64 ∨ d = 2#u64 ∨ d = 3#u64 := by scalar_tac
  all_goals
    subst h
    refine ⟨spec.ret ?_, spec.ret ?_⟩ <;> simp [sum_range_succ, Fin.lt_def] <;> abel
theorem push_spec (a : CmpsAre V R p C cs 0 True) (few : cs.length < 100) {x : NumId} {y : Cmp} {k : U64}
    (hu : Means V R p u (2 * x.g) (bitOf V x)) (ru : Rdys p u) (hv : Means V R p v x.g (pairOf V x)) (rv : Rdys p v)
    (hk : k.val < 4 ^ x.g) (hy : V.start y = (List.finRange x.g).reverse.map ((V.num x).segment k.val))
    (hc : c + 2 ^ 9 < 2 ^ 31) :
    C.push p u v k ⦃ z => Go V R p z.2 ls [] h c (2 ^ 9) ∧ CmpsAre V R z.2 z.1 (cs ++ [y]) 0 True ⦄ := by
  have g : x.g = 22 ∨ x.g = 23 := by cases x <;> simp [NumId.g]
  let seg (j : ℕ) := (V.start y).getD j 0
  unfold gadgets.Comparisons.push gadgets.Comparisons.push_loop
  refine spec_bind (len_spec _) fun gl hg => spec_bind (len_spec _) fun bl hb => ?_
  rw [hv.len] at hg; rw [hu.len] at hb
  step as ⟨i1, h1⟩
  have k1 : bl = i1 := UScalar.eq_of_val_eq (by omega)
  have k2 : gl < 32#usize := show gl.val < 32 by omega
  simp only [massert, k1, k2, ↓reduceIte, bind_tc_ok]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have top : i3.val = 4 ^ x.g := by
    rw [h3, h2, hg, Nat.one_shiftLeft, pow_mul, Nat.mod_eq_of_lt]
    all_goals rcases g with g | g <;> rw [g] <;> simp [U64.size, U64.numBits]
  have kl : k < i3 := show k.val < i3.val by omega
  simp only [massert, kl, ↓reduceIte, bind_tc_ok]
  refine spec_bind (index_loop _ (fun j (z : program.Program × alloc.vec.Vec gadgets.Segment) =>
      Go V R p z.1 ls [] h c (12 * j) ∧ z.2.val.length = j ∧ ∀ t < j, IsL V R z.1 z.2.val[t]!.below (seg t).1 ∧
        Rdy z.1 z.2.val[t]!.below.val ∧ IsL V R z.1 z.2.val[t]!.equal (seg t).2 ∧ Rdy z.1 z.2.val[t]!.equal.val)
    (fun z => Go V R p z.1 ls [] h c (12 * x.g) ∧ SegsAre V R z.1 z.2.val (V.start y) True) _ _ _ (by simp)
    ⟨Go.refl s, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro j it it' ⟨q, l⟩ hj e ⟨go, ll, hl⟩
    dsimp only at go ll hl
    have s' := go.st0
    have f := s'.good.toFormed
    simp only [gadgets.Comparisons.push_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨a1, e1⟩
    step as ⟨i, ei⟩
    have lt : i.val < x.g := by omega
    refine spec_bind (one_spec f) fun w0 hw0 => ?_
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    refine spec_bind (m_at f (hu.mono go.later) (by omega)) fun w1 hw1 => ?_
    step as ⟨a4, e4⟩
    refine spec_bind (m_at f (hu.mono go.later) (by omega)) fun w2 hw2 => ?_
    refine spec_bind (m_at f (hv.mono go.later) lt) fun w3 hw3 => ?_
    step as ⟨a5, e5⟩
    step as ⟨a6, e6⟩
    have hd : (a6 &&& 3#u64).val = k.val / 4 ^ i.val % 4 := by
      rw [UScalar.val_and, e6, e5, Nat.shiftRight_eq_div_pow, pow_mul]
      exact Nat.and_two_pow_sub_one_eq_mod _ 2
    obtain ⟨d1, d2⟩ := digits (V.num x) k.val ⟨i, lt⟩ hd
    have es : seg j = (V.num x).segment k.val ⟨i, lt⟩ := by
      simp only [seg, hy]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_reverse, List.getElem_finRange]
      congr 1; ext; simp; omega
    have base := f.den_base (w := w0.val) hw0.le
    have wired : Wired V R q (Array.make 4#usize [w0, w1, w2, w3]).val 4
        (fun j => [1, (V.num x).bit (⟨i, lt⟩, 1), (V.num x).bit (⟨i, lt⟩, 0), (V.num x).pair ⟨i, lt⟩].getD j 0) True := by
      have o : Fin.ofNat x.g i.val = ⟨i, lt⟩ := Fin.ext (Nat.mod_eq_of_lt lt)
      refine ⟨rfl, fun t ht => ?_⟩
      obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      · exact ⟨⟨base.2.2, base.1.trans (hw0 ▸ s'.unit)⟩, fun _ => base.2.1⟩
      · refine ⟨?_, fun _ => hw1.2 (ru.mono hu.valid go.later)⟩
        have := hw1.1
        rwa [bitOf, e3, e2, show (2 * i.val + 1) / 2 = i.val by omega, o,
          show Fin.ofNat 2 (2 * i.val + 1) = 1 from Fin.ext (by simp)] at this
      · refine ⟨?_, fun _ => hw2.2 (ru.mono hu.valid go.later)⟩
        have := hw2.1
        rwa [bitOf, e4, show 2 * i.val / 2 = i.val by omega, o, show Fin.ofNat 2 (2 * i.val) = 0 from Fin.ext (by simp)] at this
      · refine ⟨?_, fun _ => hw3.2 (rv.mono hv.valid go.later)⟩
        have := hw3.1
        rwa [pairOf, o] at this
    refine spec_bind d1 fun b1 hb1 => spec_bind (form_spec s' wired (by omega)) fun ⟨lo, q1⟩ ⟨g1, m1, r1⟩ => ?_
    refine spec_bind d2 fun b2 hb2 => spec_bind (form_spec g1.st0 (wired.mono g1.later) (by omega)) fun ⟨eq, q2⟩ ⟨g2, m2, r2⟩ => ?_
    refine spec_bind (alloc.vec.Vec.push_spec l _ (below_max (by omega))) fun l' e' => spec.ret ⟨_, rfl, ?_, ?_, fun t ht => ?_⟩
    · exact Go.of0 (go.later.trans (g1.later.trans g2.later)) g2.st0 (by omega)
    · simp [e', ll]
    dsimp only
    by_cases et : t = j.val
    · subst et
      rw [show l'.val[j.val]! = ⟨lo, eq⟩ by rw [e', ← ll]; simp, es, ← hb1, ← hb2]
      exact ⟨m1.mono g2.later, g2.later.rdy _ m1.1 r1, m2, r2⟩
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      obtain ⟨m, r, m', r'⟩ := hl t (by omega)
      have l2 := g1.later.trans g2.later
      exact ⟨m.mono l2, l2.rdy _ m.1 r, m'.mono l2, l2.rdy _ m'.1 r'⟩
  · rintro it it' ⟨q, l⟩ e ⟨go, ll, hl⟩
    simp only [gadgets.Comparisons.push_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hg] at go ll hl
    refine spec.ret ⟨_, rfl, go, ll.trans (by simp [hy]), fun j hj => ?_⟩
    obtain ⟨m, r, m', r'⟩ := hl j (ll ▸ hj)
    exact ⟨⟨m, fun _ => r⟩, fun _ => ⟨m', fun _ => r'⟩⟩
  rintro ⟨q, l⟩ ⟨go, hl⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (alloc.vec.Vec.push_spec C.lists l (below_max (by have := a.length_eq; omega))) fun v e => ?_
  refine spec.ret ⟨go.weaken (by omega), ?_⟩
  unfold CmpsAre
  rw [e]
  exact List.rel_append (a.mono go.later) (.cons hl .nil)
omit T s in
theorem round_get (x : Cmp) (r : Fin 5) : ∀ (l : List (Lin × Lin)) (j₀ j : ℕ), 2 * j + 1 < l.length →
    (V.round x r j₀ l).getD j 0 = ((l.getD (2 * j) 0).1 +
        V.both (.round x r (.ofNat 12 (j₀ + j)) 0) (l.getD (2 * j) 0).2 (l.getD (2 * j + 1) 0).1,
      if 2 * j + 2 = l.length then 0 else V.both (.round x r (.ofNat 12 (j₀ + j)) 1) (l.getD (2 * j) 0).2 (l.getD (2 * j + 1) 0).2)
  | a :: b :: l, j₀, 0, _ => by
    rw [View.round]
    cases l <;> simp
  | a :: b :: l, j₀, j + 1, h => by
    rw [View.round, List.getD_cons_succ, round_get x r l (j₀ + 1) j (by simp at h; omega), show j₀ + 1 + j = j₀ + (j + 1) by omega]
    simp only [Nat.mul_succ, List.getD_cons_succ, List.length_cons, Nat.add_right_cancel_iff]
omit T s in
theorem round_last (x : Cmp) (r : Fin 5) : ∀ (l : List (Lin × Lin)) (j₀ j : ℕ), 2 * j + 1 = l.length →
    (V.round x r j₀ l).getD j 0 = l.getD (2 * j) 0
  | [a], _, 0, _ => by simp [View.round]
  | a :: b :: l, j₀, j + 1, h => by
    rw [View.round, List.getD_cons_succ, round_last x r l (j₀ + 1) j (by simp at h; omega)]
    simp only [Nat.mul_succ, List.getD_cons_succ]
omit T s in
theorem len_le (x : Cmp) (r : ℕ) : 0 < x.len r ∧ x.len r ≤ 23 := by
  have pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have g : x.g = 22 ∨ x.g = 23 := by cases x <;> simp [Cmp.g]
  refine ⟨Nat.div_pos (by omega) pos, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).2 (by omega))⟩
omit T s in
/-- The two factors and the product that a blind of a round serves. -/
def left (V : View) : Blind → Lin | .round x r j _ => ((V.segs x r).getD (2 * j) 0).2 | _ => 0
omit T s in
def right (V : View) : Blind → Lin
  | .round x r j e => let y := (V.segs x r).getD (2 * j + 1) 0; if e = 0 then y.1 else y.2
  | _ => 0
omit T s in
theorem sides_at {x : Cmp} (hr : r < 5) {j e : ℕ} (hj : j < 12) (he : e < 2) :
    roundBlind x r (2 * j + e) = .round x (.ofNat 5 r) (.ofNat 12 j) (.ofNat 2 e) ∧
      left V (roundBlind x r (2 * j + e)) = ((V.segs x r).getD (2 * j) 0).2 ∧
      right V (roundBlind x r (2 * j + e)) =
        if e = 0 then ((V.segs x r).getD (2 * j + 1) 0).1 else ((V.segs x r).getD (2 * j + 1) 0).2 := by
  have b : roundBlind x r (2 * j + e) = .round x (.ofNat 5 r) (.ofNat 12 j) (.ofNat 2 e) := by
    rw [roundBlind, show (2 * j + e) / 2 = j by omega, show Fin.ofNat 2 (2 * j + e) = .ofNat 2 e from Fin.ext (by simp)]
  rw [b]
  simp only [left, right, Fin.val_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj, true_and, Fin.ext_iff, Nat.mod_eq_of_lt he]
  rfl
omit T s in
/-- The wires l mean the formulas f of the blinds B, and none waits. -/
def Serve (V : View) (R : Run) (p : program.Program) (l : List U32) (f : Blind → Lin) (B : List Blind) : Prop :=
  List.Forall₂ (fun w β => IsL V R p w (f β) ∧ Rdy p w.val) l B
omit T s in
/-- The blinds of round r of one comparison. -/
def blindsOf (r : ℕ) (x : Cmp) : List Blind := (List.range (x.len r - 1)).map (roundBlind x r)
omit T s in
theorem factors_spec' {l : Slice gadgets.Segment} {x : Cmp} (hr : r < 5) (a : SegsAre V R p l.val (V.segs x r) True)
    {xs ys : alloc.vec.Vec U32} {B} (hx : Serve V R p xs.val (left V) B) (hy : Serve V R p ys.val (right V) B)
    (few : B.length + (x.len r - 1) < 2 ^ 30) : gadgets.factors l xs ys ⦃ z =>
      Serve V R p z.1.val (left V) (B ++ blindsOf r x) ∧ Serve V R p z.2.val (right V) (B ++ blindsOf r x) ⦄ := by
  have len : l.val.length = x.len r := a.1.trans (segs_length x r)
  have le := len_le x r
  unfold gadgets.factors gadgets.factors_loop
  step as ⟨m, hm⟩
  have hm : m.val = x.len r / 2 := by simpa [len] using hm
  refine index_loop _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    let B' := B ++ (List.range (min (2 * k) (x.len r - 1))).map (roundBlind x r)
    Serve V R p z.1.val (left V) B' ∧ Serve V R p z.2.val (right V) B') _ _ _ _ (by simp) (by simpa using ⟨hx, hy⟩) ?_ ?_
  · rintro j it it' ⟨u, v⟩ hj e ⟨hu, hv⟩
    dsimp only at hu hv
    rw [show min (2 * j.val) (x.len r - 1) = 2 * j.val by omega] at hu hv
    have lu := hu.length_eq
    have lv := hv.length_eq
    simp only [List.length_append, List.length_map, List.length_range] at lu lv
    obtain ⟨-, l0, r0⟩ := sides_at (V := V) (x := x) hr (j := j) (e := 0) (by omega) (by omega)
    obtain ⟨-, l1, r1⟩ := sides_at (V := V) (x := x) hr (j := j) (e := 1) (by omega) (by omega)
    rw [if_pos rfl] at r0
    rw [if_neg one_ne_zero] at r1
    have s0 := (a.2 (2 * j.val) (by omega)).2 (by omega)
    have s1 := a.2 (2 * j.val + 1) (by omega)
    simp only [gadgets.factors_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    refine spec_bind (slice_read l (by omega)) fun g eg => ?_
    refine spec_bind (alloc.vec.Vec.push_spec u _ (below_max (by omega))) fun u1 eu => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (slice_read l (by omega)) fun g1 eg1 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v1 ev => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [ei] at eg; rw [e2, e1] at eg1
    have hu1 : Serve V R p u1.val (left V) (B ++ (List.range (2 * j.val + 1)).map (roundBlind x r)) := by
      rw [eu, List.range_succ, List.map_append, ← List.append_assoc]
      exact List.rel_append hu (.cons ⟨(l0 ▸ eg ▸ s0.1 :), eg ▸ s0.2 trivial⟩ .nil)
    have hv1 : Serve V R p v1.val (right V) (B ++ (List.range (2 * j.val + 1)).map (roundBlind x r)) := by
      rw [ev, List.range_succ, List.map_append, ← List.append_assoc]
      exact List.rel_append hv (.cons ⟨(r0 ▸ eg1 ▸ s1.1.1 :), eg1 ▸ s1.1.2 trivial⟩ .nil)
    split_ifs with c
    · have c : i4.val ≠ l.val.length := fun h => by simp [UScalar.eq_equiv, h] at c
      have s2 := s1.2 (by omega)
      step as ⟨i6, e6⟩
      refine spec_bind (slice_read l (by omega)) fun g2 eg2 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec u1 _ (below_max (by simp [eu]; omega))) fun u2 eu2 => ?_
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      refine spec_bind (slice_read l (by omega)) fun g3 eg3 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec v1 _ (below_max (by simp [ev]; omega))) fun v2 ev2 => spec.ret ⟨_, rfl, ?_⟩
      rw [e6] at eg2; rw [e8, e7] at eg3
      dsimp only
      rw [show min (2 * (j.val + 1)) (x.len r - 1) = 2 * j.val + 1 + 1 by omega, eu2, ev2, List.range_succ, List.map_append,
        ← List.append_assoc]
      exact ⟨List.rel_append hu1 (.cons ⟨(l1 ▸ eg2 ▸ s0.1 :), eg2 ▸ s0.2 trivial⟩ .nil),
        List.rel_append hv1 (.cons ⟨(r1 ▸ eg3 ▸ s2.1 :), eg3 ▸ s2.2 trivial⟩ .nil)⟩
    · have c : i4.val = l.val.length := by simpa [UScalar.eq_equiv] using c
      refine spec.ret ⟨_, rfl, ?_⟩
      dsimp only
      rw [show min (2 * (j.val + 1)) (x.len r - 1) = 2 * j.val + 1 by omega]
      exact ⟨hu1, hv1⟩
  · rintro it it' ⟨u, v⟩ e h
    simp only [gadgets.factors_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show min (2 * m.val) (x.len r - 1) = x.len r - 1 by omega] at h
    exact spec.ret ⟨_, rfl, h⟩
omit T in
theorem joined_spec {l : Slice gadgets.Segment} {x : Cmp} (hr : r < 5) (a : SegsAre V R p l.val (V.segs x r) False)
    (hu : Means V R p u (x.len r - 1) fun t => let β := roundBlind x r t; V.both β (left V β) (right V β))
    (hc : c + 4 * (x.len r - 1) < 2 ^ 31) : gadgets.joined p l u ⦃ z =>
      Go V R p z.2 ls [] h c (4 * (x.len r - 1)) ∧ SegsAre V R z.2 z.1.val (V.segs x (r + 1)) False ⦄ := by
  have len : l.val.length = x.len r := a.1.trans (segs_length x r)
  have sl := segs_length (V := V) x r
  have le := len_le x r
  have nl : (V.segs x (r + 1)).length = (x.len r + 1) / 2 := by rw [View.segs, round_length, sl]
  unfold gadgets.joined gadgets.joined_loop
  step as ⟨d, hd⟩
  step as ⟨m, hm⟩
  have hm : m.val = x.len r / 2 := by simpa [len] using hm
  refine spec_bind (index_loop _ (fun k (z : program.Program × alloc.vec.Vec gadgets.Segment) =>
      Go V R p z.1 ls [] h c (4 * k) ∧ z.2.val.length = k ∧ ∀ t < k, IsL V R z.1 z.2.val[t]!.below ((V.segs x (r + 1)).getD t 0).1 ∧
        (2 * t + 2 ≠ x.len r → IsL V R z.1 z.2.val[t]!.equal ((V.segs x (r + 1)).getD t 0).2))
    (fun z => Go V R p z.1 ls [] h c (4 * m.val) ∧ z.2.val.length = m.val ∧ ∀ t < m.val,
      IsL V R z.1 z.2.val[t]!.below ((V.segs x (r + 1)).getD t 0).1 ∧
        (2 * t + 2 ≠ x.len r → IsL V R z.1 z.2.val[t]!.equal ((V.segs x (r + 1)).getD t 0).2)) _ _ _ (by simp)
    ⟨Go.refl s, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro j it it' ⟨q, v⟩ hj e ⟨go, lv, hv⟩
    dsimp only at go lv hv
    have s' := go.st0
    obtain ⟨b0, l0, r0⟩ := sides_at (V := V) (x := x) hr (j := j) (e := 0) (by omega) (by omega)
    obtain ⟨b1, l1, r1⟩ := sides_at (V := V) (x := x) hr (j := j) (e := 1) (by omega) (by omega)
    have get := round_get (V := V) x (.ofNat 5 r) (V.segs x r) 0 j (by omega)
    rw [Nat.zero_add, sl] at get
    simp only [gadgets.joined_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, program.Wire.times, Std.lift]
    step as ⟨i, ei⟩
    refine spec_bind (slice_read l (by omega)) fun g eg => ?_
    step as ⟨i1, e1⟩
    refine spec_bind (m_at s'.good.toFormed (hu.mono go.later) (by omega)) fun w ⟨hw, _⟩ => ?_
    rw [ei] at eg; rw [e1] at hw
    refine spec_bind (m_sum s' (n := 2) (x := fun _ => 1) (X := fun k => if k = 0 then ((V.segs x r).getD (2 * j.val) 0).1 else
      V.both (roundBlind x r (2 * j.val)) (left V (roundBlind x r (2 * j.val))) (right V (roundBlind x r (2 * j.val)))) rfl
      (fun k hk => ?_) (by omega)) fun ⟨lo, q1⟩ ⟨g1, m1, _⟩ => ?_
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨fp_one, (eg ▸ (a.2 _ (by omega)).1.1 :).mono go.later⟩
      · exact ⟨fp_one, hw⟩
    simp only [Std.uncurry_apply_pair]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (Pₘ := fun y => 2 * j.val + 2 ≠ x.len r → IsL V R q1 y ((V.segs x (r + 1)).getD j 0).2) ?_ fun eq heq => ?_
    · split_ifs with c
      · have c : i3.val ≠ l.val.length := fun h => by simp [UScalar.eq_equiv, h] at c
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        refine spec_mono (m_at g1.st0.good.toFormed (hu.mono (go.later.trans g1.later)) (by omega)) fun y ⟨hy, _⟩ ne => ?_
        rw [e5, e4] at hy
        rw [View.segs, get, if_neg ne]
        dsimp only at hy ⊢
        rwa [l1, r1, b1] at hy
      · have c : i3.val = l.val.length := by simpa [UScalar.eq_equiv] using c
        exact spec.ret fun ne => absurd (by omega) ne
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v' e' => spec.ret ⟨_, rfl, ?_, ?_, fun t ht => ?_⟩
    · exact Go.of0 (go.later.trans g1.later) g1.st0 (by omega)
    · simp [e', lv]
    dsimp only
    by_cases et : t = j.val
    · subst et
      rw [show v'.val[j.val]! = ⟨lo, eq⟩ by rw [e', ← lv]; simp]
      refine ⟨?_, heq⟩
      rw [Nat.add_zero] at l0 r0 b0
      simp only [sum_range_succ, sum_range_zero, zero_add, one_smul, if_true, one_ne_zero, if_false] at m1
      rw [View.segs, get]
      rwa [l0, r0, b0] at m1
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      exact ⟨(hv t (by omega)).1.mono g1.later, fun ne => ((hv t (by omega)).2 ne).mono g1.later⟩
  · rintro it it' ⟨q, v⟩ e hv
    simp only [gadgets.joined_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hv⟩
  rintro ⟨q, v⟩ ⟨go, lv, hv⟩
  dsimp only at go lv hv
  simp only [Std.uncurry_apply_pair]
  step as ⟨o, ho⟩
  have ho : o.val = x.len r % 2 := by simpa [len] using ho
  split_ifs with c
  · have c : o.val = 1 := congrArg UScalar.val c
    step as ⟨i3, e3⟩
    have e3 : i3.val = 2 * m.val := by simp only [Slice.len_val, Slice.length, len] at e3; omega
    refine spec_bind (slice_read l (by omega)) fun g eg => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega))) fun v' e' => ?_
    have lv' : v'.val.length = m.val + 1 := by simp [e', lv]
    refine spec.ret ⟨go.weaken (by omega), by rw [lv', nl]; omega, fun t ht => ?_⟩
    dsimp only at ht ⊢
    by_cases et : t = m.val
    · subst et
      rw [show v'.val[m.val]! = g by rw [e', ← lv]; simp, eg, e3, View.segs, round_last x _ _ 0 _ (by omega)]
      exact ⟨⟨(a.2 _ (by omega)).1.1.mono go.later, nofun⟩, fun h => by omega⟩
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      exact ⟨⟨(hv t (by omega)).1, nofun⟩, fun _ => ⟨(hv t (by omega)).2 (by omega), nofun⟩⟩
  · have c : o.val ≠ 1 := fun h => c (UScalar.eq_of_val_eq h)
    refine spec.ret ⟨go.weaken (by omega), by rw [lv, nl]; omega, fun t ht => ?_⟩
    dsimp only at ht ⊢
    exact ⟨⟨(hv t (by omega)).1, nofun⟩, fun _ => ⟨(hv t (by omega)).2 (by omega), nofun⟩⟩
omit T s in
theorem round_products_spec {k : Usize} (hk : 0 < k.val) : gadgets.round_products k ⦃ y => y.val = k.val - 1 ⦄ := by
  have e : (k &&& 1#usize).val = k.val % 2 := by rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  unfold gadgets.round_products
  simp only [Std.lift, bind_tc_ok]
  split_ifs with c d
  · step*
  · have : k.val % 2 ≠ 0 := fun h => d (UScalar.eq_of_val_eq (e.trans h))
    step*
  · have : ¬ 2 ≤ k.val := c
    step*
omit T s in
theorem take_step {α β : Type} {l : List α} {i : ℕ} (hi : i < l.length) (f : α → List β) :
    (l.take (i + 1)).flatMap f = (l.take i).flatMap f ++ f l[i] ∧ (l.take (i + 1)).flatMap f <+: l.flatMap f := by
  refine ⟨by rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton], ?_⟩
  conv_rhs => rw [← List.take_append_drop (i + 1) l, List.flatMap_append]
  exact List.prefix_append _ _
theorem round_spec (a : CmpsAre V R p C cs r True) (hr : r < 5) (hm : MasksAt V p m total first used)
    (hb : (cs.flatMap fun x => (List.range (x.len r - 1)).map fun t => V.k.blindNo (roundBlind x r t)) =
      List.range' (first + used) n) (hn : used + n ≤ total) (hp : ls ++ roundTies cs r <+: plan V)
    (hc : c + (12 * n + 18) < 2 ^ 31) :
    C.round p m ⦃ z => Go V R p z.2.1 ls (roundTies cs r) h c (12 * n + 18) ∧ CmpsAre V R z.2.1 z.1 cs (r + 1) False ∧
      MasksAt V z.2.1 z.2.2 total first (used + n) ⦄ := by
  set B := cs.flatMap (blindsOf r) with hB
  have no : B.map V.k.blindNo = List.range' (first + used) n := by
    rw [← hb, hB, List.map_flatMap]; simp only [blindsOf, List.map_map]; rfl
  have len : B.length = n := by simpa using congrArg List.length no
  let β (i : ℕ) : Blind := B.getD i (.gram 0)
  have at' {i} (hi : i < n) : B[i]? = some (β i) := by simp [β, List.getD, List.getElem?_eq_getElem (len ▸ hi)]
  have rt : roundTies cs r = ties n fun i => .blind (β i) := by
    refine Eq.trans ?_ (map_range_eq (f := fun b => Lab.tie (.blind b)) len fun i b e => ?_).symm
    · rw [roundTies, hB, List.map_flatMap]; simp only [ties, blindsOf, List.map_map]; rfl
    · rw [at' (len ▸ (List.getElem?_eq_some_iff.1 e).1)] at e; cases e; rfl
  have sum (i) (hi : i < n) : V.blinded (β i) = left V (β i) + right V (β i) := by
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 (List.mem_of_getElem? (at' hi))
    obtain ⟨t, -, e⟩ := List.mem_map.1 hx
    rw [← e]; rfl
  have wired {l : List U32} {f} (w : Serve V R p l f B) : Wired V R p l n (fun i => f (β i)) True :=
    ⟨w.length_eq.trans len, fun i hi => by
      have := w.get (w.length_eq.trans len ▸ hi) (len ▸ hi)
      rw [List.get_eq_getElem, List.get_eq_getElem, (List.getElem?_eq_some_iff.1 (at' hi)).2, ← getElem!_pos] at this
      exact ⟨this.1, fun _ => this.2⟩⟩
  have cl := a.length_eq
  rw [rt] at hp ⊢
  unfold gadgets.Comparisons.round gadgets.Comparisons.round_loop0 gadgets.Comparisons.round_loop1
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
      Serve V R p z.1.val (left V) ((cs.take k).flatMap (blindsOf r)) ∧ Serve V R p z.2.val (right V) ((cs.take k).flatMap (blindsOf r)))
    (fun z => Serve V R p z.1.val (left V) B ∧ Serve V R p z.2.val (right V) B) _ _ _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨xs, ys⟩ hi e ⟨hx, hy⟩
    have lt : i.val < cs.length := cl ▸ hi
    obtain ⟨e1, pre⟩ := take_step lt (blindsOf r)
    have := pre.length_le
    rw [e1, List.length_append, len, blindsOf, List.length_map, List.length_range] at this
    simp only [gadgets.Comparisons.round_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_read _ hi) fun l el => ?_
    refine spec_bind (factors_spec' (l := l.deref) hr (deref_val l ▸ el ▸ (a.get (List.getElem?_eq_getElem lt)).2) hx hy (by omega))
      fun ⟨xs', ys'⟩ h' => spec.ret ⟨_, rfl, e1 ▸ h'⟩
  · rintro it it' ⟨xs, ys⟩ e h'
    simp only [gadgets.Comparisons.round_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show (alloc.vec.Vec.len C.lists).val = cs.length from cl, List.take_length] at h'
    exact spec.ret ⟨_, rfl, h'⟩
  rintro ⟨xs, ys⟩ ⟨hx, hy⟩
  have xl : (alloc.vec.Vec.len xs).val = n := (wired hx).1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (take_spec s.good.toFormed hm (xl ▸ hn)) fun ⟨tk, m'⟩ ⟨ht, hm'⟩ => ?_
  rw [xl] at ht hm'
  refine spec_bind (m_list s (l := xs.deref) (deref_val xs ▸ wired hx) (by omega)) fun ⟨x, p1⟩ ⟨g1, m1, r1⟩ => ?_
  refine spec_bind (m_list g1.st0 (l := ys.deref) (deref_val ys ▸ (wired hy).mono g1.later) (by omega)) fun ⟨y, p2⟩ ⟨g2, m2, r2⟩ => ?_
  have l2 := g1.later.trans g2.later
  have names : Names V p tk n fun i => .mask (.blind (β i)) := FreeAt.blinds ht fun i hi =>
    ⟨(T.shows hp (mem_ties.2 ⟨i, hi, rfl⟩)).1, by
      have := congrArg (·[i]?) no
      simpa [at' hi, hi] using this⟩
  refine spec_bind (and_ties T g2.st0 (m1.mono g2.later) m2 ((r1 trivial).mono m1.valid g2.later) (r2 trivial) (names.mono l2) hp sum
    (by omega)) fun ⟨pr, p3⟩ ⟨g3, m3⟩ => ?_
  dsimp only at g1 g2 g3 m3 hm'
  have l3 := l2.trans g3.later
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec gadgets.Segment) × program.Program × Usize) =>
      z.2.2.val = ((cs.take k).flatMap (blindsOf r)).length ∧
      Go V R p3 z.2.1 (ls ++ ties n fun i => .blind (β i)) [] h (c + (n + 1) + (n + 1) + (6 * n + 16)) (4 * z.2.2.val) ∧
      z.1.val.length = cs.length ∧ ∀ i x, cs[i]? = some x →
        SegsAre V R z.2.1 z.1.val[i]!.val (V.segs x (if i < k then r + 1 else r)) False)
    (fun z => Go V R p3 z.2 (ls ++ ties n fun i => .blind (β i)) [] h (c + (n + 1) + (n + 1) + (6 * n + 16)) (4 * n) ∧
      CmpsAre V R z.2 ⟨z.1⟩ cs (r + 1) False) _ _ _ (by simp)
    ⟨rfl, Go.refl g3.st, cl, fun i x e => ((a.get e).2.mono l3).weaken⟩ ?_ ?_) ?_
  · rintro i it it' ⟨v, q, nx⟩ hi e ⟨hn', go, lv, hv⟩
    dsimp only at hn' go lv hv
    have lt : i.val < cs.length := cl ▸ hi
    obtain ⟨e1, pre⟩ := take_step lt (blindsOf r)
    have le := pre.length_le
    have bl : (blindsOf r cs[i.val]).length = cs[i.val].len r - 1 := by simp [blindsOf]
    rw [e1, List.length_append, len, bl, ← hn'] at le
    have sg := hv i _ (List.getElem?_eq_getElem lt)
    rw [if_neg (lt_irrefl _)] at sg
    have ll := sg.1.trans (segs_length _ r)
    simp only [gadgets.Comparisons.round_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_read _ (lv ▸ lt)) fun l el => ?_
    refine spec_bind (round_products_spec (k := alloc.vec.Vec.len l) (el ▸ (len_le _ r).1.trans_eq ll.symm)) fun k hk => ?_
    have hk : k.val = cs[i.val].len r - 1 := by rw [hk, ← ll, el]; rfl
    refine spec_bind (vec_read _ (lv ▸ lt)) fun l' el' => ?_
    have fit : nx.val + k.val ≤ Usize.max := (below_max (by omega)).le
    step as ⟨j, hj⟩
    refine spec_bind (m_slice go.st0.good.toFormed (m3.mono go.later) (by omega) (by omega)) fun w ⟨hw, _⟩ => ?_
    rw [show j.val - nx.val = cs[i.val].len r - 1 by omega] at hw
    refine spec_bind (joined_spec go.st0 (l := l'.deref) hr (deref_val l' ▸ el' ▸ sg) (hw.ext fun t ht => ?_) (by omega))
      fun ⟨l2, q'⟩ ⟨g', hs'⟩ => ?_
    · have : B[nx.val + t]? = some (roundBlind cs[i.val] r t) := by
        obtain ⟨z, hz⟩ := pre
        rw [hB, ← hz, e1, List.append_assoc, List.getElem?_append_right (by omega), hn', Nat.add_sub_cancel_left,
          List.getElem?_append_left (by omega)]
        simp [blindsOf, ht]
      rw [at' (by omega)] at this
      rw [Option.some.inj this]
    refine spec_bind (alloc.vec.Vec.index_mut_slice_index v i ▸ vec_cell v (lv ▸ lt)) fun ⟨_, back⟩ ⟨_, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨j', hj'⟩
    refine ⟨_, rfl, ?_, ?_, ?_, fun t x ht => ?_⟩ <;> dsimp only at hb g' hs' ⊢
    · rw [e1, List.length_append, bl]; omega
    · exact Go.of0 (go.later.trans g'.later) g'.st0 (by omega)
    · rw [hb, List.length_set, lv]
    rw [hb, get_set]
    by_cases et : i.val = t
    · subst et
      rw [List.getElem?_eq_getElem lt] at ht; cases ht
      rwa [if_pos ⟨rfl, lv ▸ lt⟩, if_pos (Nat.lt_succ_self _)]
    · rw [if_neg fun h => et h.1, show (if t < i.val + 1 then r + 1 else r) = if t < i.val then r + 1 else r from
        if_congr (by omega) rfl rfl]
      exact (hv t x ht).mono g'.later
  · rintro it it' ⟨v, q, nx⟩ e ⟨hn', go, lv, hv⟩
    simp only [gadgets.Comparisons.round_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show (alloc.vec.Vec.len C.lists).val = cs.length from cl] at hn' hv
    rw [List.take_length, len] at hn'
    refine spec.ret ⟨_, rfl, hn' ▸ go, List.forall₂_of_length_eq_of_get lv fun i h1 h2 => ?_⟩
    have := hv i _ (List.getElem?_eq_getElem h2)
    rwa [if_pos h2, getElem!_pos v.val i h1] at this
  rintro ⟨v, q⟩ ⟨go, hv⟩
  exact spec.ret ⟨Go.of (l3.trans go.later) go.st0 (by omega), hv, hm'.mono (l3.trans go.later)⟩
end Refine.MoulinUnaided.Prog
