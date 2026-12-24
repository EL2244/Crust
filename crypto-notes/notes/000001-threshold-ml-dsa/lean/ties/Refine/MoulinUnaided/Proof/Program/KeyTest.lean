import Refine.MoulinUnaided.Proof.Program.Trits
/-! # src/keygen/program.rs: the key test -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable {V : View} {R : Run} {p p' : program.Program} {ls : List Lab} {h c k : ℕ} {kt : keygen.program.KeyTest}

/-- The n values from place o on have returned, and are those of the labels f. -/
def Back (V : View) (R : Run) (p : program.Program) (o n : ℕ) (f : ℕ → Lab) : Prop :=
  ∀ i < n, o + i < p.values.val.length ∧ R.vals (o + i) = V.sh (f i)
theorem Back.mono {o n f} (a : Back V R p o n f) (l : Later R p p') : Back V R p' o n f :=
  fun i hi => ⟨(a i hi).1.trans_le l.values.length_le, (a i hi).2⟩
abbrev cand (c : Fin 6) : NumId := .cand (.key c)
def CandsAre (V : View) (R : Run) (p : program.Program) (l : List program.Wires) (k : ℕ) : Prop := l.length = k ∧
  ∀ c : Fin 6, c.val < k → Means V R p l[c.val]! (2 * 22) (bitOf V (cand c)) ∧ Rdys p l[c.val]! ∧ InRow l[c.val]!
def PairsAre (V : View) (R : Run) (p : program.Program) (l : List program.Wires) (k : ℕ) : Prop := l.length = k ∧
  ∀ c : Fin 6, c.val < k → Means V R p l[c.val]! 22 (pairOf V (cand c))
theorem CandsAre.mono {l} (a : CandsAre V R p l k) (e : Later R p p') : CandsAre V R p' l k :=
  ⟨a.1, fun c hc => let ⟨x, y, z⟩ := a.2 c hc; ⟨x.mono e, y.mono x.valid e, z⟩⟩
theorem PairsAre.mono {l} (a : PairsAre V R p l k) (e : Later R p p') : PairsAre V R p' l k := ⟨a.1, fun c hc => (a.2 c hc).mono e⟩
theorem snoc_get {α : Type} [Inhabited α] {l : List α} {w : α} {P : ℕ → α → Prop} (hl : l.length = k) {i : ℕ} (hi : i < k + 1)
    (old : i < k → P i l[i]!) (new : P k w) : P i (l ++ [w])[i]! := by
  by_cases e : i = k
  · subst e; rwa [show (l ++ [w])[i]! = w by rw [← hl]; simp]
  · rw [prefix_get (List.prefix_append l [w]) (by omega)]; exact old (by omega)
theorem ofNat_lt {n a : ℕ} [NeZero n] (h : a < n) : Fin.ofNat n a = ⟨a, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
theorem each_succ (n : ℕ) (f : ℕ → List Lab) : each (n + 1) f = each n f ++ f n := by simp [each, List.range_succ]
theorem each_prefix {n m : ℕ} (f : ℕ → List Lab) (e : n ≤ m) : each n f <+: each m f := by
  induction e with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (each_succ _ f ▸ List.prefix_append _ _)
theorem prefix_of {ms ms' : List Lab} {l} (hp : ls ++ ms' <+: l) (e : ms <+: ms') : ls ++ ms <+: l :=
  ((List.prefix_append_right_inj ls).2 e).trans hp
theorem num_val (x : Fin 6) : ∑ j ∈ range 44, (2 : Fp) ^ j • bitOf V (cand x) j = (V.num (cand x)).val := by
  rw [sum_range, ← (finProdFinEquiv (m := 22) (n := 2)).sum_comp, MoulinUnaided.Box.Num.val]
  refine sum_congr rfl fun a _ => ?_
  have := a.2.2
  rw [finProdFinEquiv_apply_val, bitOf, Ord.ofNat_eq (n := 22) a.1 (by omega), Ord.ofNat_eq a.2 (by omega), add_comm]; rfl
theorem two_first : ∀ (b : Fin 6 → Bool) (f s : Fin 7), (∀ i : Fin 6, i.val = f.val → b i) → (∀ i : Fin 6, i.val < f.val → ¬ b i) →
    (∀ i : Fin 6, i.val = s.val → f < s ∧ b i) → (∀ i : Fin 6, f.val < i.val → i.val < s.val → ¬ b i) →
    if s = 6 then ((List.finRange 6).filter b).length < 2 else 2 ≤ ((List.finRange 6).filter b).length ∧
      (((List.finRange 6).filter b).getD 0 0).val = f.val ∧ (((List.finRange 6).filter b).getD 1 0).val = s.val := by
  decide +kernel
theorem goods_iff (hk : V.k = .keygen) :
    V.Goods ↔ (∀ c, V.sh (.good (.key c)) = 0 ∨ V.sh (.good (.key c)) = 1) ∧ 2 ≤ V.goods.length :=
  ⟨fun a => ⟨fun c => a.1 _ hk, a.2 hk⟩, fun a => ⟨fun c hc => by
    cases c
    · simp [Cand.Uses, Kind.Block, hk] at hc
    · exact a.1 _, fun _ => a.2⟩⟩
/-- The pairs' ties of key generation. -/
abbrev candTies (n : ℕ) : List Lab := each n fun c => pairTies (cand (.ofNat _ c))
abbrev goodLabs : List Lab := (List.finRange 6).map fun c => .good (.key c)

variable [Ext]
theorem six : placement.KEY_CANDIDATES.val = 6 := by unfold placement.KEY_CANDIDATES; rfl
theorem cand_bits : moulin_core.dist.CANDIDATE_BITS.val = 44 := by unfold moulin_core.dist.CANDIDATE_BITS; rfl
variable (T : Told V R) (s : St V R p ls h c)
include T s
theorem test_new {pl} (hl : PlacementIs V.k pl) (hk : V.k = .keygen) (sound : Bool) (hc : c + 2 ^ 16 < 2 ^ 31) :
    keygen.program.KeyTest.new p pl sound ⦃ y => Go V R p y.2.1 ls [] h c (2 ^ 16) ∧
      (y.2.2 = true ↔ sound = true ∧ ∀ x : Fin 6, ∀ j < 44, Sq (V.sq (.bit (cand x) (.ofNat _ (j / 2)) (.ofNat _ j)))) ∧
      (y.2.2 = true → CandsAre V R y.2.1 y.1.candidates.val 6) ∧ y.1.pairs.val = [] ∧ y.1.ranges.lists.val = [] ∧
      y.1.tests.lists.val = [] ⦄ := by
  unfold keygen.program.KeyTest.new keygen.program.KeyTest.new_loop
  refine spec_bind (index_loop _ (fun k (y : program.Program × Bool × alloc.vec.Vec program.Wires) =>
      Go V R p y.1 ls [] h c (200 * k) ∧ y.2.2.val.length = k ∧ (y.2.1 = true ↔ sound = true ∧ ∀ x : Fin 6, x.val < k →
        ∀ j < 44, Sq (V.sq (.bit (cand x) (.ofNat _ (j / 2)) (.ofNat _ j)))) ∧ (y.2.1 = true → CandsAre V R y.1 y.2.2.val k))
    (fun y => Go V R p y.1 ls [] h c (200 * 6) ∧ (y.2.1 = true ↔ sound = true ∧ ∀ x : Fin 6,
        ∀ j < 44, Sq (V.sq (.bit (cand x) (.ofNat _ (j / 2)) (.ofNat _ j)))) ∧ (y.2.1 = true → CandsAre V R y.1 y.2.2.val 6))
    _ _ _ (by simp) ⟨Go.refl s, rfl, by simp, fun _ => ⟨rfl, by simp⟩⟩ ?_ ?_) ?_
  · rintro i it it' ⟨p1, b, v⟩ hi e ⟨g, len, iff, a⟩
    rw [six] at hi
    dsimp only at g len iff a
    simp only [keygen.program.KeyTest.new_loop.body, e, bind_tc_ok]
    refine spec_bind (candidate_bits_spec T.valid hl g.st0.good g.st0.oneAt hk hi (g.st0.room (by omega))) ?_
    rintro ⟨sl, p2⟩ ⟨q, names⟩
    have g2 := g.st0.quiet q.quiet
    refine spec_bind (bits_spec T g2.st0 names b (by omega)) ?_
    rintro ⟨w, p3, b'⟩ ⟨g3, rdy, row, iff', mean⟩
    dsimp only at g2 g3 rdy row iff' mean
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' ev => spec.ret ⟨_, rfl,
      .of0 ((g.later.trans g2.later).trans g3.later) g3.st0 (by omega), by simp [ev, len], ?_, fun z => ?_⟩
    · show b' = true ↔ _
      rw [iff', iff, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨x, y⟩ a ha => ?_, fun x => ⟨fun a ha => x a (by omega), x ⟨i, hi⟩ (by simp)⟩⟩
      by_cases e : a.val = i.val
      · obtain rfl : a = ⟨i, hi⟩ := Fin.ext e
        exact y
      · exact x a (by omega)
    · obtain ⟨z1, z2⟩ := iff'.1 z
      have old := (a z1).mono (g2.later.trans g3.later)
      refine ⟨by simp [ev, len], fun x hx => ?_⟩
      show _ ∧ _ ∧ InRow v'.val[x.val]!
      rw [ev]
      by_cases e : x.val = i.val
      · obtain rfl : x = ⟨i, hi⟩ := Fin.ext e
        rw [show (v.val ++ [w])[i.val]! = w by rw [← len]; simp]
        exact ⟨mean z2, rdy, row⟩
      · rw [prefix_get (List.prefix_append _ [w]) (by omega)]; exact old.2 x (by omega)
  · rintro it it' ⟨p1, b, v⟩ e ⟨g, len, iff, a⟩
    rw [six] at g iff a
    simp only [keygen.program.KeyTest.new_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, g, by simpa using iff, a⟩
  · rintro ⟨p1, b, v⟩ ⟨g, iff, a⟩
    simp only [gadgets.Comparisons.new, bind_tc_ok]
    exact spec.ret ⟨g.weaken (by norm_num), iff, a, rfl, rfl, rfl⟩
theorem test_pairs {m} (hk : V.k = .keygen) (a : CandsAre V R p kt.candidates.val 6) (none : kt.pairs.val = [])
    (hm : MasksAt V p m 649 30984 0) (hp : ls ++ candTies 6 <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    keygen.program.KeyTest.impl.pairs kt p m ⦃ y => Go V R p y.2.1 ls (candTies 6) h c (2 ^ 16) ∧
      MasksAt V y.2.1 y.2.2 649 30984 132 ∧ ∃ v, y.1 = { kt with pairs := v } ∧ PairsAre V R y.2.1 v.val 6 ⦄ := by
  unfold keygen.program.KeyTest.impl.pairs keygen.program.KeyTest.impl.pairs_loop
  refine index_loop _ (fun k (y : keygen.program.KeyTest × program.Program × gadgets.Masks) =>
      Go V R p y.2.1 ls (candTies k) h c (256 * k) ∧ MasksAt V y.2.1 y.2.2 649 30984 (22 * k) ∧
        ∃ v, y.1 = { kt with pairs := v } ∧ PairsAre V R y.2.1 v.val k) _
    _ _ _ (by simp) ⟨Go.refl s, hm, kt.pairs, rfl, by simp [none], by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, p1, m1⟩ hi e ⟨g, hm1, v, rfl, b⟩
    rw [six] at hi
    dsimp only at g hm1 b
    simp only [keygen.program.KeyTest.impl.pairs_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    rw [cand_bits] at hn
    refine spec_bind (take_spec g.st.good.toFormed hm1 (by omega)) ?_
    rintro ⟨tk, m2⟩ ⟨free, hm2⟩
    refine spec_bind (vec_read _ (by rw [a.1]; exact hi)) ?_
    rintro _ rfl
    obtain ⟨x, y, z⟩ := (a.mono g.later).2 ⟨i, hi⟩ hi
    have ei : Fin.ofNat 6 i.val = ⟨i, hi⟩ := Ord.ofNat_eq _ (Nat.mod_eq_of_lt hi)
    rw [show n.val = 22 by omega] at free hm2
    refine spec_bind (bit_pairs_spec T g.st (x := cand ⟨i, hi⟩) x y z (FreeAt.blinds free fun j hj => ⟨hk, ?_⟩) ?_ (by omega)) ?_
    · simp only [Kind.blindNo, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt hj]
    · rw [List.append_assoc, ← ei, ← each_succ]; exact prefix_of hp (each_prefix _ hi)
    rintro ⟨w, p2⟩ ⟨g2, hw⟩
    have lv := b.1
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' ev => spec.ret ⟨_, rfl, .of (g.later.trans g2.later)
      (by rw [candTies, each_succ, ei, ← List.append_assoc]; exact g2.st) (by omega), hm2.mono g2.later, v', rfl, by simp [ev, lv], fun x hx => ?_⟩
    rw [ev]
    by_cases e : x.val = i.val
    · obtain rfl : x = ⟨i, hi⟩ := Fin.ext e
      rw [show (v.val ++ [w])[i.val]! = w by rw [← lv]; simp]; exact hw
    · rw [prefix_get (List.prefix_append _ [w]) (by omega)]; exact ((b.mono g2.later).2 x (by omega))
  · rintro it it' ⟨_, p1, m1⟩ e ⟨g, hm1, b⟩
    rw [six] at g hm1 b
    simp only [keygen.program.KeyTest.impl.pairs_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, g.weaken (by norm_num), hm1, b⟩
theorem test_ranges (a : CandsAre V R p kt.candidates.val 6) (b : PairsAre V R p kt.pairs.val 6)
    (rdy : ∀ x : Fin 6, Rdys p kt.pairs.val[x.val]!) (none : kt.ranges.lists.val = []) (hc : c + 2 ^ 16 < 2 ^ 31) :
    kt.compare_with_p p ⦃ y => Go V R p y.2 ls [] h c (2 ^ 16) ∧ ∃ C, y.1 = { kt with ranges := C } ∧
      CmpsAre V R y.2 C keyRanges 0 True ⦄ := by
  unfold keygen.program.KeyTest.compare_with_p keygen.program.KeyTest.compare_with_p_loop
  refine index_loop _ (fun k (y : keygen.program.KeyTest × program.Program) => Go V R p y.2 ls [] h c (512 * k) ∧
      ∃ C, y.1 = { kt with ranges := C } ∧ CmpsAre V R y.2 C (keyRanges.take k) 0 True) _
    _ _ _ (by simp) ⟨Go.refl s, kt.ranges, rfl, by simp [CmpsAre, none]⟩ ?_ ?_
  · rintro i it it' ⟨_, p1⟩ hi e ⟨g, C, rfl, hC⟩
    rw [six] at hi
    dsimp only at g hC
    simp only [keygen.program.KeyTest.compare_with_p_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_read _ (by rw [a.1]; exact hi)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ (by rw [b.1]; exact hi)) ?_
    rintro _ rfl
    refine spec_bind p_spec fun P hP => ?_
    obtain ⟨x, y, -⟩ := (a.mono g.later).2 ⟨i, hi⟩ hi
    refine spec_bind (push_spec T g.st0 hC (by simp [keyRanges]; try omega) (x := cand ⟨i, hi⟩) (y := .good (.key ⟨i, hi⟩)) x y
      ((b.mono g.later).2 ⟨i, hi⟩ hi) ((rdy ⟨i, hi⟩).mono (b.2 ⟨i, hi⟩ hi).valid g.later) (by rw [hP]; show Moulin.P < 4 ^ 22; decide)
      (by rw [hP]; rfl) (by omega)) ?_
    rintro ⟨C', p2⟩ ⟨g2, hC'⟩
    refine spec.ret ⟨_, rfl, .of0 (g.later.trans g2.later) g2.st0 (by omega), C', rfl, ?_⟩
    rwa [List.take_succ_eq_append_getElem (by simpa [keyRanges] using hi), show keyRanges[i.val]'(by simpa [keyRanges] using hi) =
      .good (.key ⟨i, hi⟩) by simp [keyRanges]]
  · rintro it it' ⟨_, p1⟩ e ⟨g, b⟩
    rw [six] at g b
    simp only [keygen.program.KeyTest.compare_with_p_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, g.weaken (by norm_num), b⟩
theorem test_open (a : CmpsAre V R p kt.ranges keyRanges 5 True) (hp : ls ++ goodLabs <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    kt.open_ranges p ⦃ y => Go V R p y.2 ls goodLabs h c (2 ^ 16) ∧ ∃ o, y.1 = { kt with in_range := o } ∧
      o.first.val = next V ls ⦄ := by
  unfold keygen.program.KeyTest.open_ranges keygen.program.KeyTest.open_ranges_loop
  refine spec_bind (wire_loop (V := V) (R := R) (p := p) (rdy := True) (X := fun i => V.less (.good (.key (.ofNat _ i)))) _ six rfl
    (fun v => (kt, v)) (fun i it it' v hi e len => ?_) fun it it' v e => ?_) ?_
  · simp only [keygen.program.KeyTest.open_ranges_loop.body, e, bind_tc_ok]
    refine spec_bind (result_spec a (x := .good (.key (.ofNat _ i))) ?_) fun w hw => ?_
    · rw [Ord.ofNat_eq ⟨i, hi⟩ (Nat.mod_eq_of_lt hi)]; simp [keyRanges, hi]
    · exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' ev => spec.ret ⟨v', w, rfl, ev, hw⟩
  · simp only [keygen.program.KeyTest.open_ranges_loop.body, e, bind_tc_ok]; rfl
  rintro _ ⟨v, rfl, hv⟩
  refine spec_bind (m_list s (l := v.deref) (X := fun i => V.less (.good (.key (.ofNat _ i)))) (by simpa using hv) (by omega)) ?_
  rintro ⟨w, p1⟩ ⟨g1, hw, r⟩
  refine spec_bind (show_spec T g1.st0 hw (r trivial) (by simp) hp (fun i l e => ?_) (by omega)) ?_
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have hi' : i < 6 := by simpa using hi
    beta_reduce
    rw [ofNat_lt hi']; simp [View.told]
  rintro ⟨o, p2⟩ ⟨g2, o1, -⟩
  exact spec.ret ⟨.of (g1.later.trans g2.later) g2.st (by omega), o, rfl, o1⟩
theorem test_masked (hk : V.k = .keygen) (a : CandsAre V R p kt.candidates.val 6) {x : program.Wires}
    (hx : Means V R p x 2 fun i => V.tested (.ofNat _ i)) (rx : Rdys p x)
    (back : Back V R p kt.in_range.first.val 6 fun i => .good (.key (.ofNat _ i))) (hp : ls ++ [.o 0, .o 1] <+: plan V)
    (hc : c + 2 ^ 16 < 2 ^ 31) : kt.open_masked p x ⦃ y => if V.Goods then y.1 = .Ok () ∧
      Go V R p y.2.2 ls [.o 0, .o 1] h c (2 ^ 16) ∧ ∃ ch o, y.2.1 = { kt with chosen := ch, masked := o } ∧
        (∀ i : Fin 2, ch.val[i.val]!.val = (V.goods.getD i 0).val) ∧ o.first.val = next V ls
      else y.1 = .Err (if ∀ c, V.sh (.good (.key c)) = 0 ∨ V.sh (.good (.key c)) = 1 then .FewCandidates else .OpenedValue) ⦄ := by
  unfold keygen.program.KeyTest.open_masked
  have run : p.opened_run kt.in_range.first placement.KEY_CANDIDATES ⦃ y => Fps y.val 6 fun i => V.sh (.good (.key (.ofNat _ i))) ⦄ :=
    spec_mono (opened_run_spec s.good.toFormed (by have := (back 5 (by decide)).1; rw [six]; omega)) fun y hy =>
      (six ▸ hy).congr fun i hi => (back i hi).2
  refine spec_bind run fun r hr => spec_bind (first_one_spec hr _ _) ?_
  rintro ⟨f, b⟩ ⟨b1, f1, f2, f3⟩
  refine spec_bind run fun r' hr' => ?_
  dsimp only at b1 f1 f2 f3
  step as ⟨i, hi⟩
  refine spec_bind (first_one_spec hr' _ _) ?_
  rintro ⟨t, b'⟩ ⟨b2, t1, t2, t3⟩
  dsimp only at b2 t1 t2 t3
  have bits : b' = true ↔ ∀ c, V.sh (.good (.key c)) = 0 ∨ V.sh (.good (.key c)) = 1 := by
    rw [b2, b1]
    exact ⟨fun z c => by have := z.2 c c.2; rwa [Ord.ofNat_val] at this, fun z => ⟨⟨rfl, fun _ _ => z _⟩, fun _ _ => z _⟩⟩
  have two := two_first (fun c => decide (V.sh (.good (.key c)) = 1)) ⟨f, by omega⟩ ⟨t, by omega⟩
    (fun j e => by have := (f2 (by simp at e; omega)).2; rw [← show j.val = f.val from e, Ord.ofNat_val] at this; simpa using this)
    (fun j e => by have := f3 j (by simp) e; rw [Ord.ofNat_val] at this; simpa using this)
    (fun j e => by
      have := t2 (by simp at e; omega); rw [← show j.val = t.val from e, Ord.ofNat_val] at this
      exact ⟨by show f.val < t.val; simp at e; omega, by simpa using this.2⟩)
    (fun j e e' => by have := t3 j (by simp at e; omega) e'; rw [Ord.ofNat_val] at this; simpa using this)
  refine spec_bind (formed_is b') ?_
  rintro _ rfl
  cases b'
  · have no := mt bits.2 (by simp)
    simp only [if_neg (mt (goods_iff hk).1 fun z => no z.1), if_neg no]
    refine spec_bind (branch_err error.Abort.OpenedValue) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
  have all := bits.1 rfl
  refine spec_bind (branch_ok ()) ?_
  rintro _ rfl
  by_cases few : t = placement.KEY_CANDIDATES
  · rw [if_pos (Fin.ext ((congrArg (·.val) few).trans six))] at two
    simp only [if_pos few, if_neg (mt (goods_iff hk).1 fun z => absurd z.2 (not_le.2 two)), if_pos all]
    exact spec.ret rfl
  have t6 : t.val < 6 := by have : t.val ≠ 6 := fun z => few (UScalar.eq_of_val_eq (z.trans six.symm)); omega
  rw [if_neg fun z => absurd (congrArg Fin.val z) t6.ne] at two
  have f6 : f.val < 6 := by have := (t2 t6).1; omega
  simp only [if_neg few, if_pos ((goods_iff hk).2 ⟨all, two.1⟩)]
  have num {p1 c1} (s1 : St V R p1 ls h c1) (l : Later R p p1) {j : Usize} (hj : j.val < 6) (hc : c1 + 200 < 2 ^ 31) :
      gadgets.numbers p1 kt.candidates.val[j.val]! moulin_core.dist.CANDIDATE_BITS ⦃ y => Go V R p1 y.2 ls [] h c1 200 ∧
        Rdys y.2 y.1 ∧ Means V R y.2 y.1 1 fun _ => (V.num (cand ⟨j, hj⟩)).val ⦄ := by
    obtain ⟨x, y, -⟩ := (a.mono l).2 ⟨j, hj⟩ hj
    refine spec_mono (numbers_spec T s1 (n := 1) (X := bitOf V (cand ⟨j, hj⟩)) (by rw [cand_bits]; decide) (by rw [cand_bits]; exact x) y (by rw [cand_bits]; omega))
      fun z ⟨g, r, m⟩ => ⟨g.weaken (by rw [cand_bits]; decide), r, m.ext fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp only [cand_bits, Nat.mul_zero, Nat.zero_add, num_val]
  refine spec_bind (vec_read _ (by rw [a.1]; exact f6)) ?_
  rintro _ rfl
  refine spec_bind (num s (.refl R p) f6 (by omega)) ?_
  rintro ⟨r0, p1⟩ ⟨g1, q0, h0⟩
  refine spec_bind (vec_read _ (by rw [a.1]; exact t6)) ?_
  rintro _ rfl
  refine spec_bind (num g1.st0 g1.later t6 (by omega)) ?_
  rintro ⟨r1, p2⟩ ⟨g2, q1, h1⟩
  step as ⟨sl, hsl⟩
  refine spec_bind (m_concat g2.st0 (h0.mono g2.later) h1 (n'' := 0) (Z := fun _ => 0) ((none_at (a := id) p2).has (by simp))
    (.inr ⟨rfl, by simp [hsl]⟩) (by omega)) ?_
  rintro ⟨r2, p3⟩ ⟨g3, h2, q2⟩
  have l3 := (g1.later.trans g2.later).trans g3.later
  refine spec_bind (m_combine g3.st0 (hx.mono l3) h2 fp_one fp_one (by omega)) ?_
  rintro ⟨mk, p4⟩ ⟨g4, h4, q4⟩
  refine spec_bind (show_spec T g4.st0 h4 (q4 (rx.mono hx.valid l3) (q2 (q0.mono h0.valid g2.later) q1 fun i hi => by
    simp [program.Wires.NONE] at hi)) rfl hp (fun i l e => ?_) (by omega)) ?_
  · have e0 : V.goods.getD 0 0 = ⟨f, f6⟩ := Fin.ext two.2.1
    have e1 : V.goods.getD 1 0 = ⟨t, t6⟩ := Fin.ext two.2.2
    rcases i with _ | _ | i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq,
      Option.some.injEq] at e <;> subst e
    · simp only [View.told, View.chosen, one_smul]
      rw [if_pos (by decide), show Fin.ofNat 2 0 = 0 from rfl]
      exact congrArg (fun z => V.tested 0 + (V.num (cand z)).val) e0
    · simp only [View.told, View.chosen, one_smul]
      rw [if_neg (by decide), if_pos (by decide), show Fin.ofNat 2 (0 + 1) = 1 from rfl]
      exact congrArg (fun z => V.tested 1 + (V.num (cand z)).val) e1
  rintro ⟨o, p5⟩ ⟨g5, o1, -⟩
  refine spec.ret ⟨rfl, .of ((l3.trans g4.later).trans g5.later) g5.st (by omega), _, o, rfl, fun i => ?_, o1⟩
  fin_cases i
  · exact two.2.1.symm
  · exact two.2.2.symm
variable {caps : Array U64 2#usize} (hcaps : ∀ i : Fin 2, caps.val[i.val]!.val = V.cap i)
  (back : Back V R p kt.masked.first.val 2 fun i => .o (.ofNat _ i))
include hcaps back
theorem test_ends (a : CandsAre V R p kt.candidates.val 6) (b : PairsAre V R p kt.pairs.val 6)
    (rdy : ∀ x : Fin 6, Rdys p kt.pairs.val[x.val]!) (ch : ∀ i : Fin 2, kt.chosen.val[i.val]!.val = (V.goods.getD i 0).val)
    (none : kt.tests.lists.val = []) (hc : c + 2 ^ 16 < 2 ^ 31) :
    kt.compare_with_ends p caps ⦃ y => Go V R p y.2 ls [] h c (2 ^ 16) ∧ ∃ C, y.1 = { kt with tests := C } ∧
      CmpsAre V R y.2 C keyCaps 0 True ⦄ := by
  unfold keygen.program.KeyTest.compare_with_ends keygen.program.KeyTest.compare_with_ends_loop
  refine index_loop _ (fun k (y : keygen.program.KeyTest × program.Program) => Go V R p y.2 ls [] h c (1024 * k) ∧
      ∃ C, y.1 = { kt with tests := C } ∧ CmpsAre V R y.2 C (keyCaps.take (2 * k)) 0 True) _
    _ _ _ (by simp) ⟨Go.refl s, kt.tests, rfl, by simp [CmpsAre, none]⟩ ?_ ?_
  · rintro i it it' ⟨_, p1⟩ hi e ⟨g, C, rfl, hC⟩
    replace hi : i.val < 2 := hi
    dsimp only at g hC
    simp only [keygen.program.KeyTest.compare_with_ends_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    replace hj : j.val = (V.goods.getD i 0).val := by rw [← ch ⟨i, hi⟩, hj, getElem!_pos _ _ (by simpa using hi)]
    have j6 : j.val < 6 := hj ▸ (V.goods.getD i 0).2
    obtain ⟨lt, val⟩ := back.mono g.later i hi
    have := p1.values.property
    step as ⟨n, hn⟩
    refine spec_bind (opened_spec g.st0.good.toFormed (hn ▸ lt)) fun o ho => ?_
    rw [hn, val] at ho
    simp only [ofNat_lt hi] at ho
    have small : o.val < 16476570255361 := ho.lt
    have push {p2 c2 C cs} (s2 : St V R p2 ls h c2) (l : Later R p p2) (hC : CmpsAre V R p2 C cs 0 True) (few : cs.length < 100)
        (t : Fin 2) {k : U64} (hk : k.val < 4 ^ 22)
        (e : k.val = if t = 0 then (V.sh (.o ⟨i, hi⟩)).val + 1 else (V.sh (.o ⟨i, hi⟩) - V.cap ⟨i, hi⟩).val) (hc : c2 + 2 ^ 9 < 2 ^ 31) :=
      push_spec T s2 hC few (x := cand ⟨j, j6⟩) (y := .cap ⟨i, hi⟩ t) ((a.mono l).2 ⟨j, j6⟩ j6).1 ((a.mono l).2 ⟨j, j6⟩ j6).2.1
        ((b.mono l).2 ⟨j, j6⟩ j6) ((rdy ⟨j, j6⟩).mono (b.2 ⟨j, j6⟩ j6).valid l) hk
        (by rw [e, show (⟨j, j6⟩ : Fin 6) = V.goods.getD i 0 from Fin.ext hj]; rfl) hc
    refine spec_bind (vec_read _ (by rw [a.1]; exact j6)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ (by rw [b.1]; exact j6)) ?_
    rintro _ rfl
    simp only [fp_value, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (push g.st0 g.later hC (by simp [keyCaps]; try omega) 0 (by omega) (by rw [if_pos rfl, hk, ho]) (by omega)) ?_
    rintro ⟨C1, p2⟩ ⟨g2, hC1⟩
    refine spec_bind (vec_read _ (by rw [a.1]; exact j6)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ (by rw [b.1]; exact j6)) ?_
    rintro _ rfl
    step as ⟨cap, hcap⟩
    replace hcap : cap.val = V.cap ⟨i, hi⟩ := by rw [← hcaps ⟨i, hi⟩, hcap, getElem!_pos _ _ (by simpa using hi)]
    refine spec_bind (fp_reduce cap) fun f hf => spec_bind (fp_sub ho hf) fun f1 hf1 => ?_
    have : f1.val < 16476570255361 := hf1.lt
    refine spec_bind (push g2.st0 (g.later.trans g2.later) hC1 (by simp [keyCaps]; try omega) 1 (by omega)
      (by rw [if_neg (by decide), hf1, hcap]) (by omega)) ?_
    rintro ⟨C2, p3⟩ ⟨g3, hC2⟩
    refine spec.ret ⟨_, rfl, .of0 ((g.later.trans g2.later).trans g3.later) g3.st0 (by omega), C2, rfl, ?_⟩
    have : keyCaps.take (2 * (i.val + 1)) = keyCaps.take (2 * i.val) ++ [.cap ⟨i, hi⟩ 0] ++ [.cap ⟨i, hi⟩ 1] := by
      generalize i.val = z at hi
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> rfl
    exact this ▸ hC2
  · rintro it it' ⟨_, p1⟩ e ⟨g, b⟩
    simp only [keygen.program.KeyTest.compare_with_ends_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, g.weaken (by norm_num), b⟩
omit T in
theorem test_bits (a : CmpsAre V R p kt.tests keyCaps 5 True) (hc : c + 2 ^ 16 < 2 ^ 31) :
    kt.bits p caps ⦃ y => Go V R p y.2 ls [] h c (2 ^ 16) ∧ Means V R y.2 y.1 2 (MoulinUnaided.Box.nth V.passes) ∧ Rdys y.2 y.1 ⦄ := by
  unfold keygen.program.KeyTest.bits keygen.program.KeyTest.bits_loop
  refine spec_bind (index_loop _ (fun k (y : program.Program × alloc.vec.Vec U32) => Go V R p y.1 ls [] h c (5 * k) ∧
      Wired V R y.1 y.2.val k (MoulinUnaided.Box.nth V.passes) True)
    (fun y => Go V R p y.1 ls [] h c 10 ∧ Wired V R y.1 y.2.val 2 (MoulinUnaided.Box.nth V.passes) True)
    _ _ _ (by simp) ⟨Go.refl s, Wired.nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨p1, v⟩ hi e ⟨g, hv⟩
    replace hi : i.val < 2 := hi
    dsimp only at g hv
    simp only [keygen.program.KeyTest.bits_loop.body, e, bind_tc_ok]
    obtain ⟨lt, val⟩ := back.mono g.later i hi
    have := p1.values.property
    step as ⟨n, hn⟩
    refine spec_bind (opened_spec g.st0.good.toFormed (hn ▸ lt)) fun o ho => ?_
    rw [hn, val] at ho
    simp only [ofNat_lt hi] at ho
    simp only [fp_value, bind_tc_ok]
    step as ⟨cap, hcap⟩
    replace hcap : cap.val = V.cap ⟨i, hi⟩ := by rw [← hcaps ⟨i, hi⟩, hcap, getElem!_pos _ _ (by simpa using hi)]
    have caps_at (t : Fin 2) : keyCaps[2 * i.val + t.val]? = some (.cap ⟨i, hi⟩ t) := by
      generalize i.val = z at hi
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> fin_cases t <;> rfl
    step as ⟨j, hj⟩
    refine spec_bind (result_spec (a.mono g.later) (hj ▸ caps_at 0)) fun up hup => ?_
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    refine spec_bind (result_spec (a.mono g.later) (by rw [hj2, hj1]; exact caps_at 1)) fun down hdown => ?_
    refine spec_bind (one_spec g.st0.good.toFormed) fun w hw => ?_
    refine spec_bind (show _ ⦃ (f : U64) => Word f (if (V.sh (.o ⟨i, hi⟩)).val < V.cap ⟨i, hi⟩ then 1 else 0 : Fp) ⦄ from ?_) fun f hf => ?_
    · by_cases z : o < cap
      · rw [if_pos z, if_pos (by rw [← ho, ← hcap]; exact z)]; exact spec.ret fp_one
      · rw [if_neg z, if_neg (by rw [← ho, ← hcap]; exact z)]; exact spec.ret fp_zero
    simp only [program.Wire.times, bind_tc_ok]
    refine spec_bind (fp_neg fp_one) fun f2 hf2 => ?_
    step as ⟨sl, hsl⟩
    have base := g.st0.good.toFormed.den_base (le_refl (oneAt p1))
    refine spec_bind (m_sum g.st0 (n := 3) (x := fun j => if j = 0 then 1 else if j = 1 then -1 else
        if (V.sh (.o ⟨i, hi⟩)).val < V.cap ⟨i, hi⟩ then 1 else 0)
      (X := fun j => if j = 0 then V.less (.cap ⟨i, hi⟩ 0) else if j = 1 then V.less (.cap ⟨i, hi⟩ 1) else 1)
      (by simp [hsl]) (fun j hj => ?_) (by omega)) ?_
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp only [hsl, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one]
      · exact ⟨fp_one, hup.1⟩
      · exact ⟨hf2, hdown.1⟩
      · exact ⟨hf, hw ▸ base.2.2, by rw [← g.st0.unit]; exact hw ▸ base.1⟩
    rintro ⟨w1, p2⟩ ⟨g2, hw1, r⟩
    have lv := hv.1
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' ev => spec.ret ⟨_, rfl,
      .of0 (g.later.trans g2.later) g2.st0 (by omega), ev ▸ (hv.mono g2.later).push ⟨⟨hw1.1, hw1.2.trans (congrArg _ ?_)⟩, fun _ => r fun j hj => ?_⟩⟩
    · rw [MoulinUnaided.Box.nth, dif_pos hi, View.passes]
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        one_smul, neg_smul, sub_eq_add_neg]
      split_ifs <;> simp
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp only [hsl]
      · exact hup.2 trivial
      · exact hdown.2 trivial
      · exact hw ▸ base.2.1
  · rintro it it' ⟨p1, v⟩ e b
    simp only [keygen.program.KeyTest.bits_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩
  rintro ⟨p1, v⟩ ⟨g, hv⟩
  exact spec_mono (m_list g.st0 (l := v.deref) (by simpa using hv) (by omega)) fun y ⟨g2, m, r⟩ =>
    ⟨.of0 (g.later.trans g2.later) g2.st0 (by omega), m, r trivial⟩
end Refine.MoulinUnaided.Prog
