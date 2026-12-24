import Refine.Glaze.Proof.Steer.Times
/-! # Table::new -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)
namespace Tab

theorem entry_spec {k l : ℕ} (m : mldsa.ring.Matrix) (A : Vector (Vector Rq l) k) (h : IsMatrix m A) (r s : Usize)
    (hr : r.val < k) (hs : s.val < l) : steer.entry m r s ⦃ a => ∀ i < 256,
      (a.val[i]!).val = ((Fips204.intt (A[r.val]!)[s.val]!)[i]!).val ⦄ := by
  obtain ⟨-, -, k8, l7, h⟩ := h
  obtain ⟨h1, h2⟩ := h ⟨r.val, hr⟩
  unfold steer.entry
  step with Mldsa.read_spec m.rows r (by show _ < 8; omega) as ⟨a1, e1⟩
  step with Mldsa.read_spec a1 s (by show _ < 7; omega) as ⟨p, ep⟩
  have rp : rq p = (A[r.val]!)[s.val]! := by
    rw [getElem!_pos A _ hr, getElem!_pos A[r.val] _ hs, ep, e1]
    exact (Mldsa.vq_getElem _ _ _ hs).symm.trans (congrArg (fun w : Vector Rq l => w[s.val]) h2)
  step with Mldsa.intt_spec p (by rw [ep, e1]; exact h1.2 _ hs) as ⟨p1, r1, r2⟩
  unfold steer.entry_loop
  refine spec_mono (fill_loop _ (fun i (v : I64) => v.val = (p1.val[i]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    simp only [steer.entry_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec p1 i hi as ⟨x, ex⟩
    step as ⟨y', ey⟩
    exact ⟨UScalar.hcast .I64 x, by rw [widen32, ex], by rw [ey]⟩
  · intro it it' y e; simp [steer.entry_loop.body, e]
  · rintro a ⟨g, -⟩ i hi
    rw [g i (Nat.zero_le _) hi, ← rp, ← r2, getElem!_pos (rq p1) i hi, rq, Vector.getElem_ofFn, ZMod.val_cast_of_lt (r1 i hi)]

theorem layout_spec (a : Ints) (f : ℕ → ℤ) (ha : ∀ i < 256, (a.val[i]!).val = f i ∧ 0 ≤ f i ∧ f i < q) (row : Std.Array U16 768#usize) :
    steer.Table.build_loop0_loop0_loop0 ⟨0#usize, 256#usize⟩ a row ⦃ r =>
      ∀ j < 768, ((r.val[j]!).val : ℤ) = lay (fun i => phase (f i)) j % 2 ^ 16 ⦄ := by
  unfold steer.Table.build_loop0_loop0_loop0
  refine index_loop _ (fun n (r : Std.Array U16 768#usize) => ∀ j < 768, j % 256 < n →
    ((r.val[j]!).val : ℤ) = lay (fun i => phase (f i)) j % 2 ^ 16) _ _ _ _ (by simp) (fun _ _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · intro i it it' r hi e g
    have hi : i.val < 256 := hi
    obtain ⟨a1, a2, a3⟩ := ha _ hi
    simp only [steer.Table.build_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec a i hi as ⟨x, ex⟩
    rw [← ex] at a1
    step with phase_spec x (by omega) (by omega) as ⟨p, ep⟩
    rw [a1] at ep
    step as ⟨r1, e1⟩
    step as ⟨i3, e3⟩
    step as ⟨r2, e2⟩
    step as ⟨i5, e5⟩
    step as ⟨r3, e4⟩
    have pr := phase_range (f i.val)
    refine ⟨_, rfl, fun j hj c => ?_⟩
    rw [e4, Mldsa.set_get _ _ _ _ (by show i5.val < 768; omega), e2, Mldsa.set_get _ _ _ _ (by show i3.val < 768; omega), e1,
      Mldsa.set_get _ _ _ _ (by show i.val < 768; omega)]
    by_cases c5 : j = i5.val
    · rw [if_pos c5, neg16, ep, lay, if_neg (by omega), if_neg (by omega), show j - 512 = i.val by omega]
    rw [if_neg c5]
    by_cases c3 : j = i3.val
    · rw [if_pos c3, ep, lay, if_neg (by omega), if_pos (by omega), show j - 256 = i.val by omega]; omega
    rw [if_neg c3]
    by_cases c1 : j = i.val
    · rw [if_pos c1, neg16, ep, lay, if_pos (by omega), c1]
    · rw [if_neg c1]; exact g j hj (by omega)
  · intro it it' r e g
    simp only [steer.Table.build_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => g j hj (Nat.mod_lt _ (by decide))⟩

theorem coarse_spec (row : Std.Array U16 768#usize) (f : ℕ → ℤ) (h : ∀ j < 768, ((row.val[j]!).val : ℤ) = f j % 2 ^ 16)
    (pos neg : Std.Array U8 768#usize) : steer.Table.build_loop0_loop0_loop1 ⟨0#usize, 768#usize⟩ row pos neg ⦃ p n =>
      ∀ j < 768, ((p.val[j]!).val : ℤ) = coarse (f j) ∧ ((n.val[j]!).val : ℤ) = coarse (-f j) ⦄ := by
  unfold steer.Table.build_loop0_loop0_loop1
  refine index_loop _ (fun k (s : Std.Array U8 768#usize × Std.Array U8 768#usize) =>
    ∀ j < k, ((s.1.val[j]!).val : ℤ) = coarse (f j) ∧ ((s.2.val[j]!).val : ℤ) = coarse (-f j)) _ _ _ _ (by simp) nofun ?_ ?_
  · rintro i it it' ⟨p, n⟩ hi e g
    simp only [steer.Table.build_loop0_loop0_loop1.body, e, bind_tc_ok]
    step with Mldsa.read_spec row i hi as ⟨x, ex⟩
    have xv := h _ hi
    rw [← ex] at xv
    refine spec_bind (coarse_word _) fun y ey => ?_
    step as ⟨p', ep⟩
    step with Mldsa.read_spec row i hi as ⟨x', ex'⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (coarse_word _) fun z ez => ?_
    step as ⟨n', en⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [ep, en, Mldsa.set_get _ _ _ _ hi, Mldsa.set_get _ _ _ _ hi]
    split
    · rename_i c
      rw [c, ey, ez, neg16, ex', ← ex, xv]
      exact ⟨coarse_congr (by omega), coarse_congr (by omega)⟩
    · exact g j (by omega)
  · rintro it it' ⟨p, n⟩ e g
    simp only [steer.Table.build_loop0_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem snoc_get {α : Type} [Inhabited α] (l : List α) (x : α) (j : ℕ) : (l ++ [x])[j]! = if j = l.length then x else l[j]! := by
  split
  · rename_i c; subst c; simp
  · rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    rcases Nat.lt_or_ge j l.length with c | c
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c]
/-- The list l has n items, and item k meets P k. -/
def Each {α : Type} [Inhabited α] (P : ℕ → α → Prop) (n : ℕ) (l : List α) : Prop := l.length = n ∧ ∀ k < n, P k l[k]!
theorem Each.push {α : Type} [Inhabited α] {P : ℕ → α → Prop} {n l x} (h : Each P n l) (hx : P n x) : Each P (n + 1) (l ++ [x]) :=
  ⟨by simp [h.1], fun k hk => by
    rw [snoc_get, h.1]
    split
    · rename_i c; exact c ▸ hx
    · exact h.2 k (by omega)⟩

variable (col : ℕ → ℕ → ℕ → ℤ)
abbrev Wide (ty : Type) := Vec (Std.Array ty 768#usize)
abbrev Made := Wide U8 × Wide U8 × Wide U16 × Std.Array (Vec Ints) 2#usize
/-- The tables hold n₀ rows of column 0 and n₁ rows of column 1. -/
def Rows (n₀ n₁ : ℕ) (s : Made) : Prop :=
  Each (fun k a => ∀ j < 768, ((a.val[j]!).val : ℤ) = coarse (lay (fun i => phase (col 0 k i)) j)) n₀ s.1.val ∧
  Each (fun k a => ∀ j < 768, ((a.val[j]!).val : ℤ) = coarse (-lay (fun i => phase (col 0 k i)) j)) n₀ s.2.1.val ∧
  Each (fun k a => ∀ j < 768, ((a.val[j]!).val : ℤ) = lay (fun i => phase (col 1 k i)) j % 2 ^ 16) n₁ s.2.2.1.val ∧
  Each (fun k a => ∀ i < 256, (a.val[i]!).val = col 0 k i) n₀ (s.2.2.2.val[0]!).val ∧
  Each (fun k a => ∀ i < 256, (a.val[i]!).val = col 1 k i) n₁ (s.2.2.2.val[1]!).val

theorem wide_spec (p : Poly) : steer.wide p ⦃ a => ∀ i < 256, (a.val[i]!).val = (p.val[i]!).val ⦄ := by
  unfold steer.wide steer.wide_loop
  refine spec_mono (fill_loop _ (fun i (v : I64) => v.val = (p.val[i]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    simp only [steer.wide_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec p i hi as ⟨x, ex⟩
    step as ⟨y', ey⟩
    exact ⟨UScalar.hcast .I64 x, by rw [widen32, ex], by rw [ey]⟩
  · intro it it' y e; simp [steer.wide_loop.body, e]
  · rintro a ⟨g, -⟩ i hi
    exact g i (Nat.zero_le _) hi
theorem pair_spec (m : mldsa.ring.Matrix) (moved : Vec Poly) (r : Usize) (hr : r.val < 8) (hc : ∀ s i, 0 ≤ col s r.val i ∧ col s r.val i < q)
    (he : ∀ s : Usize, s.val < 2 → (s.val = 0 → moved.val = []) → steer.entry m r s ⦃ a => ∀ i < 256, (a.val[i]!).val = col s.val r.val i ⦄)
    (hm : moved.val ≠ [] → r.val < moved.val.length ∧ ∀ i < 256, u32 (moved.val[r.val]!).val[i]! = col 0 r.val i)
    (p n : Wide U8) (t : Wide U16) (c) (h : Rows col r.val r.val (p, n, t, c)) :
    steer.Table.build_loop0_loop0 ⟨0#usize, 2#usize⟩ m moved p n t c r ⦃ s => Rows col (r.val + 1) (r.val + 1) s ⦄ := by
  have big : 8 < Usize.max := by scalar_tac
  unfold steer.Table.build_loop0_loop0
  refine index_loop _ (fun s x => Rows col (r.val + min s 1) (r.val + s / 2) x) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro s it it' ⟨p, n, t, c⟩ hs e ⟨g1, g2, g3, g4, g5⟩
    have hs : s.val < 2 := hs
    dsimp only at g1 g2 g3 g4 g5
    simp only [steer.Table.build_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (?_ : WP.spec _ fun x : Span × Ints => x.1 = it' ∧ ∀ i < 256, (x.2.val[i]!).val = col s.val r.val i) ?_
    · split
      · rename_i z
        subst z
        by_cases d : moved.val = []
        · simp only [alloc.vec.Vec.is_empty, d, List.isEmpty_nil, bind_tc_ok, if_true]
          step with he 0#usize hs (fun _ => d) as ⟨a, ea⟩
          exact ea
        · have : moved.val.isEmpty = false := by simpa using d
          simp only [alloc.vec.Vec.is_empty, this, bind_tc_ok, Bool.false_eq_true, if_false]
          step with vec_read moved r (hm d).1 as ⟨b, eb⟩
          step with wide_spec b as ⟨a, ea⟩
          exact fun i hi => by rw [ea i hi, eb]; exact (hm d).2 i hi
      · rename_i z
        step with he s hs (fun d => (z (UScalar.eq_of_val_eq d)).elim) as ⟨a, ea⟩
        exact ea
    rintro ⟨_, a⟩ ⟨rfl, ea⟩
    dsimp only at ea ⊢
    step with layout_spec a (col s.val r.val) (fun i hi => ⟨ea i hi, hc _ i⟩) as ⟨row, er⟩
    have l1 := g1.1; have l2 := g2.1; have l3 := g3.1; have l4 := g4.1; have l5 := g5.1
    split
    · rename_i z
      subst z
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_min, Nat.zero_div, Nat.add_zero] at *
      step with coarse_spec row _ er as ⟨pos, neg, epn⟩
      step as ⟨p', ep⟩
      step as ⟨n', en⟩
      step as ⟨v, back, ev, eb⟩
      have ev' : v = c.val[0]! := by rw [ev, getElem!_pos]
      step with alloc.vec.Vec.push_spec v a (by rw [ev', l4]; omega) as ⟨v', ev1⟩
      refine ⟨_, rfl, ?_, ?_, g3, ?_, ?_⟩ <;> dsimp only
      · rw [ep]; exact g1.push fun j hj => (epn j hj).1
      · rw [en]; exact g2.push fun j hj => (epn j hj).2
      · rw [eb, Mldsa.set_get _ _ _ _ (by decide), if_pos (by decide), ev1, ev']; exact g4.push ea
      · rw [eb, Mldsa.set_get _ _ _ _ (by decide), if_neg (by decide)]; exact g5
    · rename_i z
      obtain rfl : s = 1#usize := by
        refine UScalar.eq_of_val_eq ?_
        have : s.val ≠ 0 := fun d => z (UScalar.eq_of_val_eq d)
        show _ = 1
        omega
      simp only [show (1#usize : Usize).val = 1 from rfl, Nat.min_self, Nat.reduceDiv, Nat.add_zero] at *
      step as ⟨t', et⟩
      step as ⟨v, back, ev, eb⟩
      have ev' : v = c.val[1]! := by rw [ev, getElem!_pos]
      step with alloc.vec.Vec.push_spec v a (by rw [ev', l5]; omega) as ⟨v', ev1⟩
      refine ⟨_, rfl, g1, g2, ?_, ?_, ?_⟩ <;> dsimp only
      · rw [et]; exact g3.push er
      · rw [eb, Mldsa.set_get _ _ _ _ (by decide), if_neg (by decide)]; exact g4
      · rw [eb, Mldsa.set_get _ _ _ _ (by decide), if_pos (by decide), ev1, ev']; exact g5.push ea
  · rintro it it' ⟨p, n, t, c⟩ e g
    simp only [steer.Table.build_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
end Tab
open Tab

theorem tau_spec (f : params.Format) : params.Format.tau f ⦃ r => r.val = (par (setOf f)).tau ∧ r.val ≤ 60 ⦄ := by
  unfold params.Format.tau
  rw [format_set, bind_tc_ok]
  step as ⟨p, hp⟩
  exact ⟨hp.tau, by rw [hp.tau]; cases f <;> decide⟩

theorem table_build_spec (p : fips.Public) (A) (dev cell : I64) (h : TableIn p A dev cell) (F c)
    (hF : Files c (Steering.keyOf p.format A (p.t0.val.map ip) dev.val cell.val F)) : steer.Table.build p dev cell c ⦃ T =>
    T.format = p.format ∧ Serves T (Steering.keyOf p.format A (p.t0.val.map ip) dev.val cell.val F) ⦄ := by
  obtain ⟨hA, ht, ⟨d0, d1⟩, hc⟩ := h
  have k8 := k_le p.format
  have l2 := (Comb.format_sizes p.format).2.2
  generalize eS : held (Steering.keyOf p.format A (p.t0.val.map ip) dev.val cell.val F) = S
  have col (s r i : ℕ) (d : s = 0 → F = none) : S.col s r i = ((Fips204.intt (A[r]!)[s]!)[i]!).val := by
    rw [← eS]
    cases F with
    | none => rfl
    | some F => exact congrFun (if_neg fun z => nomatch d z) i
  have eP : S.P = par (setOf p.format) := by rw [← eS]; rfl
  have ed : S.dev = dev.val := by rw [← eS]; rfl
  have range (s r i : ℕ) : 0 ≤ S.col s r i ∧ S.col s r i < q := by
    by_cases d : s = 0 → F = none
    · rw [col _ _ _ d]; exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
    · push Not at d
      obtain ⟨G, rfl⟩ := Option.ne_none_iff_exists'.1 d.2
      rw [← eS, d.1]; exact times_range ..
  unfold steer.Table.build Serves
  rw [eS]
  step as ⟨k, hk⟩
  refine spec_bind (?_ : WP.spec _ fun x : _ × Vec Poly => x.1 = c ∧ (x.2.val = [] → F = none) ∧
    (x.2.val ≠ [] → Has u32 x.2.val S.P.k (S.col 0))) ?_
  · cases F with
    | none => cases (show c = none from hF); exact (spec_ok _).2 ⟨rfl, fun _ => rfl, fun z => (z rfl).elim⟩
    | some F =>
      obtain ⟨f, first, rfl, h1, h2⟩ := hF
      simp only [centred.File.impl.v0, bind_tc_ok]
      step with image_spec first.deref _ _ (by rw [deref_val]; exact h2) f.v0 F.v0 h1.v0 as ⟨v, hv⟩
      refine ⟨fun z => ?_, fun _ => eS ▸ hv⟩
      have := hv.1
      rw [z] at this
      exact absurd this (by show 0 ≠ (par (setOf p.format)).k; omega)
  rintro ⟨_, moved⟩ ⟨rfl, m1, m2⟩
  dsimp only at m1 m2 ⊢
  refine spec_bind (?_ : WP.spec _ (Tab.Rows S.col S.P.k S.P.k)) ?_
  · unfold steer.Table.build_loop0
    refine index_loop _ (fun r x => Tab.Rows S.col r r x) _ _ _ _ (by simp)
      ⟨⟨rfl, nofun⟩, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, nofun⟩ ?_ ?_
    · rintro r it it' ⟨a, b, c, d⟩ hr e g
      simp only [steer.Table.build_loop0.body, e, bind_tc_ok]
      refine spec_bind (pair_spec S.col p.a moved r (by omega) (fun s i => range s _ i) (fun s hs z => ?_)
        (fun z => ⟨by rw [(m2 z).1, eP, ← hk]; exact hr, (m2 z).2 _ (by rw [eP, ← hk]; exact hr)⟩) a b c d g) ?_
      · simp only [col _ _ _ fun y => m1 (z y)]; exact entry_spec p.a A hA r s (hk ▸ hr) (by omega)
      · rintro ⟨a, b, c, d⟩ g
        exact (spec_ok _).2 ⟨_, rfl, g⟩
    · rintro it it' ⟨a, b, c, d⟩ e g
      simp only [steer.Table.build_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [eP, ← hk]; exact g⟩
  rintro ⟨a, b, c, d⟩ ⟨g1, g2, g3, g4, g5⟩
  dsimp only at g1 g2 g3 g4 g5 ⊢
  refine spec_bind (?_ : WP.spec _ fun v : Vec Ints => v.val = p.t0.val) fun t0 et => ?_
  · unfold alloc.vec.CloneVec.clone
    refine spec_bind (Slice.clone_spec fun x _ => clone_array _ (fun _ => rfl) x) ?_
    rintro _ rfl
    exact (spec_ok _).2 rfl
  step with tau_spec p.format as ⟨tau, et1, et2⟩
  simp only [lift, bind_tc_ok]
  have c1 : (UScalar.hcast IScalarTy.I128 tau).val = tau.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  have c2 : (IScalar.cast IScalarTy.I128 dev).val = dev.val := by scalar_tac
  have sq0 : 0 ≤ dev.val * dev.val ∧ dev.val * dev.val ≤ 2 ^ 17 * 2 ^ 17 :=
    ⟨mul_nonneg d0 d0, mul_le_mul d1.le d1.le d0 (by positivity)⟩
  step as ⟨i3, e3⟩
  rw [c2] at e3
  step as ⟨i4, e4⟩
  have e4' : i4.val = 2 ^ 26 := by rw [e4]; simp [I128.size, I128.numBits]; decide
  step as ⟨i5, e5⟩
  rw [c1, e4'] at e5
  step as ⟨i6, e6⟩
  have e6' : i6.val = i5.val / 12 := by rw [e6]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  step as ⟨i7, e7⟩
  have b7 : 0 ≤ i7.val ∧ i7.val < 19600000000 := by omega
  have wv : (IScalar.hcast UScalarTy.U128 i7).val = (S.dev ^ 2 + S.P.tau * 2 ^ 26 / 12).toNat := by
    rw [IScalar.hcast_val_eq, ed, eP, ← et1, sq, ← e3, ← e5, ← e6', ← e7]; simp only [UScalarTy.numBits]; omega
  have wb : (IScalar.hcast UScalarTy.U128 i7).val < 140000 ^ 2 := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt b7.1 (b7.2.trans (by decide))]; clear * - b7; omega
  generalize IScalar.hcast UScalarTy.U128 i7 = w at wv wb
  have rb : Nat.sqrt w.val < 140000 := Nat.sqrt_lt'.2 wb
  simp only [core.num.U128.isqrt, bind_tc_ok]
  generalize er : (⟨BitVec.ofNat 128 (Nat.sqrt w.val)⟩ : U128) = root
  have rv : root.val = Nat.sqrt w.val := by
    rw [← er]; show (BitVec.ofNat 128 _).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  have c3 : (UScalar.hcast IScalarTy.I64 root).val = root.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  step as ⟨i9, e9⟩
  rw [c3, rv] at e9
  step as ⟨i10, e10⟩
  have e10' : i10.val = i9.val / 10 := by rw [e10]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  have e12' : i12.val = reach' S := by rw [e12, e11, reach', ed]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  have r2 : reach' S = dev.val * 24 / 10 := by rw [reach', ed]
  refine ⟨⟨⟨eP, by rw [← eS]; rfl⟩, by rw [← eS]; exact ⟨rfl, hc⟩, ⟨g1.1, g2.1, g3.1, fun s hs => ?_⟩, fun s hs k hk i hi => ⟨?_, range _ _ _⟩,
    g3.2, g1.2, g2.2, ?_, ?_, by show 0 ≤ i10.val; omega, by show i10.val < _; omega, e12', by omega, by omega⟩, hF⟩
  · interval_cases s
    exacts [g4.1, g5.1]
  · interval_cases s
    exacts [g4.2 k hk i hi, g5.2 k hk i hi]
  · dsimp only
    rw [et, eP, ← eS]; exact ⟨rfl, ht⟩
  · show i10.val * 2 ^ 16 / q / 16 = _
    rw [e10', e9, wv, reach]
theorem table_new_spec (p : fips.Public) (A) (dev cell : I64) (h : TableIn p A dev cell) : steer.Table.new p dev cell ⦃ T =>
    T.format = p.format ∧ Serves T (Steering.keyOf p.format A (p.t0.val.map ip) dev.val cell.val) ⦄ :=
  table_build_spec p A dev cell h none none rfl
theorem table_centred_spec (p : fips.Public) (A) (dev cell : I64) (h : TableIn p A dev cell) (f F) (hF : FileIs f F) :
    steer.Table.impl.centred p dev cell f ⦃ T =>
      T.format = p.format ∧ Serves T (Steering.keyOf p.format A (p.t0.val.map ip) dev.val cell.val (some F)) ⦄ := by
  have k8 := k_le p.format
  have l2 := (Comb.format_sizes p.format).2.2
  unfold steer.Table.impl.centred
  step as ⟨k0, _⟩
  step as ⟨k, hk⟩
  refine spec_bind (?_ : WP.spec _ fun x : _ × Vec Poly => x.1 = p.a ∧
    Each (fun r a => Red a ∧ rq a = (A[r]!)[0]!) k.val x.2.val) ?_
  · unfold steer.Table.impl.centred_loop
    refine index_loop _ (fun n (v : Vec Poly) => Each (fun r a => Red a ∧ rq a = (A[r]!)[0]!) n v.val) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · intro r it it' v hr e g
      have hr : r.val < (par (setOf p.format)).k := hk ▸ hr
      obtain ⟨h1, h2⟩ := h.matrix.2.2.2.2 ⟨r.val, hr⟩
      have lv := g.1
      have big : 8 < Usize.max := by scalar_tac
      simp only [steer.Table.impl.centred_loop.body, e, bind_tc_ok]
      step with Mldsa.read_spec p.a.rows r (by show _ < 8; omega) as ⟨a1, e1⟩
      step with Mldsa.read_spec a1 0#usize (by decide) as ⟨a, ea⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, ev ▸ g.push ⟨by rw [ea, e1]; exact h1.2 _ (by show 0 < _; omega), ?_⟩⟩
      have z : 0 < (par (setOf p.format)).l := by omega
      rw [getElem!_pos A _ hr, getElem!_pos A[r.val] _ z, ea, e1]
      exact (Mldsa.vq_getElem _ _ _ z).symm.trans (congrArg (fun w : Vector Rq _ => w[0]) h2)
    · intro it it' v e g
      simp only [steer.Table.impl.centred_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, g⟩
  rintro ⟨_, first⟩ ⟨rfl, g⟩
  rw [hk] at g
  exact table_build_spec p A dev cell h (some F) _ ⟨f, first, rfl, hF, g.1, fun r hr => ⟨(g.2 r hr).1, fun i => by rw [(g.2 r hr).2]; rfl⟩⟩

end Refine.Glaze.Steer
