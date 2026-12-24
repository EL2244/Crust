import Refine.SeedEngineFirm.Proof.Sweep.Units
import Refine.SeedEngineFirm.Proof.Loops
/-! # Logarithms and tables of products -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open Refine.SeedEngine.Batch.Proof.Draw Refine.SeedEngine.Proof.Rings
variable {m : ℕ} {e : small.Small}

theorem powers_onto : ∀ m ∈ [2, 4, 8], List.range' 1 (2 ^ m - 1) ⊆ (List.range (2 ^ m - 1)).map (powE m (if m = 8 then 3 else 2)) := by
  decide +kernel
theorem generator_onto (hm : Degree m) {a : ℕ} (ha : a < 2 ^ m) (h0 : a ≠ 0) : ∃ j < 2 ^ m - 1, generator m ^ j = inE m a := by
  obtain ⟨j, hj, e⟩ := List.mem_map.1 (powers_onto m (Degree.mem hm) (show a ∈ _ by rw [List.mem_range'_1]; omega))
  exact ⟨j, List.mem_range.1 hj, by rw [← e, inE_powE hm, generator]⟩
theorem generator_lt (hm : Degree m) : (if m = 8 then 3 else 2) < 2 ^ m := by rcases hm with rfl | rfl | rfl <;> decide
theorem generator_order (hm : Degree m) : generator m ^ (2 ^ m - 1) = 1 := by
  have u : IsUnit (generator m) := isUnit_inE hm (generator_lt hm) (by split <;> omega)
  refine u.mul_left_cancel ?_
  rw [← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos m), mul_one]
  exact pow_card_E hm (generator_lt hm)
theorem generator_mod (hm : Degree m) (a : ℕ) : generator m ^ (a % (2 ^ m - 1)) = generator m ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a (2 ^ m - 1), pow_add, pow_mul, generator_order hm, one_pow, one_mul]
theorem order_bounds (hm : Degree m) : 3 ≤ 2 ^ m - 1 ∧ 2 ^ m ≤ 256 := by rcases hm with rfl | rfl | rfl <;> decide

theorem logs_spec (he : IsSmall e m) : Logs.new e ⦃ IsLogs m ⦄ := by
  have hm := he.1
  obtain ⟨o1, o2⟩ := order_bounds hm
  have em := he.2.1
  unfold Logs.new
  refine spec_bind (table_shl _ (by have := hm.bounds; omega)) fun i hi => ?_
  rw [em] at hi
  have : 1 ≤ i.val := by omega
  step as ⟨n, hn⟩
  have g : (if e.m = 8#usize then ok 3#u8 else ok 2#u8 : Result U8) ⦃ g => IsE m g (generator m) ⦄ := by
    have := generator_lt hm
    split <;> rename_i c
    · have : m = 8 := by rw [← em, c]; rfl
      subst this; exact (spec_ok _).2 ⟨by decide, rfl⟩
    · have : m ≠ 8 := fun d => c (UScalar.eq_of_val_eq (em.trans d))
      refine (spec_ok _).2 ⟨by show 2 < _; omega, ?_⟩
      rw [generator, if_neg this]; rfl
  refine spec_bind g fun g hg => ?_
  refine spec_bind (Pₘ := fun r : Array U8 256#usize × Array U8 256#usize => (∀ i < 2 ^ m - 1, IsE m r.2.val[i]! (generator m ^ i)) ∧
    ∀ a < 2 ^ m, (r.1.val[a]!).val < 2 ^ m - 1 ∧ (a ≠ 0 → generator m ^ (r.1.val[a]!).val = inE m a)) ?_
    fun ⟨a, b⟩ h => (spec_ok _).2 ⟨by show n.val = _; omega, h.1, h.2⟩
  unfold Logs.new_loop
  refine index_loop _ (fun k (s : Array U8 256#usize × Array U8 256#usize × U8) => IsE m s.2.2 (generator m ^ k) ∧
    (∀ i < k, IsE m s.2.1.val[i]! (generator m ^ i)) ∧ ∀ a < 2 ^ m, (s.1.val[a]!).val < 2 ^ m - 1 ∧
      ∀ j < k, generator m ^ j = inE m a → generator m ^ (s.1.val[a]!).val = inE m a) _ _ _ _ (by simp)
    ⟨isE_one hm |>.imp id fun h => h.trans (pow_zero _).symm, fun _ h => absurd h (Nat.not_lt_zero _), fun a ha =>
      ⟨by rw [Gr.repeat_at _ _ (by simp; omega)]; show 0 < _; omega, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩ ?_ ?_
  · rintro i it it' ⟨l, x, z⟩ hi ee ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have := h1.1
    simp only [Logs.new_loop.body, ee, bind_tc_ok]
    step as ⟨i3, e3⟩
    have e3 : i3.val = i.val := by rw [e3]; scalar_tac
    step as ⟨a2, e2⟩
    step as ⟨i4, e4⟩
    have e4 : i4.val = z.val := by rw [e4]; scalar_tac
    step as ⟨a3, e5⟩
    refine spec_bind (mulE_spec e z g he h1 hg) fun y hy => (spec_ok _).2 ⟨_, rfl, by rwa [pow_succ], fun j hj => ?_, fun a ha => ?_⟩
    · dsimp only
      rw [e2, set_get _ _ _ _ (by simp; omega)]
      split
      · subst j; exact h1
      · exact h2 j (by omega)
    · dsimp only
      rw [e5, set_get _ _ _ _ (by simp; omega), e4]
      by_cases c : a = z.val
      · rw [if_pos c, c]; exact ⟨by omega, fun _ _ _ => by rw [e3, h1.2]⟩
      · rw [if_neg c]
        refine ⟨(h3 a ha).1, fun j hj ej => (h3 a ha).2 j ?_ ej⟩
        by_contra d
        obtain rfl : j = i.val := by omega
        exact c (inE_inj hm ha h1.1 (by rw [h1.2, ej]))
  · rintro it it' ⟨l, x, z⟩ ee ⟨h1, h2, h3⟩
    simp only [Logs.new_loop.body, ee, bind_tc_ok]
    rw [show n.val = 2 ^ m - 1 by omega] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h2, fun a ha => ⟨(h3 a ha).1, fun h0 => let ⟨j, hj, ej⟩ := generator_onto hm ha h0; (h3 a ha).2 j hj ej⟩⟩

theorem prod_members {R : Type} [CommMonoid R] {n U : ℕ} (hn : n ≤ 32) (hU : U < 2 ^ n) (f : ℕ → R) : ∏ u ∈ members U, f u = bitsProd n f U := by
  rw [bitsProd, ← prod_filter]
  refine prod_congr ?_ fun _ _ => rfl
  ext u
  simp only [mem_members, mem_filter, mem_range]
  exact ⟨fun h => ⟨mem_range.1 (members_subset hU (mem_members.2 h)), h.2⟩, fun h => ⟨by omega, h.2⟩⟩
/-- A loop that fills a table of products over all sets from 1 on, where R S v says that v holds the product over S. -/
theorem table_loop {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (R : ℕ → T → Prop) {n : ℕ} (one : T) (out : alloc.vec.Vec T) (ho : out.val = List.replicate (2 ^ n) one) (h0 : R 0 one)
    (hs : ∀ (S : Usize) it it' v, 1 ≤ S.val → S.val < 2 ^ n → nextOf it = ok (some S, it') → v.val.length = 2 ^ n → (∀ S' < S.val, R S' v.val[S']!) →
      body (it, v) ⦃ r => ∃ x v', r = cont (it', v') ∧ v'.val = v.val.set S.val x ∧ R S.val x ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (done v)) :
    loop body (⟨1#usize, out.len⟩, out) ⦃ v => v.val.length = 2 ^ n ∧ ∀ S < 2 ^ n, R S v.val[S]! ⦄ := by
  have l : out.len.val = 2 ^ n := by simp [ho]
  refine index_loop _ (fun k (v : alloc.vec.Vec T) => 1 ≤ k ∧ v.val.length = 2 ^ n ∧ ∀ S < k, R S v.val[S]!) _ _ _ _
    (by rw [l]; exact Nat.two_pow_pos n) ⟨by simp, by simp [ho], fun S hS => ?_⟩ ?_ ?_
  · obtain rfl : S = 0 := by simpa using hS
    rw [ho, getElem!_pos _ _ (by simp)]; simpa using h0
  · rintro S it it' v hS ee ⟨p1, lv, p⟩
    refine spec_mono (hs S it it' v p1 (l ▸ hS) ee lv p) ?_
    rintro _ ⟨x, v', rfl, e', hx⟩
    refine ⟨_, rfl, by omega, by simp [e', lv], fun S' hS' => ?_⟩
    rw [e', table_set _ _ _ _ (by omega)]
    split
    · subst S'; exact hx
    · exact p S' (by omega)
  · rintro it it' v ee ⟨-, lv, p⟩
    rw [hd it it' v ee]
    exact (spec_ok _).2 ⟨_, rfl, lv, l ▸ p⟩
/-- The head of a turn: the entry without the lowest member, and the factor of this member. -/
theorem table_head {T β : Type} [Inhabited T] {n : ℕ} (v : alloc.vec.Vec T) (factors : Slice Units) (S : Usize) (hn : factors.val.length = n)
    (h16 : n ≤ 32) (h1 : 1 ≤ S.val) (hS : S.val < 2 ^ n) (lv : v.val.length = 2 ^ n) {f : T → Units → Result β} {post : β → Prop}
    (hf : ∀ t (h : t < factors.val.length), Lowest S.val t → S.val &&& (S.val - 1) < S.val → f v.val[S.val &&& (S.val - 1)]! factors.val[t] ⦃ post ⦄) :
    (do let i ← S - 1#usize
        let i1 ← lift (S &&& i)
        let rest ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i1
        let i2 ← core.num.Usize.trailing_zeros S
        let i3 ← lift (UScalar.cast .Usize i2)
        let u ← Slice.index_usize factors i3
        f rest u) ⦃ post ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hb : b.val = S.val &&& (S.val - 1) := by rw [hb, UScalar.val_and, ha]
  have bl : b.val < S.val := by rw [hb]; exact Nat.and_le_right.trans_lt (by omega)
  refine spec_bind (cell_spec v b (by omega)) fun c hc => ?_
  refine spec_bind (lowest_spec S (by omega) hS h16) fun t ⟨t1, t2⟩ => ?_
  step as ⟨t', ht'⟩
  have ht' : t'.val = t.val := by rw [ht']; scalar_tac
  step as ⟨g, hg⟩
  rw [hc, hg, hb]
  exact hf _ _ (ht' ▸ t1) (hb ▸ bl)

/-- An entry of a table: a logarithm and two residues. -/
def Entry (m n : ℕ) (f : ℕ → Weights) (S : ℕ) (v : U8 × U32 × U32) : Prop := v.1.val < 2 ^ m ∧
  ((∀ u < n, S.testBit u → (f u).k ≠ 0) → generator m ^ v.1.val = bitsProd n (f · |>.k) S) ∧
  IsQ v.2.1 (bitsProd n (f · |>.q) S) ∧ IsS v.2.2 (bitsProd n (f · |>.s) S)
theorem products_spec (hm : Degree m) {L : Logs} (hL : IsLogs m L) (u : Slice Units) (f : ℕ → Weights) {n : ℕ} (hn : u.val.length = n) (h16 : n ≤ 16)
    (hf : ∀ i (h : i < u.val.length), IsUnits m u.val[i] (f i)) :
    firm.sweep.products L u ⦃ v => v.val.length = 2 ^ n ∧ ∀ S < 2 ^ n, Entry m n f S v.val[S]! ⦄ := by
  obtain ⟨o1, o2⟩ := order_bounds hm
  have ho := hL.order
  unfold firm.sweep.products
  refine spec_bind (table_shl _ (by simp; omega)) fun i1 h1 => spec_bind (fromElem_spec _ _ rfl i1) fun out ho => ?_
  unfold firm.sweep.products_loop
  refine table_loop _ (Entry m n f) (0#u8, 1#u32, 1#u32) out (by rw [ho, h1]; simp [hn]) ?_ ?_ ?_
  · simp only [Entry, bitsProd_zero]
    exact ⟨Nat.two_pow_pos m, fun _ => pow_zero _, Residue.isQ_one, isS_one⟩
  · intro S it it' v p1 hS ee lv p
    simp only [firm.sweep.products_loop.body, ee, bind_tc_ok]
    refine table_head v u S hn (by omega) p1 hS lv fun t ht low lt => ?_
    obtain ⟨r1, r2, r3, r4⟩ := p _ lt
    obtain ⟨f1, f2, f3, -⟩ := hf t ht
    generalize v.val[S.val &&& (S.val - 1)]! = rest at *
    generalize u.val[t] = x at *
    obtain ⟨a1, a2, a3⟩ := rest
    obtain ⟨b1, b2, b3, b4, b5⟩ := x
    dsimp only at *
    have := f1.1
    step as ⟨i7, e7⟩
    have e7 : i7.val = a1.val := by rw [e7]; scalar_tac
    step as ⟨i11, e11⟩
    have e11 : i11.val = b1.val := by rw [e11]; scalar_tac
    refine spec_bind (Residue.at_spec L.log i11 (by simp; omega)) fun i12 e12 => ?_
    obtain ⟨g1, g2⟩ := hL.log _ f1.1
    rw [← e11, ← e12] at g1 g2
    step as ⟨i13, e13⟩
    have e13 : i13.val = i12.val := by rw [e13]; scalar_tac
    step as ⟨i14, e14⟩
    step as ⟨lg, elg⟩
    have : lg.val < 2 ^ m - 1 := by rw [elg, hL.order]; exact Nat.mod_lt _ (by omega)
    step as ⟨i15, e15⟩
    have e15 : i15.val = lg.val := by rw [e15]; scalar_tac
    refine spec_bind (mulQ_spec _ _ r3 f2) fun y2 q2 => spec_bind (fp.mul_spec _ _ r4 f3) fun y3 q3 => ?_
    step as ⟨o, back, _, hback⟩
    refine ⟨_, _, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], by show i15.val < _; omega, fun h => ?_, by rwa [low.prod (hn ▸ ht)],
      by rwa [low.prod (hn ▸ ht)]⟩
    have := h t (hn ▸ ht) low.1
    show generator m ^ i15.val = _
    rw [low.prod (hn ▸ ht), e15, elg, hL.order, generator_mod hm, e14, pow_add, e7, e13, r2 fun w hw c => h w hw (by rw [low.clear] at c; simp_all),
      g2 fun c => this (by rw [← f1.2, ← e11, c]; exact digits_zero _), e11, f1.2]
  · intro it it' v ee
    simp only [firm.sweep.products_loop.body, ee, bind_tc_ok]; rfl
theorem halves_lt {n h U : ℕ} (hh : h ≤ n) (hU : U < 2 ^ n) : U % 2 ^ h < 2 ^ h ∧ U / 2 ^ h < 2 ^ (n - h) :=
  ⟨Nat.mod_lt _ (Nat.two_pow_pos _), by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]; rwa [show n - h + h = n by omega]⟩
/-- The entries of the low and the high part of a set. -/
theorem table_halves {T β : Type} [Inhabited T] (low high : alloc.vec.Vec T) (U : U32) (half : Usize) (hh : half.val < 32)
    (h1 : U.val % 2 ^ half.val < low.val.length) (h2 : U.val / 2 ^ half.val < high.val.length) {f : T → T → Result β} {post : β → Prop}
    (hf : f low.val[U.val % 2 ^ half.val]! high.val[U.val / 2 ^ half.val]! ⦃ post ⦄) :
    (do let i ← lift (UScalar.cast .Usize U)
        let i1 ← 1#usize <<< half
        let i2 ← i1 - 1#usize
        let i3 ← lift (i &&& i2)
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) low i3
        let i4 ← lift (UScalar.cast .Usize U)
        let i5 ← i4 >>> half
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) high i5
        f a b) ⦃ post ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨i, hi⟩
  have hi : i.val = U.val := by rw [hi]; scalar_tac
  refine spec_bind (table_shl half hh) fun i1 e1 => ?_
  have := Nat.two_pow_pos half.val
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3 : i3.val = U.val % 2 ^ half.val := by rw [e3, UScalar.val_and, hi, e2, e1, Nat.and_two_pow_sub_one_eq_mod]
  refine spec_bind (cell_spec low i3 (by omega)) fun a ha => ?_
  step as ⟨i4, e4⟩
  have e4 : i4.val = U.val := by rw [e4]; scalar_tac
  step as ⟨i5, e5⟩
  have e5 : i5.val = U.val / 2 ^ half.val := by rw [e5, e4, Nat.shiftRight_eq_div_pow]
  refine spec_bind (cell_spec high i5 (by omega)) fun b hb => ?_
  rwa [ha, hb, e3, e5]
theorem prod_halves {R : Type} [CommMonoid R] {n h U : ℕ} (hn : n ≤ 32) (hh : h ≤ n) (hU : U < 2 ^ n) (f : ℕ → R) :
    bitsProd h f (U % 2 ^ h) * bitsProd (n - h) (fun u => f (h + u)) (U / 2 ^ h) = ∏ u ∈ members U, f u := by
  rw [← bitsProd_split, prod_members hn hU, show h + (n - h) = n by omega]

theorem table_spec (hm : Degree m) {L : Logs} (hL : IsLogs m L) (u : Slice Units) (f : ℕ → Weights) (hn : u.val.length ≤ 32)
    (hf : ∀ i (h : i < u.val.length), IsUnits m u.val[i] (f i)) : Table.new L u ⦃ T => IsTable m u.val.length T f ⦄ := by
  obtain ⟨o1, o2⟩ := order_bounds hm
  unfold Table.new
  step as ⟨half, hh⟩
  have hh : half.val = u.val.length / 2 := by simpa using hh
  step as ⟨a, ha, la⟩
  have la : a.val.length = half.val := la
  refine spec_bind (products_spec hm hL a f la (by omega) fun i h => ?_) fun low hl => ?_
  · have := hf i (by omega)
    simpa [ha, List.slice] using this
  step as ⟨b, hb, lb⟩
  have lb : b.val.length = u.val.length - half.val := lb
  refine spec_bind (products_spec hm hL b (fun i => f (half.val + i)) lb (by omega) fun i h => ?_) fun high hh' => ?_
  · have := hf (half.val + i) (by omega)
    simpa [hb] using this
  refine spec_bind (toVec_spec _ (fun _ => rfl) u) fun v hv => (spec_ok _).2 ⟨⟨hh, by rw [hv], fun i h => by simpa [hv] using hf i (hv ▸ h)⟩, fun U hU => ?_⟩
  obtain ⟨u1, u2⟩ := halves_lt (h := half.val) (by omega) hU
  unfold Table.of
  refine table_halves low high U half (by omega) (by omega) (by omega) ?_
  obtain ⟨r1, r2, r3, r4⟩ := hl.2 _ u1
  obtain ⟨s1, s2, s3, s4⟩ := hh'.2 _ u2
  generalize low.val[U.val % 2 ^ half.val]! = x at *
  generalize high.val[U.val / 2 ^ half.val]! = y at *
  obtain ⟨a1, a2, a3⟩ := x
  obtain ⟨b1, b2, b3⟩ := y
  dsimp only at *
  step as ⟨i9, e9⟩
  have e9 : i9.val = a1.val := by rw [e9]; scalar_tac
  step as ⟨i13, e13⟩
  have e13 : i13.val = b1.val := by rw [e13]; scalar_tac
  step as ⟨i14, e14⟩
  refine spec_bind (mulQ_spec _ _ r3 s3) fun y2 q2 => spec_bind (fp.mul_spec _ _ r4 s4) fun y3 q3 => (spec_ok _).2 ?_
  rw [prod_halves hn (by omega) hU] at q2 q3
  refine ⟨by omega, fun h => ?_, q2, q3⟩
  rw [e14, e9, e13, pow_add, r2 fun w hw c => h w ?_, s2 fun w hw c => h _ ?_, prod_halves hn (by omega) hU (f · |>.k)]
  · rfl
  · rw [Nat.testBit_div_two_pow] at c
    exact mem_members.2 ⟨by omega, by rwa [Nat.add_comm]⟩
  · rw [Nat.testBit_mod_two_pow] at c
    exact mem_members.2 ⟨by omega, by simp_all⟩

theorem phi_spec {k : keys.Keys} (hk : Keyed k) {L : Logs} (hL : IsLogs (degreeOf k.terms) L) (s : Usize) (hs : s.val < k.terms.slots.val) :
    Table.phi k L s ⦃ T => IsTable (degreeOf k.terms) k.terms.n.val T (phiFactor k s.val) ⦄ := by
  obtain ⟨hm, hd⟩ := degree_of hk.valid
  have hn := hk.valid.2.2.1
  have h1 := hk.valid.2.2.2.2.1
  have me := hk.me
  unfold Table.phi
  refine spec_bind (small_spec k.terms hk.valid) fun e he => spec_bind (Pₘ := fun v => v.val.length = k.terms.n.val ∧
    ∀ i (h : i < v.val.length), IsUnits (degreeOf k.terms) v.val[i] (phiFactor k s.val i)) ?_ fun v hv => ?_
  · unfold Table.phi_loop
    refine index_loop _ (fun j (v : alloc.vec.Vec Units) => v.val.length = j ∧
      ∀ i (h : i < v.val.length), IsUnits (degreeOf k.terms) v.val[i] (phiFactor k s.val i)) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro u it it' v hu ee ⟨l, p⟩
      simp only [Table.phi_loop.body, ee, bind_tc_ok]
      refine spec_bind (slot_units hk.valid s hs) fun u1 e1 => spec_bind (holder_spec hm u (by omega)) fun u2 e2 =>
        spec_bind (minus_spec hm e1 e2) fun u3 e3 => spec_bind (inverse_spec he e3) fun u0 e0 => spec_bind (holder_spec hm k.me (by omega)) fun u4 e4 =>
        spec_bind (holder_spec hm u (by omega)) fun u5 e5 => spec_bind (minus_spec hm e4 e5) fun u6 e6 => spec_bind (times_spec he e6 e0) fun u7 e7 => ?_
      have := usize_big
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, by simp [hv', l], fun c hc => ?_⟩
      simp only [hv', List.getElem_append]
      split
      · exact p c _
      · obtain rfl : c = u.val := by simp [hv'] at hc; omega
        simpa [phiFactor] using e7
    · rintro it it' v ee h
      simp only [Table.phi_loop.body, ee, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · have := table_spec hm hL v.deref (phiFactor k s.val) (by simp; omega) (by simpa using hv.2)
    rwa [deref_val, hv.1] at this

theorem unitTables : UnitTables := fun _ e m he => ⟨one_spec he.1, fun _ _ _ _ ha hb => ⟨times_spec he ha hb, minus_spec he.1 ha hb, inverse_spec he ha⟩,
  holder_spec he.1, logs_spec he, fun _ hL => ⟨table_spec he.1 hL, fun _ s hk hm hs => by
    subst hm; exact ⟨slot_units hk.1.valid s hs, phi_spec hk.1 hL s hs⟩⟩⟩

end Refine.SeedEngineFirm.Proof.Pass
