import Refine.MoulinUnaided.Proof.Engine.OpenGather
/-! # src/engine/openings.rs: the terms of one pair -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings
variable {G : Setup} {D : Scene G} {ph : Fin 176 → O}

deriving instance Inhabited for engine.openings.Side, Lane
/-- The centred residues of an element modulo prime g. -/
def mods (x : O) (g i : ℕ) : ℤ := Int.bmod (co x i) (prime g)
structure SideIs (D : Scene G) (ph : Fin 176 → O) (s : Side) (k : Fin 176) : Prop where
  (la : s.a.val.length = 4) (lc : s.ct.val.length = 4)
  a : ∀ g < 4, EvalsAre s.a.val[g]! 14 1 2 0 16384 (mods (D.s.a k) g)
  ct : ∀ g < 4, EvalsAre s.ct.val[g]! 14 1 2 0 16384 (mods (D.ct k) g)
  (phase : EvalsAre s.phase 14 1 2 0 16384 (co (ph k))) (small : size (ph k) ≤ 2 ^ 52)
/-- A list of weights or of their digits, which is empty if all weights are 0. -/
def Block (l : List I64) (x : O) : Prop := l = [] ∧ x = 0 ∨ Ints l 16384 (co x)
def Cut (l : List (Array I8 8#usize)) (x : O) : Prop := l = [] ∧ x = 0 ∨ Digits l (co x)
structure LaneIs (D : Scene G) (l : ℕ) (n : Lane) : Prop where
  (ls : n.singles.val.length = D.L.cts) (ld : n.digits.val.length = D.L.pairs.length)
  singles : ∀ k ∈ D.cts, Block n.singles.val[k.val]!.val (single D l k)
  digits : ∀ p ∈ D.pairs, Cut n.digits.val[p.val]!.val (weight D l p)
  total : Word n.total ((nth D.lane l).2 - (nth D.lane l).1.2)
def LanesAre (D : Scene G) (L : List Lane) : Prop := L.length = 3 ∧ ∀ l < 3, LaneIs D l L[l]!
def Paired (v : List U64) (f : ℕ → ℤ) : Prop := v.length = 144 ∧ ∀ j < 144, ((v[j]!).val : ℤ) ≡ f j [ZMOD 2 ^ 64]
def Owned (v : List ring.int192.I192) (f : ℕ → ℤ) : Prop := v.length = 24 ∧ ∀ j < 24, big v[j]! ≡ f j [ZMOD 2 ^ 192]
/-- The digits of pair p by claim, the limbs of its two factors, and its constant terms. -/
def digs (D : Scene G) (p : Fin 192) (n : ℕ) : ℤ := co (digit D (n / 16384 / 8) (n / 16384 % 8) p) (n % 16384)
def lims (D : Scene G) (p : Fin 192) (n : ℕ) : ℤ :=
  limbOf (co (if n / 16384 < 6 then both D p else crossed D p)) (n / 16384 % 6) (n % 16384)
def hid (D : Scene G) (p : Fin 192) (j : ℕ) : ℤ :=
  nega 16384 (co (digit D (j / 48) (j / 6 % 8) p)) (limbOf (co (D.dot p D.ct D.ct)) (j % 6)) 0
def own (D : Scene G) (ph : Fin 176 → O) (p : Fin 192) (c : ℕ) : ℤ := co (digit D (c / 8) (c % 8) p * D.dot p ph ph) 0
/-- The sums over the pairs in S. -/
def PairPart (D : Scene G) (ph : Fin 176 → O) (T : Totals) (S : Finset (Fin 192)) : Prop :=
  (∃ w d m acc, w < 8 ∧ Waiting T.digits.val w 24 d ∧ Waiting T.limbs.val w 12 m ∧ SumsAre T.maps 14 1 (16384 * 288) acc ∧
    ∀ n, acc n + ∑ t ∈ range w, prods (d t) (m t) n = ∑ p ∈ S, prods (digs D p) (lims D p) n) ∧
  Paired T.paired.val (fun j => ∑ p ∈ S, hid D p j) ∧ Owned T.own.val fun c => ∑ p ∈ S, own D ph p c
theorem product_bits : PRODUCT_BITS ⦃ b => b.val = 113 ⦄ := by
  unfold PRODUCT_BITS; step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; scalar_tac
theorem mods_mul (x y : O) (g : ℕ) {i : ℕ} (hi : i < 16384) : |matVec (2 ^ 14) 1 (mods x g) (mods y g) i| ≤ 2 ^ 112 ∧
    matVec (2 ^ 14) 1 (mods x g) (mods y g) i ≡ co (x * y) i [ZMOD prime g] := by
  rw [show 2 ^ 14 = 16384 from rfl, matVec_one _ _ hi, co_mul_one _ _ hi]
  exact ⟨(nega_abs_le (fun _ _ => centred_le _ _) (fun _ _ => centred_le _ _) hi).trans (by norm_num),
    nega_modEq (fun _ _ => bmod_modEq _ _) (fun _ _ => bmod_modEq _ _) hi⟩
theorem digit_zero {l d : ℕ} {p} (h : weight D l p = 0) (hd : d < 8) : digit D l d p = 0 :=
  ext_co fun i hi => by rw [co_digit _ _ _ hi, h, co_zero, dg_zero hd]
theorem wrap_modEq (x : ℤ) : wrap x ≡ x [ZMOD 2 ^ 192] := by exact_mod_cast bmod_modEq x (2 ^ 192)
theorem forty {m : Usize} (h : m.val < 3) : 40#u32 * UScalar.cast .U32 m ⦃ s => s.val = 40 * m.val ∧ s.val < 192 ⦄ := by
  have cm : (UScalar.cast .U32 m).val = m.val := by scalar_tac
  exact spec_mono (U32.mul_spec (by rw [cm]; scalar_tac)) fun s hs => by rw [hs, cm]; exact ⟨rfl, by simp; omega⟩
theorem wrap_add {a b : ℤ} (h : a ≡ b [ZMOD 2 ^ 192]) (c : ℤ) : wrap (a + wrap c) ≡ b + c [ZMOD 2 ^ 192] :=
  (wrap_modEq (a + wrap c)).trans (h.add (wrap_modEq c))
/-- The rows below g hold the element. -/
def Upto' (r : ring.residues.Residues) (x : O) (g : ℕ) : Prop :=
  ∃ F, RowsAre r .Q1 16384 F ∧ ∀ g' < g, ∀ i < 16384, F g' i = co x i % prime g'

variable [X : Ext]
theorem write_row {r x} {g : Usize} (hg : g.val < 4) (h : Upto' r x g) {s y} (hs : SumsAre s 14 2 16384 y)
    (e : ∀ i < 16384, |y i| ≤ 2 ^ 113 ∧ y i ≡ co x i [ZMOD prime g]) {β : Type}
    {f : (Slice U64 → ring.residues.Residues) → Slice U64 → Result β} {P : β → Prop}
    (next : ∀ l (back : Slice U64 → ring.residues.Residues), Upto' (back l) x (g + 1) → f back l ⦃ z => P z ⦄) : (do
      let a ← ring.prime.PRIMES
      let p ← Array.index_usize a g
      let (row, back) ← ring.residues.Residues.row_mut r g
      let l ← ring.evals.Sums.residues s p row
      f back l) ⦃ z => P z ⦄ := by
  obtain ⟨F, h1, h2⟩ := h
  refine prime_at hg fun p hp => spec_bind (row_mut_spec h1 g (q1 hg)) fun ⟨row, back⟩ ⟨r1, r2⟩ => ?_
  refine spec_bind (sums_residues hs (by decide) hp row r1.1) fun l hl => next l back
    ⟨_, r2 l (fun i => (l.val[i]!).val) ⟨hl.1, fun _ _ => rfl⟩, fun g' h i hi => ?_⟩
  rw [show g.val - first .Q1 = g.val from rfl, Function.update_apply]
  split_ifs with c
  · exact c ▸ ((hl.2 i hi).2 ((e i hi).1.trans (le_trans (by norm_num) cap_two))).trans (e i hi).2
  · exact h2 g' (by omega) i hi
theorem products_spec {T : Totals} {x y : Usize} (hx : x.val < T.sides.val.length) (hy : y.val < T.sides.val.length) {p : Fin 192}
    (sx : SideIs D ph T.sides.val[x.val]! (D.pair p).1) (sy : SideIs D ph T.sides.val[y.val]! (D.pair p).2) :
    Totals.products T x y ⦃ r => Ints r.1.val (16384 * 12) (lims D p) ∧
      Ints r.2.val (6 * 16384) fun n => limbOf (co (D.dot p D.ct D.ct)) (n / 16384) (n % 16384) ⦄ := by
  have zero {β : Type} {f : ring.evals.Sums → Result β} {P : β → Prop} (next : ∀ s, SumsAre s 14 2 16384 0 → f s ⦃ z => P z ⦄) :
      (do let b ← PRODUCT_BITS; let s ← ring.evals.Sums.zero ring.N b ring.N; f s) ⦃ z => P z ⦄ :=
    spec_bind product_bits fun b hb => spec_bind (sums_zero (e := 14) (by decide) _ n_val b (by omega) _ (by rw [n_val]; decide))
      fun s hs => next s (by rwa [hb, n_val] at hs)
  unfold Totals.products
  refine spec_bind (At.vec _ hx) fun u hu => spec_bind (At.vec _ hy) fun v hv => ?_
  rw [← hu] at sx; rw [← hv] at sy
  refine spec_bind (residues_zero _ _ (by rw [n_val]; decide)) fun z hz => ?_
  rw [n_val] at hz
  simp only [residues_clone, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => Upto' r.1 (both D p) 4 ∧ Upto' r.2.1 (crossed D p) 4 ∧ Upto' r.2.2 (D.dot p D.ct D.ct) 4) ?_ ?_
  · have start (x : O) : Upto' z x 0 := ⟨_, residues_iff.1 hz, by simp⟩
    unfold Totals.products_loop
    refine index_loop _ (fun g (r : _ × _ × _) => Upto' r.1 (both D p) g ∧ Upto' r.2.1 (crossed D p) g ∧ Upto' r.2.2 (D.dot p D.ct D.ct) g)
      _ _ _ _ (by simp) ⟨start _, start _, start _⟩ ?_ ?_
    · rintro g it it' ⟨b, c, h⟩ hg e ⟨h1, h2, h3⟩
      have hg : g.val < 4 := hg
      have add {s z} (hs : SumsAre s 14 2 16384 z) {l l' : alloc.vec.Vec ring.evals.Evals} {a a' : O} (ll : l.val.length = 4)
          (ll' : l'.val.length = 4) (ha : EvalsAre l.val[g.val]! 14 1 2 0 16384 (mods a g)) (ha' : EvalsAre l'.val[g.val]! 14 1 2 0 16384 (mods a' g))
          {β : Type} {f : ring.evals.Sums → Result β} {P : β → Prop}
          (next : ∀ s, SumsAre s 14 2 16384 (z + matVec (2 ^ 14) 1 (mods a g) (mods a' g)) → f s ⦃ z => P z ⦄) : (do
            let e ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) l g
            let e' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) l' g
            let s' ← ring.evals.Sums.add_product s e e'
            f s') ⦃ z => P z ⦄ :=
        spec_bind (At.vec l (ll ▸ hg)) fun e he => spec_bind (At.vec l' (ll' ▸ hg)) fun e' he' =>
          spec_bind (add_product_spec hs (cols := 1) (by decide) (he ▸ ha) (he' ▸ ha') ⟨le_rfl, le_rfl⟩) next
      simp only [Totals.products_loop.body, e, bind_tc_ok]
      refine zero fun s hs => add hs sx.la sy.la (sx.a g hg) (sy.a g hg) fun s1 hs1 => write_row hg h1 hs1 (fun i hi => ?_) fun l1 k1 e1 => ?_
      · rw [zero_add]; exact ⟨(mods_mul _ _ _ hi).1.trans (by norm_num), (mods_mul _ _ _ hi).2⟩
      refine zero fun s hs => add hs sx.lc sy.la (sx.ct g hg) (sy.a g hg) fun s2 hs2 => add hs2 sy.lc sx.la (sy.ct g hg) (sx.a g hg)
        fun s3 hs3 => write_row hg h2 hs3 (fun i hi => ?_) fun l2 k2 e2 => ?_
      · rw [zero_add, Pi.add_apply, crossed, co_add, Scene.dot, Scene.dot, mul_comm (D.s.a (D.pair p).1)]
        exact ⟨(abs_add_le _ _).trans ((add_le_add (mods_mul _ _ _ hi).1 (mods_mul _ _ _ hi).1).trans (by norm_num)),
          (mods_mul _ _ _ hi).2.add (mods_mul _ _ _ hi).2⟩
      refine zero fun s hs => add hs sx.lc sy.lc (sx.ct g hg) (sy.ct g hg) fun s4 hs4 => write_row hg h3 hs4 (fun i hi => ?_) fun l3 k3 e3 =>
        (spec_ok _).2 ⟨_, rfl, e1, e2, e3⟩
      rw [zero_add]; exact ⟨(mods_mul _ _ _ hi).1.trans (by norm_num), (mods_mul _ _ _ hi).2⟩
    · rintro it it' ⟨b, c, h⟩ e h
      simp only [Totals.products_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨b, c, h⟩ ⟨h1, h2, h3⟩
  have whole {r x} (h : Upto' r x 4) : Residues r .Q1 16384 (co x) := by
    obtain ⟨F, a, b⟩ := h
    exact a.residues fun g hg i hi => (b g hg i hi).trans (by rw [show first .Q1 + g = g from zero_add g])
  have := usize_big
  refine spec_bind (limbs_spec (whole h1)) fun m hm => spec_bind (limbs_spec (whole h2)) fun m' hm' => ?_
  refine spec_bind (extend_spec' _ (fun _ => rfl) m _ (by rw [deref_val, hm.1, hm'.1]; omega)) fun w hw => ?_
  refine spec_bind (limbs_spec (whole h3)) fun m'' hm'' => (spec_ok _).2 ⟨⟨by rw [hw, List.length_append, deref_val, hm.1, hm'.1], fun n hn => ?_⟩, hm''⟩
  rw [hw, deref_val, lims, List.getElem!_eq_getElem?_getD]
  split_ifs with q
  · rw [List.getElem?_append_left (by rw [hm.1]; omega), ← List.getElem!_eq_getElem?_getD, hm.2 n (by omega), Nat.mod_eq_of_lt q]
  · rw [List.getElem?_append_right (by rw [hm.1]; omega), ← List.getElem!_eq_getElem?_getD, hm.1, hm'.2 _ (by omega)]
    dsimp only
    rw [show (n - 6 * 16384) / 16384 = n / 16384 % 6 by omega, show (n - 6 * 16384) % 16384 = n % 16384 by omega]
/-- The constant terms of the digits times row m of a list. -/
theorem row_constants {d : Slice (Array I8 8#usize)} {w : O} {dd : ℕ → O} (hd : Digits d.val (co w)) (e : ∀ k, ∀ i < 16384, co (dd k) i = dg k (co w i))
    {x : Slice I64} {r : ℕ} {y : ℕ → ℕ → ℤ} (hx : Ints x.val (r * 16384) fun n => y (n / 16384) (n % 16384)) (r6 : r ≤ 6)
    (small : ∀ m, ∀ i < 16384, |y m i| ≤ 2 ^ 40) {m : Usize} (hm : m.val < r) {β : Type} {f : Array I64 8#usize → Result β} {P : β → Prop}
    (next : ∀ a : Array I64 8#usize, (∀ k < 8, (a.val[k]!).val = nega 16384 (co (dd k)) (y m) 0) → f a ⦃ z => P z ⦄) : (do
      let i ← ring.N * m
      let j ← m + 1#usize
      let i' ← ring.N * j
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I64) x ⟨i, i'⟩
      let a ← constants d s
      f a) ⦃ z => P z ⦄ := by
  refine spec_bind (mul_is (n := 16384 * m) (by rw [n_val]) (by omega)) fun a ha => spec_bind (add_is (n := m + 1) rfl (by omega)) fun j hj => ?_
  refine spec_bind (mul_is (n := 16384 * (m + 1)) (by rw [n_val, hj]) (by omega)) fun b hb => ?_
  refine spec_bind (At.part x (by omega) (by rw [hx.1]; omega)) fun s hs => ?_
  refine spec_bind (constants_spec hd.1 (y := y m) ⟨by omega, fun i hi => ?_⟩ (small m)) fun c hc => next c fun k hk => ?_
  · rw [hs.2.1 i (by omega), hx.2 _ (by omega), ha]
    dsimp only
    rw [(at_row hi).1, (at_row hi).2]
  · exact (hc k hk).trans (nega_congr (fun i hi => (hd.2 i hi k hk).trans (e k i hi).symm) (fun _ _ => rfl) (by decide))
theorem add_constants_spec {T : Totals} {f g} (hf : Paired T.paired.val f) (hg : Owned T.own.val g) {l : Usize} (hl : l.val < 3) {p : Fin 192}
    {d : Slice (Array I8 8#usize)} (hd : Digits d.val (co (weight D l p))) {h o : Slice I64}
    (hh : Ints h.val (6 * 16384) fun n => limbOf (co (D.dot p D.ct D.ct)) (n / 16384) (n % 16384))
    (ho : Ints o.val (3 * 16384) fun n => third (n / 16384) (co (D.dot p ph ph) (n % 16384))) (small : size (D.dot p ph ph) ≤ 2 ^ 118) :
    Totals.add_constants T l d h o ⦃ r => r = { T with paired := r.paired, own := r.own } ∧
      Paired r.paired.val (fun j => f j + if j / 48 = l then hid D p j else 0) ∧
      Owned r.own.val fun c => g c + if c / 8 = l then own D ph p c else 0 ⦄ := by
  have dig (k : ℕ) (i : ℕ) (hi : i < 16384) := co_digit (D := D) l k p hi
  unfold Totals.add_constants
  refine spec_bind (Pₘ := fun r => r = { T with paired := r.paired } ∧
    Paired r.paired.val fun j => f j + if j / 48 = l then hid D p j else 0) ?_ ?_
  · unfold Totals.add_constants_loop0
    refine index_loop _ (fun m (r : Totals) => r = { T with paired := r.paired } ∧
      Paired r.paired.val fun j => f j + if j / 48 = l ∧ j % 6 < m then hid D p j else 0) _ _ _ _ (by simp) ⟨rfl, by simpa using hf⟩ ?_ ?_
    · rintro m it it' r hm e ⟨h1, h2⟩
      rw [limbs_val] at hm
      simp only [Totals.add_constants_loop0.body, e, bind_tc_ok]
      refine row_constants hd dig hh le_rfl (fun m i _ => (limb_le _ _ _).trans (by norm_num)) hm fun a ha => ?_
      refine spec_bind (Pₘ := fun r => r = { T with paired := r.paired } ∧
        Paired r.paired.val fun j => f j + if j / 48 = l ∧ j % 6 < m + 1 then hid D p j else 0) ?_ fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
      unfold Totals.add_constants_loop0_loop0
      refine index_loop _ (fun k (r : Totals) => r = { T with paired := r.paired } ∧ Paired r.paired.val fun j =>
        f j + if j / 48 = l ∧ (j % 6 < m ∨ j % 6 = m ∧ j / 6 % 8 < k) then hid D p j else 0) _ _ _ _ (by simp) ⟨h1, by simpa using h2⟩ ?_ ?_
      · rintro k it it' r hk e ⟨h1, h2⟩
        rw [digits_val] at hk
        simp only [Totals.add_constants_loop0_loop0.body, e, bind_tc_ok, Std.lift]
        refine spec_bind (mul_is (n := 8 * l) (by rw [digits_val]) (by omega)) fun b hb => spec_bind (add_is (n := 8 * l + k) (by rw [hb]) (by omega))
          fun c hc => spec_bind (mul_is (n := 6 * (8 * l + k)) (by rw [limbs_val, hc]) (by omega)) fun c' hc' => ?_
        refine spec_bind (add_is (n := 6 * (8 * l + k) + m) (by rw [hc']) (by omega)) fun j hj => ?_
        have jl : j.val < r.paired.val.length := by rw [h2.1]; omega
        refine spec_bind (At.vec _ jl) fun u hu => spec_bind (At.arr a hk) fun v hv => spec_bind (At.vec_cell _ jl) fun ⟨_, back⟩ ⟨_, hb⟩ =>
          (spec_ok _).2 ⟨_, rfl, by rw [h1], by rw [hb, List.length_set, h2.1], fun j' hj' => ?_⟩
        have old := h2.2 j' hj'
        rw [hb, set_get _ _ _ jl]
        dsimp only at old ⊢
        split_ifs with q q1 q1
        · rw [if_neg (by omega), add_zero, q, ← hu] at old
          rw [core.num.U64.wrapping_add_val_eq, size64, Int.natCast_mod, Nat.cast_add, hcast64, hv, ha k hk, hid, q,
            show j.val / 48 = l by omega, show j.val / 6 % 8 = k by omega, show j.val % 6 = m by omega]
          exact (Int.mod_modEq _ _).trans (old.add (Int.mod_modEq _ _))
        · omega
        · rwa [if_pos (by omega)] at old
        · rwa [if_neg (by omega)] at old
      · rintro it it' r e ⟨h1, h2⟩
        simp only [Totals.add_constants_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h1, h2.1, fun j hj => (h2.2 j hj).trans (by
          dsimp only; rw [digits_val, if_congr (show _ ↔ j / 48 = l ∧ j % 6 < m + 1 by omega) rfl rfl])⟩
    · rintro it it' r e ⟨h1, h2⟩
      simp only [Totals.add_constants_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2.1, fun j hj => (h2.2 j hj).trans (by
        dsimp only; rw [limbs_val, if_congr (show _ ↔ j / 48 = l by omega) rfl rfl])⟩
  rintro T' ⟨e1, p1⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ → ℤ, ∀ c m, t c m =
    nega 16384 (co (digit D l (c % 8) p)) (fun i => third m (co (D.dot p ph ph) i)) 0 * 2 ^ (40 * m) := ⟨_, fun _ _ => rfl⟩
  unfold Totals.add_constants_loop1
  refine index_loop _ (fun m (r : Totals) => r = { T' with own := r.own } ∧
    Owned r.own.val fun c => g c + if c / 8 = l then ∑ m' ∈ range m, t c m' else 0) _ _ _ _ (by simp) ⟨rfl, by rw [e1]; simpa using hg⟩ ?_ ?_
  · rintro m it it' r hm e ⟨h1, h2⟩
    have hm : m.val < 3 := hm
    simp only [Totals.add_constants_loop1.body, e, bind_tc_ok, secret_new]
    refine row_constants hd dig (y := fun m i => third m (co (D.dot p ph ph) i)) ho (by decide)
      (fun m i _ => third_le (by exact_mod_cast abs_co_le small i) m) hm fun a ha => ?_
    refine spec_bind (Pₘ := fun r => r = { T' with own := r.own } ∧
      Owned r.own.val fun c => g c + if c / 8 = l then ∑ m' ∈ range (m + 1), t c m' else 0) ?_ fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    unfold Totals.add_constants_loop1_loop0
    refine index_loop _ (fun k (r : Totals) => r = { T' with own := r.own } ∧ Owned r.own.val fun c =>
      g c + if c / 8 = l then ∑ m' ∈ range (if c % 8 < k then m + 1 else m), t c m' else 0) _ _ _ _ (by simp) ⟨h1, by simpa using h2⟩ ?_ ?_
    · rintro k it it' r hk e ⟨h1, h2⟩
      rw [digits_val] at hk
      simp only [Totals.add_constants_loop1_loop0.body, e, bind_tc_ok, Std.lift, secret_deref, deref_mut_eq]
      refine spec_bind (mul_is (n := 8 * l) (by rw [digits_val]) (by omega)) fun b hb => spec_bind (add_is (n := 8 * l + k) (by rw [hb]) (by omega))
        fun j hj => ?_
      have jl : j.val < r.own.val.length := by rw [h2.1]; omega
      refine spec_bind (At.vec _ jl) fun u hu => spec_bind (At.arr a hk) fun v hv => spec_bind (from_i64_spec v) fun v' hv' => ?_
      have j1 : j.val / 8 = l ∧ j.val % 8 = k ∧ ∀ j' ≠ j.val, j' / 8 = l → (j' % 8 < k + 1 ↔ j' % 8 < k) := ⟨by omega, by omega, by omega⟩
      refine spec_bind (forty hm) fun s hs => spec_bind (shl_spec _ s hs.2) fun w hw => ?_
      refine spec_bind (big_add _ _) fun z hz => spec_bind (At.vec_cell _ jl) fun ⟨_, back⟩ ⟨_, hb⟩ =>
        (spec_ok _).2 ⟨_, rfl, by rw [h1], by rw [hb, List.length_set, h2.1], fun j' hj' => ?_⟩
      have old := h2.2 j' hj'
      rw [hb, set_get _ _ _ jl]
      dsimp only at old ⊢
      by_cases q : j' = j.val
      · rw [q, if_pos j1.1, j1.2.1, if_neg (lt_irrefl _), ← hu] at old
        rw [if_pos q, q, if_pos j1.1, j1.2.1, if_pos (Nat.lt_succ_self _), sum_range_succ, ← add_assoc, hz, hw, hv', hv, ha k hk, hs.1,
          ht j m, j1.2.1]
        exact wrap_add old _
      · rw [if_neg q]
        by_cases q' : j' / 8 = l
        · rw [if_congr (j1.2.2 j' q q') rfl rfl]; exact old
        · rw [if_neg q'] at old; rw [if_neg q']; exact old
    · rintro it it' r e ⟨h1, h2⟩
      simp only [Totals.add_constants_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2.1, fun j hj => (h2.2 j hj).trans (by dsimp only; rw [digits_val, if_pos (show j % 8 < 8 by omega)])⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [Totals.add_constants_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [h1, e1], by rw [h1]; exact p1, h2.1, fun c hc => (h2.2 c hc).trans ?_⟩
    dsimp only
    split_ifs with q
    · rw [own, q, co_mul_one _ _ (by decide), thirds_nega, sum_congr rfl fun m _ => ht c m]; rfl
    · rfl
end Refine.MoulinUnaided.Engine.Op
