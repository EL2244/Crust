import Refine.MoulinUnaided.Proof.Engine.OpenPairs
/-! # src/engine/openings.rs: the sums over pairs and ciphertexts -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings
variable {G : Setup} {D : Scene G} {ph : Fin 176 → O}

/-- The kept sides are those of the ciphertexts held. -/
def SidePart (D : Scene G) (ph : Fin 176 → O) (T : Totals) (held : List ℕ) (time : ℕ) : Prop := RecentIs T.recent held time ∧
  T.sides.val.length = held.length ∧ ∀ s < held.length, ∀ k ∈ D.cts, held[s]? = some k.val → SideIs D ph T.sides.val[s]! k
def one (D : Scene G) (j : ℕ) (k : Fin 176) : ℤ := nega 16384 (co (single D (j / 4) k)) (fun i => co (D.ct k) i % prime (j % 4)) 0
/-- Sum number j = 4 l + g runs over the ciphertexts in A j. -/
def SumsPart (D : Scene G) (T : Totals) (A : ℕ → Finset (Fin 176)) : Prop :=
  T.singles.val.length = 12 ∧ T.single.val.length = 12 ∧ ∀ j < 12, (∃ x, SumsAre T.singles.val[j]! 14 2 16384 x ∧
    ∀ i < 16384, x i = ∑ k ∈ A j, nega 16384 (mods (D.s.a k) (j % 4)) (co (single D (j / 4) k)) i) ∧
    (T.single.val[j]!).val = ∑ k ∈ A j, one D j k
def SinglePart (D : Scene G) (T : Totals) (A : Finset (Fin 176)) : Prop := T.added.val.length = D.L.cts ∧
  (∀ k ∈ D.cts, T.added.val[k.val]! = true ↔ k ∈ A) ∧ A ⊆ D.cts ∧ SumsPart D T fun _ => A
/-- The sums over pairs stay. -/
def Kept (T S : Totals) : Prop := S.digits = T.digits ∧ S.limbs = T.limbs ∧ S.maps = T.maps ∧ S.paired = T.paired ∧ S.own = T.own
theorem Kept.pairs {T S A} (h : Kept T S) (p : PairPart D ph T A) : PairPart D ph S A := by
  obtain ⟨a, b, c, d, e⟩ := h; unfold PairPart; rw [a, b, c, d, e]; exact p
theorem SumsPart.congr {T A A'} (h : SumsPart D T A) (e : ∀ j < 12, A j = A' j) : SumsPart D T A' :=
  ⟨h.1, h.2.1, fun j hj => e j hj ▸ h.2.2 j hj⟩
theorem single_bits : SINGLE_BITS ⦃ b => b.val = 114 ⦄ := by
  unfold SINGLE_BITS; step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; scalar_tac
theorem own_bits : engine.multiply.OWN_BITS ⦃ b => b.val = 118 ⦄ := by
  unfold engine.multiply.OWN_BITS engine.multiply.PHASE_BITS; step as ⟨a, ha⟩; step as ⟨b, hb⟩; scalar_tac
theorem uncell_le (w : Cell → Fp) {i : ℕ} (hi : i < 16384) : |co (uncell fun c => 16384 * w c) i| ≤ 2 ^ 43 := co_uncell w hi ▸ val_le _
theorem rem_le (x : ℤ) (g : ℕ) : |x % prime g| ≤ 2 ^ 50 := by
  have := Int.emod_lt_of_pos x (prime_pos g); have := Int.emod_nonneg x (prime_pos g).ne'
  have : (prime g : ℤ) < 2 ^ 50 := by exact_mod_cast prime_range.2
  rw [abs_le]; omega
theorem one_le (j : ℕ) (k : Fin 176) : |one D j k| ≤ 2 ^ 107 := by
  have a : ∀ i < 16384, |co (single D (j / 4) k) i| ≤ 2 ^ 43 := fun _ hi => uncell_le _ hi
  rw [one]; exact (nega_abs_le a (fun _ _ => rem_le _ _) (by decide)).trans (by norm_num)
theorem ones_le (j : ℕ) (A : Finset (Fin 176)) : |∑ k ∈ A, one D j k| ≤ 2 ^ 115 :=
  (abs_sum_le _ _ (n := 176) ((card_le_univ A).trans (by simp)) (by positivity) fun k _ => one_le j k).trans (by norm_num)
theorem bmod128 (x : ℤ) : Int.bmod x (2 ^ 128) ≡ x [ZMOD 2 ^ 128] := by exact_mod_cast bmod_modEq x (2 ^ 128)
theorem exact128 (a : I128) {x : ℤ} (h : a.val ≡ x [ZMOD 2 ^ 128]) (hx : |x| ≤ 2 ^ 107) : a.val = x := by
  have : -2 ^ 127 ≤ a.val ∧ a.val < 2 ^ 127 := by scalar_tac
  rw [abs_le] at hx; unfold Int.ModEq at h; omega
theorem fit128 {x : ℤ} (h : |x| ≤ 2 ^ 116) : I128.min ≤ x ∧ x ≤ I128.max := by rw [abs_le] at h; rw [I128.min_eq, I128.max_eq]; omega
theorem widen64 (a : I64) : (IScalar.cast .I128 a).val = a.val := by scalar_tac
theorem widen_word (c : U64) : (UScalar.hcast .I128 c).val = c.val := by
  rw [UScalar.hcast_val_eq]; have := lt64 c; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem constant_term {lw : Slice I64} {row : Slice U64} {x y : ℕ → ℤ} (hx : Ints lw.val 16384 x) (hy : Words row.val 16384 y) {s : I128}
    (hs : s.val = x 0 * y 0) (small : |nega 16384 x y 0| ≤ 2 ^ 107) :
    Totals.add_single_loop0_loop0 ⟨1#usize, ring.N⟩ lw row s ⦃ r => r.val = nega 16384 x y 0 ⦄ := by
  unfold Totals.add_single_loop0_loop0
  refine index_loop _ (fun i (r : I128) => 1 ≤ i ∧ r.val ≡ ∑ j ∈ range i, if j ≤ 0 then x j * y (0 - j) else -(x j * y (16384 + 0 - j))
    [ZMOD 2 ^ 128]) _ _ _ _ (by rw [n_val]; simp) ⟨le_rfl, by simp [hs]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, h⟩
    rw [n_val] at hi
    simp only [Totals.add_single_loop0_loop0.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (At.slice lw (hx.1 ▸ hi)) fun a ha => spec_bind (sub_is (n := 16384 - i) (by rw [n_val]; omega)) fun b hb => ?_
    refine spec_bind (At.slice row (by rw [hy.1]; omega)) fun c hc => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [core.num.I128.wrapping_sub_val_eq, core.num.I128.wrapping_mul_val_eq, widen64, widen_word, ha, hc, hx.2 i hi, hy.2 _ (by omega), hb, sum_range_succ,
      if_neg (by omega), ← sub_eq_add_neg]
    exact (bmod128 _).trans (h.sub (bmod128 _))
  · rintro it it' r e ⟨-, h⟩
    simp only [Totals.add_single_loop0_loop0.body, e, bind_tc_ok]
    rw [n_val] at h
    exact (spec_ok _).2 ⟨_, rfl, exact128 r h small⟩

variable [X : Ext]
theorem add_single_spec {T : Totals} {A} (h : SumsPart D T A) {l a : Usize} (hl : l.val < 3) {k : Fin 176} (new : ∀ j : ℕ, j / 4 = l.val → k ∉ A j)
    {lw : Slice I64} (hw : Block lw.val (single D l k)) (ha : a.val < T.sides.val.length) (side : SideIs D ph T.sides.val[a.val]! k)
    {r} (hr : Holds r .Q1 1 1 fun _ => D.ct k) : Totals.add_single T l lw a r ⦃ S => S = { T with singles := S.singles, single := S.single } ∧
      SumsPart D S fun j => if j / 4 = l then insert k (A j) else A j ⦄ := by
  have hr := residues_iff.1 (holds_one.1 hr)
  unfold Totals.add_single
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨rfl, h.1, h.2.1, fun j hj => ?_⟩
  swap
  · have z : single D l k = 0 := (hw.resolve_right fun q => c (UScalar.eq_of_val_eq (by rw [n_val]; simpa using q.1))).2
    obtain ⟨⟨x, h1, h2⟩, h3⟩ := h.2.2 j hj
    dsimp only
    split_ifs with q
    · refine ⟨⟨x, h1, fun i hi => ?_⟩, ?_⟩ <;> rw [sum_insert (new j q)]
      · rw [q, z, h2 i hi, q, nega]; simp [co_zero]
      · rw [one, q, z, nega_zero_left _ fun i _ => co_zero i, zero_add, h3]
    · exact ⟨⟨x, h1, h2⟩, h3⟩
  have hw : Ints lw.val 16384 (co (single D l k)) := hw.resolve_left fun q => by
    have := congrArg UScalar.val c; rw [n_val] at this; simp [q.1] at this
  refine spec_bind single_bits fun b hb => spec_bind (evals_of (e := 14) (by decide) _ n_val b (by omega) lw hw (by decide)
    fun i hi => (uncell_le _ hi).trans_lt (by norm_num)) fun ew hew => ?_
  rw [hb] at hew
  unfold Totals.add_single_loop0
  refine index_loop _ (fun g (S : Totals) => S = { T with singles := S.singles, single := S.single } ∧
    SumsPart D S fun j => if j / 4 = l ∧ j % 4 < g then insert k (A j) else A j) _ _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro g it it' S hg e ⟨h1, h2, h3, h4⟩
    have hg : g.val < 4 := hg
    simp only [Totals.add_single_loop0.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (mul_is (n := 4 * l) rfl (by omega)) fun i1 e1 => spec_bind (add_is (n := 4 * l + g) (by rw [e1]) (by omega)) fun j hj => ?_
    have j1 : j.val < 12 ∧ j.val / 4 = l ∧ j.val % 4 = g ∧ ∀ j' ≠ j.val, (j' / 4 = l ∧ j' % 4 < g + 1 ↔ j' / 4 = l ∧ j' % 4 < g) :=
      ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨⟨x, s1, s2⟩, s3⟩ := h4 j j1.1
    dsimp only at s2 s3
    rw [if_neg (by omega)] at s2 s3
    refine spec_bind (At.vec_cell _ (h2 ▸ j1.1)) fun ⟨s, back⟩ ⟨es, eb⟩ => spec_bind (At.vec _ (by rw [h1]; exact ha)) fun sd hsd => ?_
    rw [h1] at hsd; rw [← hsd] at side
    refine spec_bind (At.vec _ (side.la ▸ hg)) fun ea hea => ?_
    refine spec_bind (add_product_spec (es ▸ s1) (cols := 1) (by decide) (hea ▸ side.a g hg) hew ⟨le_rfl, le_rfl⟩) fun s' hs' => ?_
    refine spec_bind (row_spec hr g (q1 hg)) fun row hrow => spec_bind (At.slice lw (by rw [hw.1]; decide)) fun u hu => ?_
    refine spec_bind (row_spec hr g (q1 hg)) fun row' hrow' => spec_bind (At.slice row' (by rw [hrow'.1]; decide)) fun v hv => ?_
    rw [show first .Q1 + (g.val - first .Q1) = g.val from zero_add _] at hrow hrow'
    have eu : (IScalar.cast .I128 u).val = co (single D l k) 0 := by rw [widen64, hu]; exact hw.2 0 (by decide)
    have ev : (UScalar.hcast .I128 v).val = co (D.ct k) 0 % prime g := by rw [widen_word, hv]; exact hrow'.2 0 (by decide)
    have fit := fit128 (x := co (single D l k) 0 * (co (D.ct k) 0 % prime g)) (by
      rw [abs_mul]; exact (mul_le_mul (uncell_le _ (by decide)) (rem_le _ _) (abs_nonneg _) (by positivity)).trans (by norm_num))
    have o : one D j k = nega 16384 (co (single D l k)) (fun i => co (D.ct k) i % prime g) 0 := by rw [one, j1.2.1, j1.2.2.1]
    refine spec_bind (I128.mul_spec (eu ▸ ev ▸ fit.1) (eu ▸ ev ▸ fit.2)) fun m hm => ?_
    refine spec_bind (constant_term hw hrow (by rw [hm, eu, ev]) (o ▸ one_le j k)) fun t ht => ?_
    refine spec_bind (mul_is (n := 4 * l) rfl (by omega)) fun i2 e2 => spec_bind (add_is (n := j) (by rw [e2, hj]) (by omega)) fun j' hj' => ?_
    refine spec_bind (At.vec_cell _ (by rw [h3, hj']; exact j1.1)) fun ⟨y, back'⟩ ⟨ey, eb'⟩ => ?_
    dsimp only at ey
    have sum : y.val + t.val = ∑ k' ∈ insert k (A j), one D j k' := by rw [sum_insert (new j j1.2.1), ey, hj', s3, ht, o, add_comm]
    have fit' := fit128 ((ones_le (D := D) j (insert k (A j))).trans (by norm_num))
    refine spec_bind (I128.add_spec (sum ▸ fit'.1) (sum ▸ fit'.2)) fun z hz => (spec_ok _).2
      ⟨_, rfl, by rw [h1], by rw [eb, List.length_set, h2], by rw [eb', List.length_set, h3], fun j'' hj'' => ?_⟩
    dsimp only
    rw [eb, eb', hj', set_get _ _ _ (h2 ▸ j1.1), set_get _ _ _ (h3 ▸ j1.1)]
    by_cases q : j'' = j.val
    · rw [if_pos q, if_pos q, q, if_pos ⟨j1.2.1, j1.2.2.1 ▸ Nat.lt_succ_self _⟩]
      refine ⟨⟨_, hs', fun i hi => ?_⟩, hz.trans sum⟩
      rw [sum_insert (new j j1.2.1), Pi.add_apply, s2 i hi, show 2 ^ 14 = 16384 from rfl, matVec_one _ _ hi, j1.2.1, j1.2.2.1, add_comm]
    · rw [if_neg q, if_neg q, if_congr (j1.2.2.2 j'' q) rfl rfl]; exact h4 j'' hj''
  · rintro it it' S e ⟨h1, h2⟩
    simp only [Totals.add_single_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.congr fun j _ => if_congr (by simp; omega) rfl rfl⟩
variable {P : Signer G} {c : crs.Crs} (hc : CrsIs P D c) {ct : Slice ring.residues.Residues} (hct : CtsAre ct.val D) {L : Slice Lane}
  (hL : LanesAre D L.val) {k : Fin 176} (hk : k ∈ D.cts) {n : Usize} (hn : n.val = k)
omit X in
theorem mem_cts {k : Fin 176} : k ∈ D.cts ↔ k.val < D.L.cts := by simp [Scene.cts]
include hct hL hk hn in
theorem add_lanes (body : Span × Totals → Result (ControlFlow (Span × Totals) Totals)) {a : Usize}
    (hb : ∀ it T, body (it, T) = Totals.side_loop1.body ct L n a it T) {T : Totals} {A} (h : SumsPart D T fun _ => A) (new : k ∉ A)
    (ha : a.val < T.sides.val.length) (side : SideIs D ph T.sides.val[a.val]! k) :
    loop body (⟨0#usize, engine.params.LANES⟩, T) ⦃ S => S = { T with singles := S.singles, single := S.single } ∧
      SumsPart D S fun _ => insert k A ⦄ := by
  refine index_loop _ (fun l (S : Totals) => S = { T with singles := S.singles, single := S.single } ∧
    SumsPart D S fun j => if j / 4 < l then insert k A else A) _ _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro l it it' S hl e ⟨h1, h2⟩
    rw [lanes_val] at hl
    simp only [hb, Totals.side_loop1.body, e, bind_tc_ok]
    refine spec_bind (At.slice L (hL.1 ▸ hl)) fun ln hln => ?_
    have lane := hln ▸ hL.2 l hl
    refine spec_bind (At.vec _ (by rw [lane.ls, hn]; exact mem_cts.1 hk)) fun v hv => ?_
    refine spec_bind (At.slice ct (by rw [hct.1, hn]; exact mem_cts.1 hk)) fun r hr => ?_
    refine spec_bind (add_single_spec (ph := ph) h2 hl (k := k) (fun j q => by rw [if_neg (by omega)]; exact new)
      (by rw [deref_val, hv, hn]; exact lane.singles k hk) (by rw [h1]; exact ha) (by rw [h1]; exact side) (by rw [hr, hn]; exact hct.2 k hk))
      fun S' ⟨e1, e2⟩ => (spec_ok _).2 ⟨_, rfl, by rw [e1, h1], e2.congr fun j _ => ?_⟩
    split_ifs <;> first | rfl | omega
  · rintro it it' S e ⟨h1, h2⟩
    simp only [hb, Totals.side_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.congr fun j hj => if_pos (by rw [lanes_val]; omega)⟩
include hc hct hk hn in
theorem side_evals : Totals.side_loop0 ⟨0#usize, 4#usize⟩ c ct n (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ r =>
    r.1.val.length = 4 ∧ r.2.val.length = 4 ∧ (∀ g < 4, EvalsAre r.1.val[g]! 14 1 2 0 16384 (mods (D.s.a k) g)) ∧
      ∀ g < 4, EvalsAre r.2.val[g]! 14 1 2 0 16384 (mods (D.ct k) g) ⦄ := by
  have make {r x} (h : Residues r .Q1 16384 (co x)) {g : Usize} (hg : g.val < 4) {β : Type} {f : ring.evals.Evals → Result β} {Q : β → Prop}
      (next : ∀ e, EvalsAre e 14 1 2 0 16384 (mods x g) → f e ⦃ z => Q z ⦄) : (do
        let s ← ring.residues.Residues.centred_row r g 0#usize ring.N
        let b ← PRODUCT_BITS
        let e ← ring.evals.Evals.of ring.N b (alloc.vec.Vec.deref s)
        f e) ⦃ z => Q z ⦄ := by
    refine spec_bind (centred_row_spec h g 0#usize ring.N (q1 hg) (by rw [n_val]; rfl)) fun s hs => spec_bind product_bits fun b hb => ?_
    refine spec_bind (evals_of (e := 14) (n := 16384) (by decide) _ n_val b (by omega) _ (x := mods x g) (by simpa [n_val] using hs : Ints _ _ fun i => Int.bmod (co x i) (prime g)) (by decide)
      fun i _ => (centred_le _ _).trans_lt (by norm_num)) fun e he => next e (by rwa [hb] at he)
  obtain ⟨ra, e1, e2⟩ := hc.a k hk
  obtain ⟨lt, e1⟩ := List.getElem?_eq_some_iff.1 e1
  unfold Totals.side_loop0
  refine index_loop _ (fun g (r : alloc.vec.Vec _ × alloc.vec.Vec _) => r.1.val.length = g ∧ r.2.val.length = g ∧
    (∀ g' < g, EvalsAre r.1.val[g']! 14 1 2 0 16384 (mods (D.s.a k) g')) ∧ ∀ g' < g, EvalsAre r.2.val[g']! 14 1 2 0 16384 (mods (D.ct k) g'))
    _ _ _ _ (by simp) ⟨rfl, rfl, by simp, by simp⟩ ?_ ?_
  · rintro g it it' ⟨u, v⟩ hg e ⟨h1, h2, h3, h4⟩
    have hg : g.val < 4 := hg
    dsimp only at h1 h2 h3 h4
    simp only [Totals.side_loop0.body, e, bind_tc_ok, secret_deref, crs.Crs.impl.a]
    refine spec_bind (At.vec _ (hn ▸ lt)) fun r hr => make (x := D.s.a k) (by rw [hr, hn, getElem!_pos c.a.val k.val lt, e1]; exact e2) hg fun a ha => ?_
    refine spec_bind (push_is u a (by omega)) fun u' hu => spec_bind (At.slice ct (by rw [hct.1, hn]; exact mem_cts.1 hk)) fun r' hr' => ?_
    refine make (x := D.ct k) (by rw [hr', hn]; exact holds_one.1 (hct.2 k hk)) hg fun b hb => spec_bind (push_is v b (by omega)) fun v' hv =>
      (spec_ok _).2 ⟨_, rfl, by simp [hu, h1], by simp [hv, h2], fun g' h => ?_, fun g' h => ?_⟩
    · rw [hu, bang_push, h1]; split_ifs with q
      exacts [q ▸ ha, h3 g' (by omega)]
    · rw [hv, bang_push, h2]; split_ifs with q
      exacts [q ▸ hb, h4 g' (by omega)]
  · rintro it it' ⟨u, v⟩ e h
    simp only [Totals.side_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
include hc hct hL hk hn in
theorem side_spec {l : Slice I64} (hp : PhasesAre l.val D ph) {T : Totals} {held time A} (h1 : SidePart D ph T held time) (ht : time < 2 ^ 31)
    (h2 : SinglePart D T A) : Totals.side T c ct l L n ⦃ r => Kept T r.2 ∧
      SinglePart D r.2 (insert k A) ∧ ∃ held', SidePart D ph r.2 held' (time + 1) ∧
      held'[r.1.val]? = some k.val ∧ (r.2.recent.used.val[r.1.val]!).val = time + 1 ∧
      (∀ s < held'.length, s ≠ r.1.val → (r.2.recent.used.val[s]!).val ≤ time) ∧
      ∀ s < held.length, (T.recent.used.val[s]!).val = time → (∀ s' < held.length, s' ≠ s → (T.recent.used.val[s']!).val < time) →
        held'[s]? = held[s]? ⦄ := by
  have kl := mem_cts.1 hk
  have al : n.val < T.added.val.length := by rw [h2.1, hn]; exact kl
  unfold Totals.side
  refine spec_bind (position_spec h1.1 ht n) ?_
  rintro ⟨⟨a, fresh⟩, rc⟩ ⟨held', p1, p2, p3, p4, p5, p6⟩
  dsimp only at p1 p2 p3 p4 p5
  rw [hn] at p2 p5
  have lt := (List.getElem?_eq_some_iff.1 p2).1
  have tail (body : Totals → Result Totals) (sides : alloc.vec.Vec Side)
      (hb : ∀ S, SumsPart D S (fun _ => A) → k ∉ A → a.val < S.sides.val.length → SideIs D ph S.sides.val[a.val]! k →
        body S ⦃ S' => S' = { S with singles := S'.singles, single := S'.single } ∧ SumsPart D S' fun _ => insert k A ⦄)
      (hs : SidePart D ph { T with recent := rc, sides := sides } held' (time + 1)) : (do
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) T.added n
        if b then ok (a, { T with recent := rc, sides := sides }) else do
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) T.added n
          let S ← body { T with recent := rc, sides := sides, added := back true }
          ok (a, S)) ⦃ r => Kept T r.2 ∧
      SinglePart D r.2 (insert k A) ∧ ∃ held', SidePart D ph r.2 held' (time + 1) ∧
      held'[r.1.val]? = some k.val ∧ (r.2.recent.used.val[r.1.val]!).val = time + 1 ∧
      (∀ s < held'.length, s ≠ r.1.val → (r.2.recent.used.val[s]!).val ≤ time) ∧
      ∀ s < held.length, (T.recent.used.val[s]!).val = time → (∀ s' < held.length, s' ≠ s → (T.recent.used.val[s']!).val < time) →
        held'[s]? = held[s]? ⦄ := by
    refine spec_bind (At.vec _ al) fun b eb => ite_spec (fun q => ?_) fun q => ?_
    · have : k ∈ A := (h2.2.1 k hk).1 (by rw [← hn, ← eb, q])
      exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by rw [insert_eq_of_mem this]; exact h2, held', hs, p2, p3, p4, p6⟩
    · have new : k ∉ A := fun m => q (by rw [eb, hn]; exact (h2.2.1 k hk).2 m)
      refine spec_bind (At.vec_cell _ al) fun ⟨_, back⟩ ⟨_, e⟩ => ?_
      refine spec_bind (hb _ h2.2.2.2 new (hs.2.1 ▸ lt) (hs.2.2 a lt k hk p2)) fun S ⟨e1, e2⟩ => (spec_ok _).2
        ⟨by rw [e1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨by rw [e1]; simp [e, h2.1], fun k' hk' => ?_, insert_subset hk h2.2.2.1, e2⟩, held', by rw [e1]; exact hs, p2,
          by rw [e1]; exact p3, by rw [e1]; exact p4, p6⟩
      rw [e1]
      dsimp only
      rw [e, set_get _ _ _ al, mem_insert, ← h2.2.1 k' hk', hn]
      split_ifs with c
      · simp [Fin.ext c]
      · simp [Fin.ext_iff, c]
  refine ite_spec (fun q => ?_) fun q => ?_
  · rw [if_pos q] at p5
    have cap := k.isLt
    refine spec_bind (mul_is (n := 16384 * k) (by rw [n_val, hn]) (by omega)) fun i hi => spec_bind (add_is (n := k + 1) (by rw [hn]; rfl) (by omega))
      fun j hj => spec_bind (mul_is (n := 16384 * (k + 1)) (by rw [n_val, hj]) (by omega)) fun i' hi' => ?_
    have len : l.val.length = 16384 * D.L.cts := hp.ints.1
    refine spec_bind (At.part l (by omega) (by rw [len, hi']; exact Nat.mul_le_mul_left _ kl)) fun s hs => spec_bind own_bits fun b hb => ?_
    have small : size (ph k) ≤ 2 ^ 52 := by simpa [nth] using hp.small k kl
    refine spec_bind (evals_of (e := 14) (n := 16384) (by decide) _ n_val b (by omega) s (x := co (ph k)) ⟨by omega, fun t ht => ?_⟩ (by decide)
      fun t _ => (abs_co_le small t).trans_lt (by norm_num)) fun phase hph => spec_bind (side_evals hc hct hk hn) ?_
    · have : 16384 * k.val + t < 16384 * D.L.cts := by have := Nat.mul_le_mul_left 16384 kl; omega
      rw [hs.2.1 t (by omega), hi, hp.ints.2 _ this, coefs, show 16384 / 1 = 16384 from rfl, (at_row ht).1, (at_row ht).2, one_mul]
      simp [nth]
    rintro ⟨u, v⟩ ⟨s1, s2, s3, s4⟩
    have side : SideIs D ph ⟨u, v, phase⟩ k := ⟨s1, s2, s3, s4, by rwa [hb] at hph, small⟩
    refine spec_bind (Pₘ := fun w => SidePart D ph { T with recent := rc, sides := w } held' (time + 1)) (ite_spec (fun z => ?_) fun z => ?_)
      fun w hw => tail (fun S => Totals.side_loop1 _ S ct L n a) w (fun S a1 a2 a3 a4 => add_lanes hct hL hk hn _ (fun _ _ => rfl) a1 a2 a3 a4) hw
    · have z : a.val = held.length := by rw [z, ← h1.2.1]; simp
      obtain ⟨rfl, -⟩ := p5.resolve_right (by omega)
      refine spec_mono (push_is _ _ (by have := h1.1.2.2.1; rw [h1.2.1]; omega)) fun w hw => ⟨p1, by simp [hw, h1.2.1], fun s hs k' hk' e => ?_⟩
      dsimp only
      rw [hw, bang_push, h1.2.1]
      split_ifs with c
      · rw [c, ← z, p2] at e; exact Fin.ext (Option.some.inj e) ▸ side
      · have : s < held.length := by simp at hs; omega
        exact h1.2.2 s this k' hk' (by rwa [List.getElem?_append_left this] at e)
    · have z : a.val ≠ held.length := fun e => z (UScalar.eq_of_val_eq (by rw [e, ← h1.2.1]; simp))
      obtain ⟨rfl, la⟩ := p5.resolve_left (by omega)
      refine spec_bind (At.vec_cell _ (h1.2.1 ▸ la)) fun ⟨_, back⟩ ⟨_, e⟩ => (spec_ok _).2 ⟨p1, by simp [e, h1.2.1], fun s hs k' hk' e' => ?_⟩
      dsimp only
      rw [e, set_get _ _ _ (h1.2.1 ▸ la)]
      split_ifs with c
      · rw [c, p2] at e'; exact Fin.ext (Option.some.inj e') ▸ side
      · exact h1.2.2 s (by simpa using hs) k' hk' (by rwa [List.getElem?_set_ne (Ne.symm c)] at e')
  · rw [if_neg q] at p5
    subst p5
    exact tail (fun S => Totals.side_loop2 _ S ct L n a) T.sides (fun S a1 a2 a3 a4 => add_lanes hct hL hk hn _ (fun _ _ => rfl) a1 a2 a3 a4)
      ⟨p1, h1.2⟩
end Refine.MoulinUnaided.Engine.Op
