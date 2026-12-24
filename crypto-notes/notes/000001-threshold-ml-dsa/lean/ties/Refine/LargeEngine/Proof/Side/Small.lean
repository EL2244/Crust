import Refine.LargeEngine.Proof.Side.Lists
import Refine.LargeEngine.Proof.OnRings
import Refine.LargeEngine.Proof.Rows.Functional
import Refine.LargeEngine.Proof.Layout
import Refine.SeedEngine.Proof.Hash
/-! # Small calls of side.rs -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K

omit K in
theorem applied_power (h : ρ ≠ .Huge) (τ : Ten ρ) {c : ℕ} (hc : c < coords ρ) : applied ρ τ (coord ρ (zed ρ ^ c)) = τ c := by
  rw [applied_congr h τ (g := fun d => if d = c then 1 else 0) fun d _ => by rw [coord_power hc]; split <;> simp, applied_eq]
  simp [hc]
theorem w64 : Fact Words64 := ⟨K.words64⟩
theorem minus_spec (a b : L) (x y : Chk ρ) (ha : I.one a x) (hb : I.one b y) : check.ring.minus C a b ⦃ r => I.one r (x - y) ⦄ :=
  (onRings_holds C ρ I).1 a b x y ha hb
theorem split_spec (a : L) (x : Chk ρ) (ha : I.one a x) : check.ring.split C a ⦃ r => Holds ρ r (splitOf ρ x) ⦄ :=
  ((onRings_holds C ρ I).2.1 a x ha).1
theorem vanishes_spec (a : L) (x : Chk ρ) (ha : I.one a x) : check.ring.vanishes C a ⦃ r => (r = true ↔ Vanishes ρ x) ⦄ :=
  ((onRings_holds C ρ I).2.1 a x ha).2
theorem embed_spec (a : T) (p : Element) (f : Ten ρ) (v : ℕ → ℤ) (ha : I.ten a f) (hp : AreValues ρ p v) :
    check.ring.embed C a p ⦃ r => I.one r (applied ρ f v) ⦄ := ((onRings_holds C ρ I).2.2.1 a f ha).1 p v hp
theorem scale_spec (a : T) (p : Element) (f : Ten ρ) (y : Pt ρ) (ha : I.ten a f) (hp : IsElem ρ p y) :
    check.ring.scale C a p ⦃ r => I.ten r (scaled ρ f y) ⦄ := ((onRings_holds C ρ I).2.2.1 a f ha).2.1 p y hp
theorem join_spec (z a : T) (m : R) (f : Ten ρ) (hz : I.ten z (rootOf ρ ^ ·)) (ha : I.ten a f) (hm : I.room m) :
    check.ring.join C z a m ⦃ r m' => I.one r (joinOf ρ f) ∧ I.room m' ⦄ := ((onRings_holds C ρ I).2.2.1 z _ hz).2.2 a f m ha hm
theorem denominators_spec (n : Usize) (h : n.val ≤ 15) : check.ring.denominators C n ⦃ d => d.val.length = n.val ∧
    ∀ a x, I.one a x → check.ring.basis C d.deref a ⦃ r => Are I.one r.val n.val ((basisAt ρ n.val x).getD · 0) ⦄ ⦄ :=
  spec_mono ((onRings_holds C ρ I).2.2.2 n h) fun _ p => ⟨p.1, fun a x ha => spec_mono (p.2 a x ha) fun _ q => by
    simpa [basisAt] using Are.of_forall q 0⟩

/-- The plan is finished, and all points stand. -/
structure Scene (P : Plan) (d : Slice base.Data) (pts : List Vector) (me test : ℕ) (ρ : Ring) : Prop where
  formed : Formed P
  data : AreData d.val pts
  stands : Stands P pts
  rank : me < P.terms.n.val
  rows : test ∈ withRows P
  ring : (testAt P test).ring = ρ

omit K in
theorem wipe_from_spec {X : Type} (z : zeroize.Zeroize X) (h : ∀ a, ∃ b, z.zeroize a = .ok b) (l : Slice X) (a : Usize) :
    check.side.wipe_from z l a ⦃ r => r.val.length = l.val.length ∧ r.val.take a.val = l.val.take a.val ⦄ := by
  unfold check.side.wipe_from check.side.wipe_from_loop
  refine span_loop stepsSize _ (fun _ (s : Slice X) => s.val.length = l.val.length ∧ s.val.take a.val = l.val.take a.val) _ _ _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' s ha hi nx ⟨h1, h2⟩
    simp only [check.side.wipe_from_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have A : Are (fun _ (_ : Unit) => True) s.val l.val.length fun _ => () := ⟨h1, fun _ _ => trivial⟩
    refine spec_bind (A.lend (by simpa using hi)) fun ⟨y, back⟩ ⟨_, hb⟩ => spec_bind (wiped h y) fun y' _ => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩)
    · rw [hb, List.length_set, h1]
    · rw [hb, List.take_set_of_le ha, h2]
  · rintro it it' s nx h
    simp only [check.side.wipe_from_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem coins_spec (s : String) (h : Label s) (g : Array U8 64#usize) :
    check.side.coins C (Rust.toStr s) g ⦃ r => From r (coinsOf ρ s (bytes g.val)) ⦄ := by
  unfold check.side.coins
  rw [K.ring]
  simp only [bind_tc_ok, lift]
  refine spec_mono (SeedEngine.Proof.oracle_spec s _ h) fun r p => ?_
  refine (congrArg (Refine.Mldsa.Gives r · 0) (congrArg (oracle s) ?_)).mp p
  cases ρ <;> simp [joined, parts, numberOf, read_discriminant, base.Ring.read_discriminant, bytes, le, Array.make] <;>
    (apply Fin.ext; rcases System.Platform.numBits_eq with e | e <;> simp [byte, IScalar.hcast_val_eq, IScalar.val, e] <;> rw [e] <;> rfl)
/-- A row of powers: the element a stands for y while the loop goes on, and its double for z y. -/
theorem double_step (a : Element) (y : Pt ρ) {k n : ℕ} (hn : ρ = .Q → n ≤ 1) (g : ∀ c ∈ a.val, Good ρ c) (h : k < n → IsElem ρ a y) :
    points.double C.baseHeldInst.BaseInst a ⦃ r => (∀ c ∈ r.val, Good ρ c) ∧ (k + 1 < n → IsElem ρ r (zed ρ * y)) ⦄ :=
  spec_mono (points.double_spec _ K.computes a g) fun _ p => ⟨p.1, fun lt => p.2 y (fun e => by have := hn e; omega) (h (by omega))⟩
theorem set_lanes_spec (a : T) (s : Slice L) (f : Ten ρ) {g : ℕ → Chk ρ} (ha : I.ten a f) (hs : Are I.one s.val (coords ρ) g) :
    check.side.set_lanes C a s ⦃ r => I.ten r g ⦄ := by
  unfold check.side.set_lanes check.side.set_lanes_loop
  have hl : (Slice.len s).val = coords ρ := by simpa using hs.1
  refine index_loop _ (fun k (u : T) => I.ten u fun d => if d < k then g d else f d) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · rintro i it it' u hi nx hu
    simp only [check.side.set_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at hi
    refine spec_bind (hs.index hi) fun y hy => spec_bind (K.set_lane _ _ _ _ _ hu hi hy) fun u' h => (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine K.ten_congr _ _ _ (fun c _ => ?_) h
    by_cases e : c = i.val
    · simp [e]
    · rw [Function.update_of_ne e]; by_cases c < i.val <;> simp [*] <;> omega
  · rintro it it' u nx hu
    simp only [check.side.set_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, K.ten_congr _ _ _ (fun c hc => if_pos (hl ▸ hc)) hu⟩
/-- The columns of a functional. -/
abbrev Columns (I : Sight ρ L T S G U R) (l : List T) (τ : Ten ρ) : Prop :=
  Are I.ten l (coords ρ) fun c d => applied ρ τ (coord ρ (zed ρ ^ (c + d)))
theorem columns_spec (a : T) (τ : Ten ρ) (h : I.ten a τ) : check.side.columns C a ⦃ r => Columns I r.val τ ⦄ := by
  have := w64 C
  have le := coords_le ρ
  have pos := coords_pos ρ
  unfold check.side.columns
  rw [K.ring]
  simp only [bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨i, hi⟩
  step with points.constant_spec 1#u64 1 (scalar_one ρ) as ⟨p, hp⟩
  refine spec_bind K.none fun t ht => spec_bind (Check.tens_spec C t w) fun out ho => ?_
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (Pₘ := fun (v : alloc.vec.Vec L) => Are I.one v.val (2 * coords ρ - 1) fun k => applied ρ τ (coord ρ (zed ρ ^ k))) ?_ fun on hon => ?_
  · unfold check.side.columns_loop0
    refine index_loop _ (fun k (u : alloc.vec.Vec L × Element) => Are I.one u.1.val k (fun k => applied ρ τ (coord ρ (zed ρ ^ k))) ∧
      (∀ c ∈ u.2.val, Good ρ c) ∧ (k < i2.val → IsElem ρ u.2 (zed ρ ^ k))) _ _ _ _ (by simp) ⟨Are.nil, row_good hp, fun _ => by simpa using hp⟩ ?_ ?_
    · rintro k it it' ⟨v, q⟩ hk nx ⟨h1, h2, h3⟩
      simp only [check.side.columns_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (embed_spec C _ _ _ _ h (values_of_elem K.computes (h3 hk))) fun y hy => spec_bind (h1.push hy (by omega)) fun v' hv =>
        spec_bind (double_step C q _ (fun e => by subst e; rw [coords_Q] at hw; omega) h2 h3) fun q' hq =>
        (spec_ok _).2 ⟨_, rfl, hv, hq.1, fun lt => pow_succ' (zed ρ) _ ▸ hq.2 lt⟩
    · rintro it it' ⟨v, q⟩ nx ⟨h1, -⟩
      simp only [check.side.columns_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show i2.val = 2 * coords ρ - 1 by omega] at h1⟩
  · unfold check.side.columns_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec T) => Are I.ten v.val (coords ρ) fun c =>
      if c < k then fun d => applied ρ τ (coord ρ (zed ρ ^ (c + d))) else 0) _ _ _ _ (by simp) ?_ ?_ ?_
    · rw [ho, hw]; exact Are.replicate fun _ _ => by simpa using ht
    · rintro c it it' v hc nx hv
      simp only [check.side.columns_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (hv.lend_at (by omega)) fun ⟨u, back⟩ ⟨hu, hb⟩ => ?_
      step as ⟨j, hj⟩
      have := hon.1
      step as ⟨s, hs, _⟩
      have A := hon.slice (a := c.val) (b := j.val) (by omega) (by omega)
      rw [← hs, show j.val - c.val = coords ρ by omega] at A
      refine spec_bind (set_lanes_spec C _ _ _ hu A) fun u' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hb]
      exact hv.set _ (by simpa using h') fun j _ ne => by by_cases j < c.val <;> simp [*] <;> omega
    · rintro it it' v nx hv
      simp only [check.side.columns_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv.congr fun c hc => if_pos (hw ▸ hc)⟩
theorem add_dual_spec (s : S) (cols : Slice T) (a : T) (m : R) (e τ x : Ten ρ) (hs : I.sum s e) (hc : Columns I cols.val τ) (ha : I.ten a x)
    (hm : I.room m) : check.side.add_dual C s cols a m ⦃ r m' => I.sum r (e + dual τ x) ∧ I.room m' ⦄ := by
  unfold check.side.add_dual check.side.add_dual_loop
  have hl : (Slice.len cols).val = coords ρ := by simpa using hc.1
  refine index_loop _ (fun k (u : S × R) => I.sum u.1 (e + fun d => ∑ c ∈ range k, x c * applied ρ τ (coord ρ (zed ρ ^ (c + d)))) ∧ I.room u.2)
    _ _ _ _ (by simp) ⟨K.sum_congr _ _ _ (fun c _ => by simp) hs, hm⟩ ?_ ?_
  · rintro i it it' ⟨u, m⟩ hi nx ⟨hu, hm⟩
    simp only [check.side.add_dual_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at hi
    refine spec_bind (K.lane _ _ _ ha hi) fun y hy => spec_bind (hc.index hi) fun z hz =>
      spec_bind (K.add_scaled_by _ _ _ _ _ _ _ hu hy hz hm) fun ⟨u', m'⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, h2⟩
    exact K.sum_congr _ _ _ (fun c _ => by simp [sum_range_succ, add_assoc]) h1
  · rintro it it' ⟨u, m⟩ nx h
    simp only [check.side.add_dual_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem whole_spec (x : Planes Self (UScalar ty)) (g : Grid) (a count : Usize) (hx : Holds ρ x g) (hp : g.planes = coords ρ)
    (ha : a.val + count.val ≤ g.count) (hc : count.val ≤ degreeOf ρ) :
    check.side.whole C x a count ⦃ r => I.ten r (tensor ρ (g.part a.val count.val)) ⦄ := by
  unfold check.side.whole
  refine spec_bind (K.group x g a count 0#usize 1#usize count hx hp ha (by simp) hc (by simp)) fun y hy =>
    spec_bind (K.whole _ _ hy) fun r hr => spec_bind (wiped K.wipes.2.2.2.1 y) fun _ _ => (spec_ok _).2 ?_
  refine K.ten_congr _ _ _ (fun c _ => ofCoefs_same fun t _ => ?_) hr
  by_cases h : t < count.val <;> simp [spaced, Grid.part, h]
theorem point_spec (x : Planes Self (UScalar ty)) (g : Grid) (t : Usize) (hx : Holds ρ x g) (hp : g.planes = coords ρ) (ht : t.val < g.count) :
    check.side.point C.baseHeldInst.BaseInst x t ⦃ r => AreValues ρ r (g.val · t.val) ⦄ := by
  unfold check.side.point check.side.point_loop
  have le := coords_le ρ
  have e := hx.planes
  refine spec_mono (fill_loop _ (fun c (a : U64) => IsValue ρ a (g.val c t.val)) _ _ _ (by simp) (by simp; omega) ?_ ?_) fun r h c hc =>
    h.1 c (by simp) (by omega)
  · rintro c it it' a - hi nx - -
    simp only [check.side.point_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Calls.Planes.plane_spec _ x g hx c (by omega)) fun s hs => ?_
    have hw : t.val < per ρ * s.val.length := by
      rw [hs.length, wordsFor]; cases ρ <;> simp only [per] <;> omega
    refine spec_bind (K.get s t hw) fun v hv => spec_bind (Array.update_spec a c v (by simp; omega)) fun a' ha => (spec_ok _).2 ⟨v, ?_, by rw [ha]⟩
    exact value_of_lane K.computes hs.reduced hv (hs.inside _ ht)
  · rintro it it' a nx
    simp only [check.side.point_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
theorem weights_spec (P : Plan) (me : Usize) (h : Valid P.terms) (hm : me.val < P.terms.n.val) :
    check.side.weights C.baseHeldInst.BaseInst P.terms me ⦃ r => Are (IsElem ρ) r.val P.terms.slots.val (ownWeight P me.val ρ) ⦄ := by
  have := w64 C
  have ⟨a1, a2⟩ := h.apart
  have ⟨s1, s2, s3⟩ := h.slots
  have mono : ∀ k j, j + k < P.terms.n.val → numberAt P.terms j ≤ numberAt P.terms (j + k) := fun k => by
    induction k with
    | zero => exact fun _ _ => le_rfl
    | succ k ih => exact fun j hj => (ih j (by omega)).trans (h.rising _ hj).le
  unfold check.side.weights
  refine spec_bind (Pₘ := fun (v : alloc.vec.Vec Element) => Are (IsElem ρ) v.val P.terms.n.val (pointAt P.terms ρ)) ?_ fun nodes hn =>
    spec_bind (Pₘ := fun (v : alloc.vec.Vec Element) => Are (IsElem ρ) v.val P.terms.slots.val (slotAt ρ)) ?_ fun slots hs => ?_
  · unfold check.side.weights_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec Element) => Are (IsElem ρ) v.val k (pointAt P.terms ρ)) _ _ _ _ (by simp) Are.nil ?_ ?_
    · rintro i it it' v hi nx hv
      simp only [check.side.weights_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      have := mono (P.terms.n.val - 1 - i.val) i.val (by omega)
      rw [show i.val + (P.terms.n.val - 1 - i.val) = P.terms.n.val - 1 by omega] at this
      exact spec_bind (Terms.point_spec _ P.terms i (by omega)) fun t ht => spec_bind (hv.push ht (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    · rintro it it' v nx hv
      simp only [check.side.weights_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  · unfold check.side.weights_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec Element) => Are (IsElem ρ) v.val k (slotAt ρ)) _ _ _ _ (by simp) Are.nil ?_ ?_
    · rintro i it it' v hi nx hv
      simp only [check.side.weights_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (Terms.slot_spec _ P.terms i (by omega)) fun t ht => spec_bind (hv.push ht (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    · rintro it it' v nx hv
      simp only [check.side.weights_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  · refine spec_bind (points.lagrange_spec _ K.computes nodes.deref slots.deref _ _ (deref_val nodes ▸ hn.forall) (deref_val slots ▸ hs.forall)
      (by simp; omega) (by simp; omega)) fun all ha => ?_
    have A := Are.of_forall ha 0
    rw [weightTable_length] at A
    simp only [List.length_map, List.length_range] at A
    unfold check.side.weights_loop2
    refine index_loop _ (fun k (v : alloc.vec.Vec Element) => Are (IsElem ρ) v.val k (ownWeight P me.val ρ)) _ _ _ _ (by simp) Are.nil ?_ ?_
    · rintro i it it' v hi nx hv
      simp only [check.side.weights_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      have b : i.val * P.terms.n.val + P.terms.n.val ≤ P.terms.slots.val * P.terms.n.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      have b' : P.terms.slots.val * P.terms.n.val ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
      have := Calls.wide
      step as ⟨j, hj⟩
      step as ⟨k, hk⟩
      refine spec_bind (A.at (by omega)) fun t ht => spec_bind (hv.push ?_ (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
      have e := weightTable_at ((List.range P.terms.n.val).map (pointAt P.terms ρ)) ((List.range P.terms.slots.val).map (slotAt ρ))
        (r := i.val) (k := me.val) (by simpa) (by simpa)
      simp only [List.length_map, List.length_range] at e
      rw [hk, hj, e] at ht
      simpa [ownWeight, hi] using ht
    · rintro it it' v nx hv
      simp only [check.side.weights_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
omit K in
theorem shift_one [Fact Words64] (k : Usize) (h : k.val < 8) : (1#usize <<< k : Result Usize) ⦃ r => r.val = 2 ^ k.val ⦄ := by
  have W : System.Platform.numBits = 64 := Fact.out (p := Words64)
  step as ⟨r, hr⟩
  have : 2 ^ k.val < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) h
  rw [hr, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.numBits, W]; omega)]
omit K in
theorem unit_row [Fact Words64] (i : Usize) (k : ℕ) (hi : i.val = 2 ^ k) (h : k < 8) :
    points.digits i ⦃ r => AreValues ρ r fun c => if c = k then 1 else 0 ⦄ := by
  have : 2 ^ k < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) h
  refine spec_mono (points.digits_spec i (by omega)) fun r p c hc => ?_
  have q := elem_at (p .Bit (by simp)) (hc.trans_le (coords_le ρ))
  have e : digits (zed .Bit) i.val = zed .Bit ^ k := by
    rw [← elem_digits (by simp) (by omega), ← one_mul (_ ^ k), ← Int.cast_one (R := Pt .Bit), ← elem_single (ρ := .Bit) 1 (k := k) h]
    exact congrArg _ (funext fun c => by rw [hi, Nat.testBit_two_pow]; by_cases e : k = c <;> simp [e, eq_comm])
  have b : r.val[c]!.val ≤ 1 := q.1
  have v := q.2
  rw [e, coord_power (ρ := .Bit) (N := pub .Bit) h, show scalar .Bit r.val[c]! = r.val[c]!.val from rfl] at v
  have : r.val[c]!.val = if c = k then 1 else 0 := by
    generalize r.val[c]!.val = a at b v
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · split at v
      · exact absurd v (by decide)
      · simp [*]
    · split at v
      · simp [*]
      · exact absurd v (by decide)
  exact ⟨fun _ => by rw [this]; split <;> norm_num, by rw [this]; by_cases e : c = k <;> simp [e]⟩
theorem add_weighed_spec (a b : T) (p : Element) (f τ : Ten ρ) (y : Pt ρ) (ha : I.ten a f) (hb : I.ten b τ) (hp : IsElem ρ p y) :
    check.side.add_weighed C a b p ⦃ r => I.ten r fun c => f c + applied ρ τ (coord ρ (y * zed ρ ^ c)) ⦄ := by
  have := w64 C
  have le := coords_le ρ
  unfold check.side.add_weighed
  rw [K.ring]
  simp only [bind_tc_ok]
  step as ⟨w, hw⟩
  unfold check.side.add_weighed_loop
  refine index_loop _ (fun k (u : T × Element) => I.ten u.1 (fun c => f c + if c < k then applied ρ τ (coord ρ (y * zed ρ ^ c)) else 0) ∧
    (∀ c ∈ u.2.val, Good ρ c) ∧ (k < w.val → IsElem ρ u.2 (y * zed ρ ^ k))) _ _ _ _ (by simp)
    ⟨by simpa using ha, row_good hp, fun _ => by simpa using hp⟩ ?_ ?_
  · rintro k it it' ⟨v, q⟩ hk nx ⟨h1, h2, h3⟩
    simp only [check.side.add_weighed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (embed_spec C _ _ _ _ hb (values_of_elem K.computes (h3 hk))) fun z hz => spec_bind (shift_one k (by omega)) fun i hi =>
      spec_bind (unit_row i k.val hi (by omega)) fun r hr => spec_bind (K.add_outer _ _ _ _ _ _ h1 hz hr) fun v' hv =>
      spec_bind (double_step C q _ (fun e => by subst e; rw [coords_Q] at hw; omega) h2 h3) fun q' hq => (spec_ok _).2 ⟨_, rfl, ?_, hq.1, fun lt => ?_⟩
    · refine K.ten_congr _ _ _ (fun c _ => ?_) hv
      rcases Nat.lt_trichotomy c k.val with e | e | e
      · simp [e, e.ne, Nat.lt_succ_of_lt e]
      · simp [e]
      · simp [e.ne', Nat.lt_asymm e, Nat.not_lt.2 (Nat.succ_le_of_lt e)]
    · rw [pow_succ', mul_left_comm]; exact hq.2 lt
  · rintro it it' ⟨v, q⟩ nx ⟨h1, -⟩
    simp only [check.side.add_weighed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, K.ten_congr _ _ _ (fun c hc => by rw [if_pos (hw ▸ hc)]) h1⟩
theorem zeros_spec (n : Usize) (h : n.val < 2 ^ 32) : check.side.zeros C n ⦃ r => Are I.sum r.val n.val fun _ => 0 ⦄ := by
  have := w64 C
  unfold check.side.zeros check.side.zeros_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec S) => Are I.sum v.val k fun _ => 0) _ _ _ _ (by simp) Are.nil ?_ ?_
  · rintro i it it' v hi nx hv
    simp only [check.side.zeros_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind K.sum fun t ht => spec_bind (hv.push ht (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
  · rintro it it' v nx hv
    simp only [check.side.zeros_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem seen_spec (a : base.Data) (g : Grid) (h : IsData a (some (ρ, g))) : base.seen C.baseHeldInst a ⦃ r => Holds ρ r g ⦄ := by
  unfold base.seen
  refine spec_bind (K.view a) fun o ho => ?_
  cases o with
  | none => exact absurd h (ho g)
  | some y =>
    obtain ⟨g', e, p⟩ := (ho.2 _).1 h
    obtain rfl : g = g' := by simpa using e
    exact (spec_ok _).2 p
/-- The points of a wire of the ring. -/
theorem held_spec {P : Plan} {d : Slice base.Data} {pts : List Vector} (hd : AreData d.val pts) (hs : Stands P pts) (w : Usize)
    (hw : w.val < P.nodes.val.length) (hr : (nodeAt P w.val).ring = ρ) : check.rows.held C.baseHeldInst d w ⦃ r =>
      Holds ρ r (gridAt pts w.val) ∧ (gridAt pts w.val).planes = coords ρ ∧ (gridAt pts w.val).count = countAt P w ⦄ := by
  unfold check.rows.held
  obtain ⟨g, e, h1, h2⟩ := hs.2 w.val (hs.1 ▸ hw)
  have gg : gridAt pts w.val = g := by rw [gridAt, e]; rfl
  rw [hr] at e h1
  refine spec_bind ((Are.of_forall hd none).index (hs.1 ▸ hw)) fun a ha => spec_mono (Sides.seen_spec C a g (e ▸ ha)) fun r p => ?_
  exact gg ▸ ⟨p, h1, h2⟩
omit K in
theorem wires_spec {P : Plan} (x : check.side.Side Self L T S G U R (UScalar ty)) (h : x.test.val ∈ withRows P) :
    check.side.Side.wires C x P ⦃ r => r = wiresAt P x.test.val ∧ (testAt P x.test.val).rows = some r ∧ testAt P x.test.val ∈ P.tests.val ⦄ := by
  unfold check.side.Side.wires
  obtain ⟨h1, h2⟩ : x.test.val < P.tests.val.length ∧ (testAt P x.test.val).rows.isSome := by simpa [withRows] using h
  have e : testAt P x.test.val = P.tests.val[x.test.val] := List.getD_eq_getElem _ _ h1
  have A : Are (· = ·) P.tests.val P.tests.val.length (testAt P) := ⟨rfl, fun i hi => (List.getD_eq_getElem _ _ hi).symm⟩
  refine spec_bind (A.at h1) fun t ht => ?_
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h2
  subst ht
  simp only [core.option.Option.as_ref, bind_tc_ok, hr]
  exact (spec_ok _).2 ⟨by rw [wiresAt, hr]; rfl, rfl, e ▸ List.getElem_mem _⟩
theorem at_me_spec {P : Plan} {me : ℕ} (x : check.side.Side Self L T S G U R (UScalar ty)) (val : List (Chk ρ)) (r : Read)
    (h : Valid P.terms) (hv : List.Forall₂ I.one x.rows.values.val val) (hl : val.length = P.terms.slots.val * coords ρ)
    (hw : Are (IsElem ρ) x.weights.val P.terms.slots.val (ownWeight P me ρ)) (hr : ReadOk ρ r) :
    check.side.Side.at_me C x r ⦃ t => I.ten t (atMe P me val r) ⦄ := by
  unfold check.side.Side.at_me check.side.Side.at_me_loop
  have hl' : (alloc.vec.Vec.len x.weights).val = P.terms.slots.val := by simpa using hw.1
  have := h.slots
  have := h.apart
  refine spec_bind K.none fun o ho => index_loop _ (fun n (t : T) => I.ten t fun c =>
    ∑ s ∈ range n, applied ρ (readAt P val r s) (coord ρ (ownWeight P me ρ s * zed ρ ^ c))) _ _ _ _ (by simp)
    (K.ten_congr _ _ _ (fun _ _ => by simp) ho) ?_ ?_
  · rintro s it it' t hs nx ht
    simp only [check.side.Side.at_me_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (functional_spec C r _ val _ s hr (deref_val x.rows.values ▸ hv) (hl' ▸ hl) hs (by omega)) fun τ hτ =>
      spec_bind (hw.at (hl' ▸ hs)) fun a ha => spec_bind (add_weighed_spec C _ _ _ _ _ _ ht hτ ha) fun t' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hl'] at h'
    simpa only [sum_range_succ, readAt] using h'
  · rintro it it' t nx ht
    simp only [check.side.Side.at_me_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hl'] at ht⟩

variable {P : Plan} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}
omit K in
theorem with_room (h : IsSide I P me test x Z) {m : R} (hm : I.room m) : IsSide I P me test { x with room := m } Z := { h with room := hm }
theorem close_spec (h : IsSide I P me test x Z) (s : S) (a : L) (e : Ten ρ) (y : Chk ρ) (hs : I.sum s e) (ha : I.one a y) :
    check.side.Side.close C x s a ⦃ x' s' r => IsSide I P me test x' Z ∧ I.sum s' 0 ∧ I.one r (y + pairing ρ (atMe P me Z.values .Out) e) ⦄ := by
  unfold check.side.Side.close
  have p := coords_pos ρ
  refine spec_bind (K.take _ _ hs) fun ⟨u, s'⟩ ⟨h1, h2⟩ => spec_bind K.sum fun z hz =>
    spec_bind ((Are.of_map h.theta).at (i := 0#usize) (by simpa)) fun t ht =>
    spec_bind (K.add_lanewise _ _ _ _ _ _ _ hz ht h1 h.room) fun ⟨z', m⟩ ⟨h3, h4⟩ => spec_bind (K.total _ _ h3) fun ⟨v, _⟩ ⟨h5, _⟩ =>
    spec_bind (K.plus _ _ _ _ ha h5) fun r hr => spec_bind (wiped K.wipes.2.1 u) fun _ _ => (spec_ok _).2 ⟨with_room h h4, h2, ?_⟩
  refine (congrArg (fun w => I.one r (y + w)) (sum_congr rfl fun c hc => ?_)).mp hr
  simp only [Pi.add_apply, Pi.zero_apply, Pi.mul_apply, zero_add, show (0#usize : Usize).val = 0 from rfl]
  rw [applied_power K.computes _ (mem_range.1 hc)]
/-- Sum m goes into term a + step m. -/
theorem close_all_spec (h : IsSide I P me test x Z) (sums : Slice S) (cross : Slice L) (a step : Usize) {b n : ℕ} {e : ℕ → Ten ρ}
    {f : ℕ → Chk ρ} (hs : Are I.sum sums.val b e) (hc : Are I.one cross.val n f) (hb : ∀ m < b, a.val + step.val * m < n)
    (hn : n < 2 ^ 32) : check.side.Side.close_all C x sums cross a step ⦃ x' s' r => IsSide I P me test x' Z ∧ Are I.sum s'.val b (fun _ => 0) ∧
      Are I.one r.val n fun k => f k + ∑ m ∈ range b, if k = a.val + step.val * m then pairing ρ (atMe P me Z.values .Out) (e m) else 0 ⦄ := by
  have := w64 C
  unfold check.side.Side.close_all check.side.Side.close_all_loop
  have hl : (Slice.len sums).val = b := by simpa using hs.1
  refine index_loop _ (fun j (u : check.side.Side Self L T S G U R (UScalar ty) × Slice S × Slice L) => IsSide I P me test u.1 Z ∧
    Are I.sum u.2.1.val b (fun m => if m < j then 0 else e m) ∧ Are I.one u.2.2.val n fun k =>
      f k + ∑ m ∈ range j, if k = a.val + step.val * m then pairing ρ (atMe P me Z.values .Out) (e m) else 0)
    _ _ _ _ (by simp) ⟨h, hs.congr fun _ _ => by simp, hc.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, s, c⟩ hi nx ⟨h1, h2, h3⟩
    simp only [check.side.Side.close_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at hi
    have := hb _ hi
    refine spec_bind (h2.lend hi) fun ⟨t, back⟩ ⟨ht, hb1⟩ => ?_
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    refine spec_bind (h3.lend (by omega)) fun ⟨t1, back1⟩ ⟨ht1, hb2⟩ => spec_bind (close_spec C h1 _ _ _ _ ht ht1) fun ⟨y', s', r⟩ ⟨p1, p2, p3⟩ =>
      (spec_ok _).2 ⟨_, rfl, p1, ?_, ?_⟩
    · dsimp only
      rw [hb1]
      exact h2.set _ (by simpa using p2) fun j _ ne => by by_cases j < i.val <;> simp [*] <;> omega
    · dsimp only
      rw [hb2]
      refine h3.set _ ?_ fun j _ ne => by rw [sum_range_succ, if_neg (by omega), add_zero]
      rw [sum_range_succ, if_pos (by omega), ← add_assoc]
      simpa using p3
  · rintro it it' ⟨y, s, c⟩ nx ⟨h1, h2, h3⟩
    simp only [check.side.Side.close_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.congr fun m hm => if_pos hm, h3⟩

end Refine.LargeEngine.Sides
