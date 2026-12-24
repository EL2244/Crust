import Refine.OutsideTables.Proof.Draw.Locks
/-! # One set, for an attempt and for a kit -/
noncomputable section
namespace Refine.OutsideTables.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P Fp room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Roots (sget vget vmut vget' vmut' rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open Refine.Frazil (Source Seeded Serves IsModulus WeighsG residues planes inSlot deg ringBits)
open Refine.Frazil.Draw (nth Near WordsAt Ahead inP wadd64 wmul64 wadd128 wmul128 nats_ext map_at sset)
open Refine.Frazil.Draw.Add (nth_eq nth_get nth_lt nth_set nth_take nth_drop from_mut slice_to)
open Refine.Frazil.Sources (D whole)
open Refine.Frazil.Draw (along_add)

structure Good (σ : Source) (p : Profile) : Prop where
  words : Words64
  fit : Seeded σ.keys
  row : Row p
  serves : Serves σ.keys.terms p.inner
/-- The words of a kit. -/
def each (p : Profile) : ℕ := 10 + 16 * keepers p
section
variable (σ : Source) (p : Profile)
structure Ready (t : draw.Task) : Prop where
  pieces : Opens t.pieces σ.keys σ.title
  weights : t.«over».val.length = slots p ∧ ∀ s, ∀ x ∈ t.«over».val[s]?, Weighs σ.keys s x
  big : IsModulus t.big P
  small : IsSmall t.e σ.deg
  fixed : t.n.val = 17 ∧ t.strings.val = (wireLens p).1 ∧ t.each.val = each p
/-- The weights of set number a for the 256 coefficients, and in the ring. -/
def Weighed (a : ℕ) (w : Array U64 256#usize) : Prop := ∀ i < 256, IsP w.val[i]! (phi pointP (-((i % slots p : ℕ) : Fp)) (σ.set a) σ.me)
def InRing (s a : ℕ) (w : Array U32 8#usize) : Prop :=
  along (genG σ.deg 32) σ.deg (nth w.val) = phi (pointG σ.deg 32) (slotG σ.keys.terms 32 s) (σ.set a) σ.me
def ringTo (s : ℕ) (x : ℕ → ℕ) (a : ℕ) : GR σ.deg 32 := sumTo σ (pointG σ.deg 32) (slotG σ.keys.terms 32 s) (fun b => x b) a
def secondTo (y k a : ℕ) : Fp := sumTo σ pointP (-((k % slots p : ℕ) : Fp)) (fun b => (near P (rAt σ y k b : ZMod (2 ^ 17)) : ℕ)) a
/-- The h attempts of slot s hold the sets under reach i at attempt i. -/
structure Tried (s h : ℕ) (reach : ℕ → ℕ) (planes : List U32) (long : List U128) : Prop where
  planes : planes.length = h * σ.deg * 256 ∧ ∀ i < h, ∀ k < 256,
    along (genG σ.deg 32) σ.deg (fun c => nth planes (256 * (h * c + i) + k)) = ringTo σ s (rAt σ (slots p * i + s) k) (reach i)
  long : long.length = h * 256 ∧ ∀ i < h, ∀ k < 256, Near (nth long (256 * i + k)) (secondTo σ p (slots p * i + s) k (reach i)) (reach i * 2 ^ 98)
/-- The same for the n kits. -/
structure Kitted (s n : ℕ) (reach : ℕ → ℕ) (sums : List draw.Sums) (scaled : List U32) : Prop where
  sums : sums.length = n ∧ ∀ i, ∀ x ∈ sums[i]?, Summing σ.deg (wireLens p) x
    (pointsTo σ s (4 * kitAt (slots p * i + s) + 2) (kitAt (slots p * i + s) + 3 + 4 * keepers p) (reach i)) (reach i % 2 ^ 14)
  scaled : scaled.length = σ.deg * n ∧ ∀ i < n, along (genG σ.deg 32) σ.deg (fun c => nth scaled (c * n + i)) =
    ringTo σ s (σ.piece P (2 ^ 22) (4 * kitAt (slots p * i + s) + 2) (4 * kitAt (slots p * i + s))) (reach i)
end
variable {σ : Source} {p : Profile}
deriving instance Inhabited for draw.Sums
theorem Tried.congr {s h r r' a b} (t : Tried σ p s h r a b) (e : ∀ i < h, r' i = r i) : Tried σ p s h r' a b :=
  ⟨⟨t.planes.1, fun i hi => e i hi ▸ t.planes.2 i hi⟩, t.long.1, fun i hi => e i hi ▸ t.long.2 i hi⟩
theorem Kitted.congr {s n r r' a b} (t : Kitted σ p s n r a b) (e : ∀ i < n, r' i = r i) : Kitted σ p s n r' a b :=
  ⟨⟨t.sums.1, fun i x hx => e i (t.sums.1 ▸ (List.getElem?_eq_some_iff.1 hx).1) ▸ t.sums.2 i x hx⟩, t.scaled.1, fun i hi => e i hi ▸ t.scaled.2 i hi⟩
theorem ringTo_succ (s : ℕ) (x : ℕ → ℕ) (a : ℕ) : ringTo σ s x (a + 1) =
    ringTo σ s x a + x a * phi (pointG σ.deg 32) (slotG σ.keys.terms 32 s) (σ.set a) σ.me := Finset.sum_range_succ ..
theorem along_congr {R : Type} [CommRing R] (z : R) (m : ℕ) {f g : ℕ → ℕ} (h : ∀ c < m, f c = g c) : along z m f = along z m g :=
  Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.1 hc)]
theorem grid_iff {h i i' c c' : ℕ} (hi : i < h) (hi' : i' < h) : h * c' + i' = h * c + i ↔ c' = c ∧ i' = i := by
  refine ⟨fun e => ?_, fun ⟨a, b⟩ => by rw [a, b]⟩
  have a := congrArg (· / h) e
  have b := congrArg (· % h) e
  simp only [Nat.mul_add_div (show 0 < h by omega), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi', Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hi'] at a b
  omega
theorem grid_lt {h i c m : ℕ} (hi : i < h) (hc : c < m) : h * c + i + 1 ≤ h * m := by nlinarith

theorem weigh_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {a : ℕ} (ha : a < σ.keys.sets.val.length) (U : U32) (eU : U.val = σ.set a) :
    draw.Task.weigh t U ⦃ r => Ready σ p r ∧ Weighed σ p a r.weights ⦄ := by
  have := sizes G.row
  unfold draw.Task.weigh draw.Task.weigh_loop
  refine spec_bind (fill_loop _ (fun i v => IsP v (phi pointP (-((i % slots p : ℕ) : Fp)) (σ.set a) σ.me)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => (spec_ok _).2 ⟨⟨ht.pieces, ht.weights, ht.big, ht.small, ht.fixed⟩, fun i hi => hr.1 i (by simp) hi⟩
  · intro i it it' x _ hi e q _
    have hi : i.val < 256 := hi
    have l := ht.weights.1
    simp only [draw.Task.weigh_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun v => IsP v (phi pointP (-((i.val % slots p : ℕ) : Fp)) (σ.set a) σ.me)) ?_ fun v hv => ?_
    · split
      · have lt : i.val < slots p := by scalar_tac
        step as ⟨o, ho⟩
        rw [Nat.mod_eq_of_lt lt, ← eU]
        exact (ht.weights.2 i.val o (by rw [ho]; exact List.getElem?_eq_getElem _) U (eU ▸ (set_at G.fit ha).2)).1
      · have le : slots p ≤ i.val := by scalar_tac
        step as ⟨j, hj⟩
        have hj : j.val = i.val - slots p := by scalar_tac
        rw [aget x j (by simp; omega), spec_ok, Nat.mod_eq_sub_mod le, ← hj]
        exact q j.val (by simp) (by omega)
    · step as ⟨y, hy⟩
      exact ⟨_, hv, by rw [hy]⟩
  · intro it it' x e
    simp only [draw.Task.weigh_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem planes_loop (x : Array U32 256#usize) (i h m : Usize) (w : Array U32 8#usize) (v : alloc.vec.Vec U32) (hi : i.val < h.val)
    (hm : m.val ≤ 8) (hv : v.val.length = h.val * m.val * 256) :
    draw.Task.add_attempt_loop ⟨0#usize, m⟩ x i w h v ⦃ r => r.val.length = v.val.length ∧ ∀ c < m.val, ∀ j < h.val, ∀ k < 256,
      nth r.val (256 * (h.val * c + j) + k) = if j = i.val then (nth v.val (256 * (h.val * c + j) + k) + nth x.val k * nth w.val c) % 2 ^ 32
        else nth v.val (256 * (h.val * c + j) + k) ⦄ := by
  have big := v.property
  unfold draw.Task.add_attempt_loop
  refine index_loop _ (fun g (r : alloc.vec.Vec U32) => r.val.length = v.val.length ∧ ∀ c, ∀ j < h.val, ∀ k < 256,
    nth r.val (256 * (h.val * c + j) + k) = if j = i.val ∧ c < g then (nth v.val (256 * (h.val * c + j) + k) + nth x.val k * nth w.val c) % 2 ^ 32
      else nth v.val (256 * (h.val * c + j) + k)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro g it it' y hg nx ⟨l, q⟩
    have lt := grid_lt hi hg
    simp only [draw.Task.add_attempt_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (from_mut y i4 (by omega)) fun ⟨s, back⟩ ⟨s1, s2⟩ => ?_
    refine spec_bind (slice_to_mut s 256#usize (by rw [s1]; simp; omega)) fun ⟨u, back'⟩ ⟨u1, u2⟩ => ?_
    have ul : u.val.length = 256 := by rw [u1, s1]; simp; omega
    simp only [lift, bind_tc_ok, Std.uncurry_apply_pair, aget w g (by simp; omega)]
    refine spec_bind (Frazil.Draw.add_plane_spec u x.to_slice _ (by simp [ul])) fun r ⟨lr, qr⟩ => (spec_ok _).2 ⟨_, rfl, by simp [s2, l], ?_⟩
    intro c j hj k hk
    rw [s2, u2, s1, nth_window (lr.trans ul) (by omega)]
    by_cases e : c = g.val ∧ j = i.val
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos (by omega), if_pos (by omega), show 256 * (h.val * g.val + i.val) + k - i4.val = k by omega, qr k (by omega), u1,
        nth_take _ (by simpa using hk), s1, nth_drop, e4, e3, e2, q _ _ hj k hk, if_neg (by omega), ← nth_eq, Array.val_to_slice]
    · have := (grid_iff (c := g.val) (c' := c) hi hj).not.2 e
      rw [if_neg (by omega), q c j hj k hk]
      exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨l, q⟩
    simp only [draw.Task.add_attempt_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun c hc j hj k hk => by rw [q c j hj k hk]; simp [hc]⟩

theorem add_attempt_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {s a : ℕ} {reach} (ha : a < σ.keys.sets.val.length)
    (tw : Weighed σ p a t.weights) (i : Usize) (w : Array U32 8#usize) (hw : InRing σ s a w) (x : draw.Slot) (hi : i.val < x.here.val)
    (small : x.here.val ≤ 128) (hx : Tried σ p s x.here.val reach x.planes.val x.long.val) (hr : reach i.val = a)
    (words : WordsAt (σ.tape a) x.words.val (128 * i.val) (64 * (slots p * i.val + s)) 64) : draw.Task.add_attempt t i w x ⦃ t' x' =>
      Ready σ p t' ∧ t'.weights = t.weights ∧ x' = { x with planes := x'.planes, long := x'.long } ∧
      Tried σ p s x.here.val (Function.update reach i.val (a + 1)) x'.planes.val x'.long.val ⦄ := by
  have := umax G.words
  have few := G.fit.seeds.2
  have d8 := (deg_le G.fit).2
  have em := ht.small.2.1
  have wl := words.1
  have ll := hx.long.1
  unfold draw.Task.add_attempt
  step as ⟨i1, e1⟩
  refine spec_bind (vec_from x.words i1 (by omega)) fun u hu => spec_bind (slice_to u 128#usize (by rw [hu]; simp; omega)) fun u1 h1 => ?_
  refine spec_bind (split_spec u1 t.x (by rw [h1, hu]; simp; omega)) fun y hy => ?_
  have four (k : ℕ) (hk : k < 256) : nth y.val k = rAt σ (slots p * i.val + s) k a := by
    rw [hy k hk, h1, nth_take _ (by simp; omega), hu, nth_drop, e1, words.2 _ (by omega), Frazil.Draw.half_word _ _ _ _ le_rfl,
      show 4 * (64 * (slots p * i.val + s)) + k = 256 * (slots p * i.val + s) + k by omega]
    exact Nat.mod_eq_of_lt (Frazil.Draw.four_lt σ a _)
  refine spec_bind (planes_loop y i x.here t.e.m w x.planes hi (by omega) (em ▸ hx.planes.1)) fun v ⟨lv, qv⟩ => ?_
  step as ⟨i2, e2⟩
  refine spec_bind (from_mut x.long i2 (by omega)) fun ⟨s2, back⟩ ⟨s1, b1⟩ => ?_
  refine spec_bind (slice_to_mut s2 256#usize (by rw [s1]; simp; omega)) fun ⟨s3, back'⟩ ⟨u3, b3⟩ => ?_
  have old (k : ℕ) (hk : k < 256) : nth s3.val k = nth x.long.val (256 * i.val + k) := by rw [u3, nth_take _ (by simpa using hk), s1, nth_drop, e2]
  have big := P_range.2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (add_rounded_spec s3 y t.n t.weights ht.fixed.1 (by rw [u3, s1]; simp; omega) (fun k hk => by rw [nth_eq]; exact (tw k hk).1.trans big)
    fun k hk => by have := (hx.long.2 _ hi k hk).2; rw [old k hk]; rw [hr] at this; omega) fun r ⟨lr, qr⟩ => (spec_ok _).2 ?_
  refine ⟨⟨ht.pieces, ht.weights, ht.big, ht.small, ht.fixed⟩, rfl, rfl, ⟨lv.trans hx.planes.1, fun j hj k hk => ?_⟩, by simp [b1, ll], fun j hj k hk => ?_⟩
  · by_cases e : j = i.val
    · subst e
      rw [Function.update_self, ringTo_succ, ← hr, ← hx.planes.2 _ hj k hk, hr, ← hw, ← four k hk]
      exact along_add (Proof.two_pow_G _ le_rfl) _ _ fun c hc => by rw [qv c (em ▸ hc) _ hj k hk, if_pos rfl]
    · rw [Function.update_of_ne e, ← hx.planes.2 j hj k hk]
      exact along_congr _ _ fun c hc => by rw [qv c (em ▸ hc) j hj k hk, if_neg e]
  · show Near (nth (back (back' r)).val _) _ _
    rw [b1, b3, s1, nth_window lr (by omega)]
    by_cases e : j = i.val
    · subst e
      obtain ⟨q1, q2⟩ := hx.long.2 _ hj k hk
      have sm : near P (nth y.val k : ZMod (2 ^ 17)) < 2 ^ 49 := rounded_lt (ZMod.val_lt _)
      have := Nat.mul_le_mul sm.le ((tw k hk).1.trans big).le
      rw [hr] at q1 q2
      rw [if_pos (by omega), Function.update_self, show 256 * i.val + k - i2.val = k by omega, qr k hk, old k hk, nth_eq t.weights.val]
      refine ⟨?_, by omega⟩
      rw [secondTo, sumTo_succ, ← secondTo, ← q1, Nat.cast_add, Nat.cast_mul, four k hk, ← (tw k hk).2]; rfl
    · rw [if_neg (by omega), Function.update_of_ne e]
      exact hx.long.2 j hj k hk

theorem turns_loop (i n m : Usize) (w : Array U32 8#usize) (v : alloc.vec.Vec U32) (piece : U32) (hi : i.val < n.val) (hm : m.val ≤ 8)
    (hv : v.val.length = m.val * n.val) : draw.Task.add_kit_loop ⟨0#usize, m⟩ i w v n piece ⦃ r => r.val.length = v.val.length ∧
      ∀ c < m.val, ∀ j < n.val, nth r.val (c * n.val + j) =
        if j = i.val then (nth v.val (c * n.val + j) + piece.val * nth w.val c) % 2 ^ 32 else nth v.val (c * n.val + j) ⦄ := by
  have big := v.property
  unfold draw.Task.add_kit_loop
  refine index_loop _ (fun g (r : alloc.vec.Vec U32) => r.val.length = v.val.length ∧ ∀ c, ∀ j < n.val, nth r.val (c * n.val + j) =
    if j = i.val ∧ c < g then (nth v.val (c * n.val + j) + piece.val * nth w.val c) % 2 ^ 32 else nth v.val (c * n.val + j))
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro g it it' y hg nx ⟨l, q⟩
    have lt := grid_lt hi hg
    rw [Nat.mul_comm n.val, Nat.mul_comm n.val] at lt
    simp only [draw.Task.add_kit_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [vget' y i2 (by omega), bind_tc_ok, aget w g (by simp; omega)]
    simp only [lift, bind_tc_ok]
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    rw [vmut' y i8 (by omega)]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by simp [l], fun c j hj => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, nth_set (by omega)]
    by_cases e : c = g.val ∧ j = i.val
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos (by omega), if_pos (by omega), core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, Rust.Scalar.size_eq, ← nth_eq,
        ← nth_eq, e2, e1, q _ _ hj, if_neg (by omega)]
      exact Nat.add_mod_mod ..
    · have := (grid_iff (c := g.val) (c' := c) hi hj).not.2 e
      rw [Nat.mul_comm n.val, Nat.mul_comm n.val] at this
      rw [if_neg (by omega), q c j hj]
      exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨l, q⟩
    simp only [draw.Task.add_kit_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun c hc j hj => by rw [q c j hj]; simp [hc]⟩

variable [X : Ext] {aes : Cipher}
theorem add_kit_spec (R : Standard X aes) (ea : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {s n : ℕ} {reach} (a i : Usize)
    (ha : a.val < σ.keys.sets.val.length) (w : Array U32 8#usize) (hw : InRing σ s a.val w) (own) (ho : Own σ s a.val own) (x : draw.Slot)
    (hi : i.val < n) (small : x.here.val ≤ 128 ∧ n ≤ 512 ∧ s < slots p) (hx : Kitted σ p s n reach x.sums.val x.scaled.val) (hr : reach i.val = a.val)
    (run : ∃ r ∈ x.runs.val[x.here.val + i.val]?, r.1.val = kitAt (slots p * i.val + s))
    (words : WordsAt (σ.tape a.val) x.words.val (128 * x.here.val + each p * i.val) (kitAt (slots p * i.val + s)) (each p / 2)) :
    draw.Task.add_kit t (a, i) w own x ⦃ x' => x' = { x with sums := x'.sums, scaled := x'.scaled, words := x'.words } ∧
      Frazil.Draw.Keeps (128 * x.here.val + each p * (i.val + 1)) x'.words.val x.words.val ∧
      Kitted σ p s n (Function.update reach i.val (a.val + 1)) x'.sums.val x'.scaled.val ⦄ := by
  have := umax G.words
  have sz := sizes G.row
  have few := G.fit.seeds.2
  have d8 := (deg_le G.fit).2
  have em := ht.small.2.1
  obtain ⟨-, es, ee⟩ := ht.fixed
  obtain ⟨wl, wq⟩ := words
  have e10 : each p = 10 + 16 * keepers p := rfl
  have es : t.strings.val = 5 + 8 * keepers p := es
  have sl := hx.sums.1
  have b1 : each p * i.val ≤ 154 * 512 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : slots p * i.val ≤ 9 * 512 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨r, er, kr⟩ := run
  obtain ⟨rl, rfl⟩ := List.getElem?_eq_some_iff.1 er
  unfold draw.Task.add_kit
  simp only [Std.uncurry_apply_pair]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [ee] at e2
  refine spec_bind (from_mut x.words i3 (by omega)) fun ⟨u, back⟩ ⟨u1, u2⟩ => ?_
  refine spec_bind (slice_to_mut u t.each (by rw [u1]; simp; omega)) fun ⟨y, back1⟩ ⟨y1, y2⟩ => ?_
  have yl : y.val.length = each p := by rw [y1, u1]; simp; omega
  have yq (j : ℕ) (hj : j < each p) : nth y.val j = number (read (σ.tape a.val) (16 * kitAt (slots p * i.val + s) + 8 * j) 8) := by
    rw [y1, nth_take _ (by omega), u1, nth_drop, ← wq j (by omega), e3, e1, e2]
  simp only [Std.uncurry_apply_pair]
  step as ⟨i4, e4⟩
  rw [vget' x.runs i4 (by omega), getElem!_pos _ _ (by omega)]
  simp only [e4, bind_tc_ok]
  generalize x.runs.val[x.here.val + i.val] = r at kr
  obtain ⟨block, _⟩ := r
  simp only [Std.uncurry_apply_pair] at kr ⊢
  step as ⟨i6, e6⟩
  refine spec_bind (slice_to_mut y i6 (by omega)) fun ⟨z, back2⟩ ⟨z1, z2⟩ => spec_bind room_spec fun bound hb => ?_
  have zl : z.val.length = i6.val := by rw [z1]; simp; omega
  refine spec_bind (Frazil.Draw.mend_spec R σ ea G.fit _ ht.pieces a block ha z bound P P_range hb ⟨by rw [kr, kitAt]; omega, by omega⟩
    fun j hj => by rw [z1, nth_take _ (by omega), yq j (by omega), kr]) fun m ⟨lm, qm⟩ => ?_
  have xl : (back2 m).val.length = each p := by rw [z2]; simp [yl]
  have low (j : ℕ) (hj : j < i6.val) : nth (back2 m).val j = σ.eight P a.val (4 * kitAt (slots p * i.val + s) + 2 * j) := by
    rw [z2, nth_eq, List.getElem!_setSlice!_middle _ _ _ _ (by omega), ← nth_eq, Nat.sub_zero, qm j (by omega), kr]
  have high (j : ℕ) (hj : i6.val ≤ j) : nth (back2 m).val j = nth y.val j := by
    rw [z2, nth_eq, List.getElem!_setSlice!_suffix _ _ _ _ (by omega), ← nth_eq]
  rw [sget _ 1#usize (by simp; omega), bind_tc_ok, sget _ 0#usize (by simp; omega), bind_tc_ok]
  refine spec_bind (scale_spec ht.big _ _) fun piece hp => ?_
  have nl : (alloc.vec.Vec.len x.sums).val = n := by simpa using sl
  refine spec_bind (turns_loop i _ t.e.m w x.scaled piece (by omega) (by omega) (by rw [em, nl, hx.scaled.1])) fun v ⟨lv, qv⟩ => ?_
  rw [vmut' x.sums i (by omega)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (slice_from _ 1#usize (by simp; omega)) fun s4 h4 => spec_bind (split_at_spec s4 t.strings (by rw [h4]; simp; omega))
    fun ⟨s5, s6⟩ ⟨h5, h6⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  step as ⟨i10, e10'⟩
  refine spec_bind (span_spec G.words) fun sp hsp => ?_
  rw [multiple_eq, e10', hsp, bind_tc_ok]
  have old := hx.sums.2 i.val x.sums.val[i.val]! (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem?_eq_getElem _)
  rw [hr] at old
  have one : (1#usize).val = 1 := rfl
  refine spec_bind (add_set_sums G.words G.fit _ old s5 s6 (by rw [h5, h4]; simp [wireLens]; omega) (by rw [h6, h4]; simp [wireLens]; omega)
    (fun j hj => ?_) (fun j hj => ?_) own ho) fun s7 h7 => (spec_ok _).2 ⟨rfl, ⟨by simp [u2], fun j hj => ?_⟩, ⟨by simpa using sl, fun j b hb => ?_⟩,
      lv.trans hx.scaled.1, fun j hj => ?_⟩
  · have hj : j < 5 + 8 * keepers p := hj
    rw [h5, nth_take _ (by omega), h4, nth_drop, one, low _ (by omega), show 2 * (1 + j) = 2 + 2 * j by omega, Nat.add_assoc]
  · have hj : j < 4 * (1 + 2 * keepers p) := hj
    rw [h6, nth_drop, h4, nth_drop, one, high _ (by omega), yq _ (by omega)]
    congr 2; omega
  · show (back (back1 (back2 m))).val[j]! = _
    rw [u2, y2, u1, back_get xl (by omega), if_neg (by rw [Nat.mul_succ] at hj; omega)]
  · simp only [alloc.vec.Vec.set_val_eq, Option.mem_def, List.getElem?_set] at hb
    split at hb
    · subst j
      rw [if_pos (by omega)] at hb
      rw [Function.update_self]; exact Option.some.inj hb ▸ h7
    · rw [Function.update_of_ne (Ne.symm ‹_›)]; exact hx.sums.2 j b hb
  · rw [nl, em] at qv
    by_cases e : j = i.val
    · subst e
      have pc : piece.val = σ.piece P (2 ^ 22) (4 * kitAt (slots p * i.val + s) + 2) (4 * kitAt (slots p * i.val + s)) a.val := by
        rw [hp, ← nth_eq, ← nth_eq, one, show (0#usize).val = 0 from rfl, low 1 (by omega), low 0 (by omega), Source.piece, Source.value,
          Source.value, Nat.mul_one, Nat.mul_zero, Nat.add_zero (4 * _)]
      rw [Function.update_self, ringTo_succ, ← hr, ← hx.scaled.2 _ hj, hr, ← hw, ← pc]
      exact along_add (Proof.two_pow_G _ le_rfl) _ _ fun c hc => by rw [qv c hc _ hj, if_pos rfl]
    · rw [Function.update_of_ne e, ← hx.scaled.2 j hj]
      exact along_congr _ _ fun c hc => by rw [qv c hc j hj, if_neg e]

end Refine.OutsideTables.Proof.Draw
