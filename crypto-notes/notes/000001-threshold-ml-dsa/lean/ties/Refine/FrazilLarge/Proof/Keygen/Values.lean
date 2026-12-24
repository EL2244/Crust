import Refine.FrazilLarge.Proof.Keygen.Base
import Refine.FrazilLarge.Proof.Dealer.Slots
import Refine.LargeEngine.Proof.Supply.Kit
/-! # Words of planes, values in slots and masks -/
noncomputable section
namespace Refine.FrazilLarge.Generation.Small
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open Script (branch_ok branch_err residual_err Shows)
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open frazil_large.keygen (Keygen Host First Stage)
open large_engine.base (Ring Data Planes)
open large_engine.points (Terms)
open large_engine.program (Program Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used matrixOf read Gives AllRed)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.FrazilLarge.Calls
open Refine.LargeEngine.Build (idx sidx umax)
open Finset
open Refine.LargeEngine.Proof.Gauss (vget vput)
open Refine.FrazilLarge.Proof.Dealer (plane_set)

theorem vat {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (p : Usize) (h : p.val < v.val.length) : v.index_usize p = ok v.val[p.val]! := by
  rw [← alloc.vec.Vec.index_slice_index, vget v p h]
theorem vlend {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (p : Usize) (h : p.val < v.val.length) :
    v.index_mut_usize p = ok (v.val[p.val]!, v.set p) := by rw [← alloc.vec.Vec.index_mut_slice_index, vput v p h]
section
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {x : Planes Self (UScalar ty)} {g : Grid}
theorem see_at (e : ρ ≠ .Bit) (l : List (UScalar ty)) (i : ℕ) : see ρ l i = (l[i]!).val := by rw [see, lane_of_ne e, nats_getD!]
theorem word_of (e : ρ ≠ .Bit) (h : Holds ρ x g) {c i : ℕ} (hc : c < g.planes) (hi : i < g.count) :
    ((x.data.val[c * g.count + i]!).val : ZMod (LargeEngine.size ρ)) = g.val c i := by
  have := h.see hc (i := i) (by rwa [per_of_ne e, wordsFor_of_ne e, one_mul])
  rwa [per_of_ne e, wordsFor_of_ne e, one_mul, if_pos hi, see_at e] at this
theorem holds_words (e : ρ ≠ .Bit) (hp : x.planes.val = g.planes) (hc : x.count.val = g.count) (caps : g.planes < 2 ^ 16 ∧ g.count < 2 ^ 44)
    (hl : x.data.val.length = g.planes * g.count) (hr : ∀ j < g.planes * g.count, (x.data.val[j]!).val < LargeEngine.size ρ)
    (h : ∀ c < g.planes, ∀ i < g.count, ((x.data.val[c * g.count + i]!).val : ZMod (LargeEngine.size ρ)) = g.val c i) : Holds ρ x g := by
  refine holds_of_see hp hc caps (by rwa [wordsFor_of_ne e]) ((reduced_iff e).2 fun y hy => ?_) fun c k i hi => ?_
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact bang hj ▸ hr j (hl ▸ hj)
  · rw [per_of_ne e, wordsFor_of_ne e, one_mul] at hi ⊢
    rw [if_pos hi, see_at e, h c k i hi]
theorem plane_at (e : ρ ≠ .Bit) {n i : ℕ} {l : List (UScalar ty)} {f : ℕ → ℤ} (h : Plane ρ n l f) (hi : i < n) :
    i < l.length ∧ (l[i]!).val = (f i % LargeEngine.size ρ).toNat ∧ ((l[i]!).val : ZMod (LargeEngine.size ρ)) = f i :=
  ⟨by rwa [h.length, wordsFor_of_ne e], by rw [← nats_getD!, ← lane_of_ne e]; exact h.lane hi, by rw [← see_at e]; exact h.inside i hi⟩
theorem put_spec (B : large_engine.base.Base Self (UScalar ty)) [Laws B ρ] {n : ℕ} {f : ℕ → ℤ} (s : Slice (UScalar ty)) (i : Usize) (v : U64) {y : ℤ}
    (h : Plane ρ n s.val f) (hi : i.val < n) (hq : ρ = .Q → v.val < q) (hv : (v.val : ZMod (LargeEngine.size ρ)) = y) :
    B.put s i v ⦃ r => Plane ρ n r.val fun j => f j + if j = i.val then y else 0 ⦄ :=
  spec_mono (Base.put_spec B s i v (hi.trans_le h.room)) fun _ hr => h.add (hr.2 h.reduced hq)
    (fun j _ => by split <;> simp [hv]) fun j a _ => if_neg (by omega)
/-- A loop that sets one word after the other. -/
theorem data_loop {β : Type} (body : Span × Planes Self (UScalar ty) → Result (ControlFlow (Span × Planes Self (UScalar ty)) β))
    (fin : Planes Self (UScalar ty) → β) (P : ℕ → UScalar ty → Prop) (b : Usize) (x : Planes Self (UScalar ty)) (hb : x.data.val.length = b.val)
    (hs : ∀ (i : Usize) it it' (y : Planes Self (UScalar ty)), i.val < b.val → nextOf it = ok (some i, it') → y.data.val.length = b.val →
      y.data.val[i.val]! = x.data.val[i.val]! → body (it, y) ⦃ r => ∃ v, r = .cont (it', { y with data := y.data.set i v }) ∧ P i.val v ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done (fin y))) :
    loop body (⟨0#usize, b⟩, x) ⦃ r => ∃ y, r = fin y ∧ y.planes = x.planes ∧ y.count = x.count ∧ y.data.val.length = b.val ∧
      ∀ j < b.val, P j y.data.val[j]! ⦄ := by
  refine index_loop _ (fun k y => y.planes = x.planes ∧ y.count = x.count ∧ y.data.val.length = b.val ∧ (∀ j < k, P j y.data.val[j]!) ∧
    ∀ j, k ≤ j → y.data.val[j]! = x.data.val[j]!) _ _ _ _ (by simp) ⟨rfl, rfl, hb, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2, h3, h4, h5⟩
    refine spec_mono (hs i it it' y hi e h3 (h5 _ le_rfl)) ?_
    rintro _ ⟨v, rfl, hv⟩
    refine ⟨_, rfl, h1, h2, by simpa using h3, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [alloc.vec.Vec.set_val_eq, Gauss.bang_set v (by omega)]
    · split <;> rename_i c
      · exact c ▸ hv
      · exact h4 j (by omega)
    · rw [if_neg (by omega)]; exact h5 j (by omega)
  · rintro it it' y e ⟨h1, h2, h3, h4, -⟩
    rw [hd it it' y e]
    exact (spec_ok _).2 ⟨_, rfl, y, rfl, h1, h2, h3, h4⟩
theorem zero_length (e : ρ ≠ .Bit) {a n : ℕ} (h : Holds ρ x (.zero a n)) : x.planes.val = a ∧ x.count.val = n ∧ x.data.val.length = a * n :=
  ⟨h.planes, h.count, by rw [h.length, wordsFor_of_ne e]; rfl⟩
end

theorem place_lt : ∀ i < 128, place i < 64 ∧ ((BitVec.ofNat 8 i >>> 1).reverse >>> 2).toNat = place i := by decide +kernel
theorem place_spec (i : Usize) (h : i.val < 128) : keygen.place i ⦃ r => r.val = place i.val ⦄ := by
  unfold keygen.place
  simp only [lift, bind_tc_ok, core.num.U8.reverse_bits]
  step as ⟨a, _, ea⟩
  step as ⟨b, _, eb⟩
  have : (UScalar.cast .U8 i).bv = BitVec.ofNat 8 i.val := BitVec.eq_of_toNat_eq (by simp)
  rw [← (place_lt _ h).2, ← this, show (UScalar.cast .Usize b).val = b.bv.toNat by scalar_tac, show b.bv = _ from eb, show a.bv = _ from ea]

variable [W : Fact Words64]
section
variable {Self : Type} {ty : UScalarTy} (B : large_engine.base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
theorem enter_spec (e : ρ ≠ .Huge) (t : Terms) (ht : Valid t) (hs : t.slots.val ≤ 100) (me : Usize) (hm : me.val < t.n.val) :
    keygen.enter B t me ⦃ m => IsMat ρ m (enter ρ t me.val) ∧ m.high.val = [] ⦄ := by
  have := umax
  have sz := Supply.sizes ht
  have c8 := coords_le ρ
  have l4 : 1 ≤ lanes ρ ∧ lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
  have lk : lanes ρ * t.slots.val ≤ 4 * 100 := Nat.mul_le_mul l4.2 hs
  unfold keygen.enter keygen.enter_loop0
  simp only [L.ring, bind_tc_ok, lift]
  refine spec_bind (Ring.lanes_spec ρ) fun lanes hl => ?_
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec Element) => AreElems ρ v.val ((List.range k).map (slotAt ρ)))
    (fun v => AreElems ρ v.val ((List.range t.slots.val).map (slotAt ρ))) _ _ _ (by simp) (by simp [AreElems]) ?_ ?_) fun slots hS => ?_
  · intro s it it' v hs' n h
    have := h.length_eq
    simp only [keygen.enter_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Terms.slot_spec B t s (by omega)) fun a ha => spec_bind (alloc.vec.Vec.push_spec v a (by simp at this; omega)) fun w hw =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hw, List.range_succ, List.map_append]
    exact List.rel_append h (.cons ha .nil)
  · intro it it' v n h
    simp only [keygen.enter_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (Terms.point_spec B t me (Supply.point_lt ht hm)) fun a ha => ?_
  refine spec_bind (points.lagrange_spec B e _ _ _ [pointAt t ρ me.val] (by simpa using hS) (.cons ha .nil) (by simp; omega) (by simp)) fun w hw => ?_
  refine spec_bind (Ring.planes_spec ρ) fun rows hr => spec_bind (Usize.mul_spec (by rw [hl]; omega)) fun cols hc => ?_
  rw [hl] at hc
  refine spec_bind (Matrix.new_spec rows cols (by omega) (by omega)) fun out ⟨ho, hh⟩ => ?_
  obtain ⟨o1, o2, -, o3, -⟩ := ho ρ
  simp only [matZero_rows, matZero_cols] at o1 o2 o3
  let M := enter ρ t me.val
  unfold keygen.enter_loop1
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = rows.val * cols.val ∧
    ∀ j < k, ∀ c < rows.val, IsScalar ρ v.val[c * cols.val + j]! (M.val c j)) (fun v => v.val.length = rows.val * cols.val ∧
    ∀ j < cols.val, ∀ c < rows.val, IsScalar ρ v.val[c * cols.val + j]! (M.val c j)) _ _ _ (by simp) ⟨o3, by simp⟩ ?_ ?_) fun v ⟨h1, h2⟩ =>
    (spec_ok _).2 ⟨isMat_of_entries (o1.trans hr) (o2.trans hc) ⟨by show coords ρ < _; omega, by show LargeEngine.lanes ρ * _ < _; omega⟩
      (by rw [h1, hr, hc]; rfl) hh fun c h j hj => by have := h2 j (hc ▸ hj) c (hr ▸ h); rwa [hc] at this, hh⟩
  · rintro j it it' v hj n ⟨h1, h2⟩
    rw [o2] at hj
    have lt : j.val / lanes.val < t.slots.val := Nat.div_lt_of_lt_mul (by rw [hl]; omega)
    have lw := hw.length_eq
    rw [weightTable_length] at lw
    simp only [keygen.enter_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i2, e2⟩
    rw [vat w i2 (by simp at lw; omega), bind_tc_ok]
    step as ⟨i3, e3⟩
    have m := Nat.mod_lt j.val (show 0 < lanes.val by omega)
    have one := elems_at hw (i := i2.val) (by simp [weightTable_length]; omega)
    have eq := weightTable_at ((List.range t.slots.val).map (slotAt ρ)) [pointAt t ρ me.val] (r := 0) (k := i2.val) (by simp) (by simp; omega)
    rw [Nat.zero_mul, Nat.zero_add] at eq
    rw [eq] at one
    refine spec_bind (points.lane_in_spec B e i3 (by omega)) fun b hb => spec_bind (points.mul_spec B e _ b _ _ one hb) fun y hy => ?_
    unfold keygen.enter_loop1_loop0
    refine spec_bind (index_loop _ (fun k (u : alloc.vec.Vec U64) => u.val.length = v.val.length ∧ (∀ a, a % cols.val ≠ j.val → u.val[a]! = v.val[a]!) ∧
      ∀ c < k, u.val[c * cols.val + j.val]! = y.val[c]!) (fun u => u.val.length = v.val.length ∧ (∀ a, a % cols.val ≠ j.val → u.val[a]! = v.val[a]!) ∧
      ∀ c < rows.val, u.val[c * cols.val + j.val]! = y.val[c]!) _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_) fun u ⟨u1, u2, u3⟩ =>
      (spec_ok _).2 ⟨_, rfl, u1.trans h1, fun i hi c hc' => ?_⟩
    · rintro c it it' u hc' n ⟨u1, u2, u3⟩
      rw [o1] at hc'
      have room := index_lt hc' hj
      have top : rows.val * cols.val ≤ 8 * 400 := Nat.mul_le_mul (by omega) (by omega)
      simp only [keygen.enter_loop1_loop0.body, n, bind_tc_ok, uncurry_apply_pair, Gauss.aget y c (by simp; omega)]
      refine spec_bind (Usize.mul_spec (by rw [o2]; omega)) fun a ea => spec_bind (Usize.add_spec (by rw [ea, o2]; omega)) fun a' ea' => ?_
      rw [ea, o2] at ea'
      rw [vput u a' (by omega), bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, by simpa using u1, fun z hz => ?_, fun d hd => ?_⟩ <;>
        rw [alloc.vec.Vec.set_val_eq, Gauss.bang_set _ (by omega), ea']
      · rw [if_neg (fun k => hz (by rw [k, block_mod _ hj])), u2 z hz]
      · split <;> rename_i k
        · rw [Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel k)]
        · exact u3 d (by by_contra k'; exact k (by rw [show d = c.val by omega]))
    · rintro it it' u n h
      simp only [keygen.enter_loop1_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, o1 ▸ h⟩
    · by_cases k : i = j.val
      · rw [k, u3 c hc']
        simpa [M, enter, e2, e3, hl] using elem_at hy (c := c) (by omega)
      · rw [u2 _ (by rwa [block_mod _ (by omega)])]; exact h2 i (by omega) c hc'
  · rintro it it' v n h
    simp only [keygen.enter_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, o2 ▸ h⟩

theorem value_spec (e : ρ = .Bit ∨ ρ = .Wide) (x : Planes Self (UScalar ty)) {g : Grid} (h : Holds ρ x g) (v t : Usize)
    (hv : 8 * (v.val / 4) + 8 ≤ g.planes) (ht : t.val < g.count) : keygen.value B x v t ⦃ r => r.val = valueOf ρ g v.val t.val ⦄ := by
  have := umax
  have := h.caps
  have ne : ρ ≠ .Huge := by rcases e with rfl | rfl <;> simp
  have same : pub ρ = LargeEngine.size ρ := by rcases e with rfl | rfl <;> rfl
  have c8 : coords ρ = 8 := by rcases e with rfl | rfl <;> rfl
  unfold keygen.value keygen.value_loop
  step as ⟨i, ei⟩
  refine spec_bind (points.lane_out_spec B ne i (by omega)) fun row hr => ?_
  refine index_loop _ (fun k (o : U64) => IsScalar ρ o (∑ c ∈ range k, laneOut ρ i.val c * g.val (8 * (v.val / 4) + c) t.val)) _ _ _ _ (by simp)
    (by simpa using scalar_zero ρ) ?_ ?_
  · intro c it it' o hc n ho
    have hc : c.val < 8 := by simpa using hc
    simp only [keygen.value_loop.body, n, bind_tc_ok, uncurry_apply_pair, Gauss.aget row c (by simpa using hc)]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (LargeEngine.Calls.Planes.plane_spec B x g h i3 (by omega)) fun s hs => spec_bind (Supply.get_plane B ne s t hs ht) fun y hy => ?_
    have hy : IsScalar ρ y (g.val i3.val t.val) := ⟨hy.1, by rw [scalar_eq ne, same]; exact (Int.cast_natCast _).trans hy.2⟩
    refine spec_bind (Base.mul_spec B _ y _ _ ne (row_eight.1 hr c.val hc) hy) fun z hz => spec_bind (Base.add_spec B o z _ _ ne ho hz) fun w hw =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [sum_range_succ, show 8 * (v.val / 4) + c.val = i3.val by omega]
  · intro it it' o n ho
    simp only [keygen.value_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have lt : o.val < LargeEngine.size ρ := by
      rcases e with rfl | rfl
      · exact Nat.lt_succ_of_le ho.1
      · exact o.hBounds
    have key : ((o.val : ℤ) : ZMod (LargeEngine.size ρ)) = outAt ρ (v.val % 4) (g.point ρ (v.val / 4) t.val) := by
      rw [← scalar_eq ne, ho.down, outAt, c8, ← ei]
      push_cast
      exact sum_congr rfl fun c hc => by rw [Grid.point, coord_elem_mod _ (c8 ▸ mem_range.1 hc), c8, mul_comm _ 8]
    rw [valueOf, ← (ZMod.intCast_eq_intCast_iff' _ _ _).1 key, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
end

theorem chosen_spec (p : Profile) (h : Listed p) (fresh : Digest) (kept request : Slice U8) :
    keygen.chosen p fresh kept request ⦃ r => AreData r.val (masks p (bytes fresh.val) (bytes kept.val) (bytes request.val)) ⦄ := by
  have := umax
  have sz := h.sizes
  have ws := wires_le h
  have twelve : keygen.TESTS = 12#usize := by unfold keygen.TESTS; rfl
  have top : p.terms.slots.val * wiresOf p ≤ 17 * 352 := Nat.mul_le_mul (by omega) ws.2.1
  have four : 4 * p.terms.slots.val * wiresOf p = 4 * (p.terms.slots.val * wiresOf p) := Nat.mul_assoc ..
  unfold keygen.chosen
  refine spec_bind (wires_spec p h) fun count hc => ?_
  simp only [lift, bind_tc_ok, twelve, alloc.vec.Vec.deref_mut, uncurry_apply_pair, LargeEngine.Calls.Planes.clone_eq _ _ core.clone.CloneU64 fun _ => rfl,
    show Array.index_usize keygen.MASKS 0#usize = ok 33#usize by unfold keygen.MASKS; rfl,
    show Array.index_usize keygen.MASKS 1#usize = ok 56#usize by unfold keygen.MASKS; rfl]
  refine spec_bind (oracle_spec _ _ (by constructor <;> decide +kernel)) fun st hst => ?_
  rw [show joined _ = bytes fresh.val ++ bytes kept.val ++ bytes request.val by simp [joined, Rust.parts]] at hst
  unfold masks
  generalize oracle _ _ = t at hst ⊢
  step as ⟨i, ei⟩
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ i count (by omega) (by omega)) fun r hr => spec_bind (LargeEngine.Calls.Planes.new_spec _ 1#usize 12#usize (by simp) (by simp))
    fun m hm => ?_
  obtain ⟨r1, r2, r3⟩ := zero_length (by simp) hr
  obtain ⟨m1, m2, m3⟩ := zero_length (by simp) hm
  rw [ei, hc] at r3
  step as ⟨i1, e1⟩
  refine spec_bind (Usize.mul_spec (by rw [e1, hc]; omega)) fun i2 e2 => ?_
  rw [e1, hc] at e2
  refine spec_bind (Base.draw_spec large_engine.base.Wide.Insts.Large_engineBaseBaseU64 st (t, 0) r.data.slice i2 33#usize _ _ hst rfl (by simp [Width])
    (by omega) (r3.trans (by rw [wordsFor_of_ne (by simp), e2]))) ?_
  rintro ⟨st1, s5⟩ ⟨f1, p1⟩
  refine spec_bind (Base.draw_spec large_engine.base.Wide.Insts.Large_engineBaseBaseU64 st1 _ m.data.slice 12#usize 56#usize _ _ f1 rfl (by simp [Width])
    (by simp) (m3.trans rfl)) ?_
  rintro ⟨_, s7⟩ ⟨-, p2⟩
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ 1#usize 12#usize (by simp) (by simp)) fun last hl => ?_
  obtain ⟨l1, l2, l3⟩ := zero_length (by simp) hl
  let R (v i : ℕ) : ℤ := (number (read t (5 * (v * wiresOf p + i)) 5) % 2 ^ 33 : ℕ)
  let M (_ k : ℕ) : ℤ := (number (read t (20 * p.terms.slots.val * wiresOf p + 7 * k) 7) : ℕ)
  have small (k : ℕ) : number (read t k 7) < 2 ^ 56 := (Rust.number_lt _).trans_le (by simp [Mldsa.read])
  have hR : Holds .Wide ({ r with data := ⟨s5⟩ } : Planes large_engine.base.Wide U64) ⟨4 * p.terms.slots.val, wiresOf p, R⟩ := by
    refine holds_words (by simp) (r1.trans ei) (r2.trans hc) ⟨by simp; omega, by simp; omega⟩ (p1.length.trans (by rw [wordsFor_of_ne (by simp), e2]))
      (fun j _ => UScalar.hBounds _) fun c a i b => ?_
    have lt : c * wiresOf p + i < i2.val := e2 ▸ index_lt a b
    simpa [R, List.getD_eq_getElem?_getD, lt] using (plane_at (by simp) p1 lt).2.2
  have hM : Holds .Wide ({ m with data := ⟨s7⟩ } : Planes large_engine.base.Wide U64) ⟨1, 12, M⟩ := by
    refine holds_words (by simp) m1 m2 ⟨by simp, by simp⟩ (p2.length.trans (wordsFor_of_ne (by simp) _)) (fun j _ => UScalar.hBounds _) fun c a i b => ?_
    have := (plane_at (by simp) p2 b).2.2
    obtain rfl : c = 0 := by simpa using a
    rw [List.getD_eq_getElem _ _ (by simpa using b), List.getElem_map, List.getElem_range] at this
    rw [Nat.zero_mul, Nat.zero_add]
    refine this.trans (congrArg _ (congrArg _ ((Nat.mod_eq_of_lt (small _)).trans (congrArg (number <| read t · 7) ?_))))
    simp [e2]; ring
  have low {x : U64} {y : ℤ} (e : (x.val : ZMod (LargeEngine.size .Wide)) = y) (h0 : 0 ≤ y) (h1 : y < 2 ^ 56) : ((x.val % q : ℕ) : ZMod (LargeEngine.size .Q)) = y := by
    have := (ZMod.intCast_eq_intCast_iff' x.val y _).1 ((Int.cast_natCast _).trans e)
    have lt : x.val < 2 ^ 64 := x.hBounds
    simp only [LargeEngine.size] at this
    exact (ZMod.natCast_mod _ q).trans ((Int.cast_natCast _).symm.trans (congrArg _ (by omega)))
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun o1 g1 => spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [g1]; omega)) fun o2 g2 => ?_
  let front : List LargeEngine.Vector := [some (.Wide, ⟨4 * p.terms.slots.val, wiresOf p, R⟩), some (.Wide, ⟨1, 12, M⟩)]
  let lane (b : ℕ) : LargeEngine.Vector := some (.Q, ⟨p.terms.slots.val, wiresOf p, fun s => R (4 * s + b)⟩)
  unfold keygen.chosen_loop0
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec Data) => AreData o.val (front ++ (List.range k).map lane))
    (fun o => AreData o.val (front ++ (List.range 4).map lane)) _ _ _ (by simp) (by rw [g2, g1]; exact .cons hR (.cons hM .nil)) ?_ ?_) fun o3 g3 => ?_
  · intro b it it' o hb n ho
    have hb : b.val < 4 := by simpa using hb
    have lo := ho.length_eq
    simp only [keygen.chosen_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Planes.new_spec _ _ count (by omega) (by omega)) fun x hx => spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun all ea => ?_
    obtain ⟨x1, x2, x3⟩ := zero_length (by simp) hx
    unfold keygen.chosen_loop0_loop0
    refine spec_bind (data_loop _ id (fun j v => v.val < q ∧ (v.val : ZMod (LargeEngine.size .Q)) = R (4 * (j / wiresOf p) + b.val) (j % wiresOf p))
      all x (x3.trans ea.symm) ?_ ?_) ?_
    · intro j it it' y hj n ly _
      rw [ea, hc] at hj
      have d : j.val / wiresOf p < p.terms.slots.val := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have md := Nat.mod_lt j.val (show 0 < wiresOf p by omega)
      simp only [keygen.chosen_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
      step as ⟨i3, e3⟩
      rw [hc] at e3
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ _ _ hR i5 (by simp; omega)) fun s hs => ?_
      step as ⟨i6, e6⟩
      rw [hc] at e6
      obtain ⟨a1, -, a2⟩ := plane_at (by simp) hs (i := i6.val) (by simp; omega)
      rw [sidx s i6 a1, bind_tc_ok, ← bang a1]
      refine spec_bind (reduce_word_spec _) fun z hz => ?_
      rw [vlend y.data j (by rw [ly, ea, hc]; exact hj), bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨z, rfl, hz ▸ Nat.mod_lt _ (by decide), ?_⟩
      rw [hz, low a2 (Int.natCast_nonneg _) (by simp only [R]; omega), e5, e4, e3, e6]
    · intro it it' y n
      simp only [keygen.chosen_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair, id]
    rintro _ ⟨y, rfl, y1, y2, y3, y4⟩
    rw [ea, hc] at y3 y4
    refine spec_bind (alloc.vec.Vec.push_spec o _ (by simp [front] at lo; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', List.range_succ, List.map_append, ← List.append_assoc]
    refine List.rel_append ho (.cons (holds_words (by simp) (y1 ▸ x1) (y2 ▸ x2.trans hc) ⟨by simp; omega, by simp; omega⟩ y3
      (fun j hj => (y4 j hj).1) fun c a i b' => ?_) .nil)
    rw [(y4 _ (index_lt a b')).2, block_div _ b', block_mod _ b']
  · intro it it' o n ho
    simp only [keygen.chosen_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
  unfold keygen.chosen_loop1
  refine spec_bind (data_loop _ id (fun j v => v.val < q ∧ (v.val : ZMod (LargeEngine.size .Q)) = M 0 j) 12#usize last l3 ?_ ?_) ?_
  · intro j it it' y hj n ly _
    have a := word_of (by simp) hM (c := 0) (i := j.val) (by simp) hj
    simp only [keygen.chosen_loop1.body, n, bind_tc_ok, uncurry_apply_pair, vget ⟨s7⟩ j (p2.length ▸ hj), vput y.data j (ly ▸ hj)]
    refine spec_bind (reduce_word_spec _) fun z hz => (spec_ok _).2 ⟨z, rfl, hz ▸ Nat.mod_lt _ (by decide), ?_⟩
    rw [hz]
    exact low (by simpa using a) (Int.natCast_nonneg _) (by have := small (20 * p.terms.slots.val * wiresOf p + 7 * j.val); simp only [M]; omega)
  · intro it it' y n
    simp only [keygen.chosen_loop1.body, n, bind_tc_ok, uncurry_apply_pair, id]
  rintro _ ⟨y, rfl, y1, y2, y3, y4⟩
  have lo := g3.length_eq
  refine spec_mono (alloc.vec.Vec.push_spec o3 _ (by simp [front] at lo; omega)) fun o' ho' => ?_
  rw [ho']
  exact List.rel_append g3 (.cons (holds_words (by simp) (y1 ▸ l1) (y2 ▸ l2) ⟨by simp, by simp⟩ y3 (fun j hj => (y4 j hj).1)
    fun c a i b => by rw [show c = 0 by simpa using a, Nat.zero_mul, Nat.zero_add]; exact (y4 i b).2) .nil)

end Refine.FrazilLarge.Generation.Small
