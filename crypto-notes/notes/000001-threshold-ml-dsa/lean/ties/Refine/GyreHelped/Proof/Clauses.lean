import Refine.GyreHelped.Proof.Key
/-! # The challenge and the public test -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

theorem nats_get {ty} {l : List (UScalar ty)} {n : ℕ} {f : Fin n → ℕ} (h : nats l = ofFn f) : l.length = n ∧ ∀ i : Fin n, l[i.val]!.val = f i := by
  have hl : l.length = n := by simpa only [nats_length, List.length_ofFn] using congrArg List.length h
  refine ⟨hl, fun i => ?_⟩
  have := List.getElem_of_eq h (i := i.val) (by rw [nats_length, hl]; exact i.isLt)
  rw [List.getElem_ofFn] at this
  rw [getElem!_pos l i.val (hl ▸ i.isLt), ← this]
  simp only [nats, List.getElem_map]
theorem nats_ofFn {ty} {l : List (UScalar ty)} {n : ℕ} {f : Fin n → ℕ} (hl : l.length = n) (h : ∀ i : Fin n, l[i.val]!.val = f i) :
    nats l = ofFn f := List.ext_getElem (by rw [nats_length, List.length_ofFn, hl]) fun i h1 h2 => by
  rw [List.getElem_ofFn, ← h, getElem!_pos l i (by rwa [nats_length] at h1)]
  simp only [nats, List.getElem_map]
theorem ints_get {ty} {l : List (IScalar ty)} {n : ℕ} {f : Fin n → ℤ} (h : IntsAre l f) : l.length = n ∧ ∀ i : Fin n, l[i.val]!.val = f i := by
  refine ⟨h.length, fun i => ?_⟩
  have := List.getElem_of_eq h (i := i.val) (by rw [ints_length, h.length]; exact i.isLt)
  rw [List.getElem_ofFn] at this
  rw [getElem!_pos l i.val (h.length ▸ i.isLt), ← this]
  simp only [ints, List.getElem_map]
theorem ints_ofFn {ty} {l : List (IScalar ty)} {n : ℕ} {f : Fin n → ℤ} (hl : l.length = n) (h : ∀ i : Fin n, l[i.val]!.val = f i) :
    IntsAre l f := List.ext_getElem (by rw [ints_length, List.length_ofFn, hl]) fun i h1 h2 => by
  rw [List.getElem_ofFn, ← h, getElem!_pos l i (by rwa [ints_length] at h1)]
  simp only [ints, List.getElem_map]
theorem read_slice {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos s.val _ h]

/-- The digits of `Ē*` and then `w₁*`. -/
theorem digits_of_spec {e : Fin 308 → Fq} (v : Slice U32) (hv : Holds v.val (ofFn e)) : sign.digits_of v ⦃ r =>
    nats r.val = ofFn fun k : Fin (6 * 256) => (e ⟨k / 5, by omega⟩).val / 16 ^ (k.val % 5) % 16 ⦄ := by
  have := usize_big
  have lv := hv.len
  have n2 : key.N2.val = 1536 := by simp [key.N2]
  unfold sign.digits_of sign.digits_of_loop
  refine spec_mono (push_loop _ (fun k a => a.val = v.val[k / 5]!.val / 16 ^ (k % 5) % 16) _ _ rfl ?_ ?_) ?_
  · intro c it it' x hc en hx
    simp only [sign.digits_of_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    have : i < v.len := by scalar_tac
    simp only [this, if_true, bind_assoc]
    step as ⟨i', hi'⟩
    step with read_slice v i' (by omega) as ⟨u, hu⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨y, hy⟩
    refine ⟨f, y, ?_, hy, rfl⟩
    rw [hf, hd, hb, ha, hu, hi', Nat.shiftRight_eq_div_pow, pow_mul]
    rfl
  · intro it it' x e
    simp [sign.digits_of_loop.body, e]
  · rintro r ⟨h1, h2⟩
    exact nats_ofFn (by omega) fun k => by rw [h2 k (by omega), hv.ofFn_get ⟨k / 5, by omega⟩]
theorem w1_of_spec {d : Vec 6 Fq} {e : Fin 308 → Fq} (u v : Slice U32) (hu : Holds u.val (ofFn d))
    (hv : nats v.val = ofFn fun k : Fin (6 * 256) => (e ⟨k / 5, by omega⟩).val / 16 ^ (k.val % 5) % 16) :
    public_test.w1_of u v ⦃ r => nats r.val = ofFn fun k => (Layer.highOfPacked d e k).val ⦄ := by
  have := usize_big
  have lu := hu.len
  obtain ⟨lv, gv⟩ := nats_get hv
  have c : ¬ u.len < v.len := by scalar_tac
  unfold public_test.w1_of public_test.w1_of_loop
  simp only [c, if_false, bind_tc_ok]
  refine spec_mono (push_loop _ (fun k a => a.val = (32 - u.val[k]!.val % 16 - v.val[k]!.val % 16) % 16) _ _ rfl ?_ ?_) ?_
  · intro j it it' x hj en hx
    have hj : j.val < v.val.length := by simpa using hj
    simp only [public_test.w1_of_loop.body, en, bind_tc_ok]
    step with read_slice u j (by omega) as ⟨a, ha⟩
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    step with read_slice v j hj as ⟨a3, h3⟩
    step as ⟨a4, h4⟩
    step as ⟨a5, h5⟩
    step as ⟨a6, h6⟩
    step as ⟨y, hy⟩
    exact ⟨a6, y, by rw [h6, h5, h4, h3, h2, h1, ha], hy, rfl⟩
  · intro it it' x e
    simp [public_test.w1_of_loop.body, e]
  · rintro r ⟨h1, h2⟩
    have h0 : v.len.val = 6 * 256 := by simpa using lv
    refine nats_ofFn (h1.trans h0) fun k => ?_
    rw [h2 k (by rw [h0]; exact k.isLt), gv, hu.ofFn_get k, Layer.highOfPacked]
    generalize (d k).val = x
    generalize (e _).val / _ = y
    rw [← ZMod.natCast_mod x, ← ZMod.natCast_mod y, Nat.mod_mod]
    have hx := Nat.mod_lt x (by decide : 0 < 16)
    have hy := Nat.mod_lt y (by decide : 0 < 16)
    generalize x % 16 = x at *
    generalize y % 16 = y at *
    revert y
    revert x
    decide +kernel

theorem w1_polys_spec (v : Slice U32) (hv : v.val.length = 1536) :
    sign.w1_polys v ⦃ r => ∀ (i : Fin 6) (j : Fin 256), (r.val[i.val]!).val[j.val]! = v.val[256 * i.val + j.val]! ⦄ := by
  have n2 : key.N2.val = 1536 := by simp [key.N2]
  unfold sign.w1_polys sign.w1_polys_loop
  refine index_loop _ (fun n (x : Array Poly 6#usize) => ∀ (i : Fin 6) (j : Fin 256), 256 * i.val + j.val < n →
    (x.val[i.val]!).val[j.val]! = v.val[256 * i.val + j.val]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' x hc en h
    simp only [sign.w1_polys_loop.body, en, bind_tc_ok]
    step with read_slice v c (by omega) as ⟨a, ha⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨b, back, e1, e2⟩
    step as ⟨b1, e3⟩
    refine ⟨_, rfl, fun i j hij => ?_⟩
    rw [e2, Mldsa.set_get _ _ _ _ (by simp; omega)]
    split_ifs with c1
    · rw [e3, Mldsa.set_get _ _ _ _ (by simp; omega)]
      split_ifs with c2
      · rw [ha]; congr 1; omega
      · rw [← h i j (by omega), e1, c1, getElem!_pos x.val]
    · exact h i j (by omega)
  · intro it it' x en h
    simp only [sign.w1_polys_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun i j => h i j (by omega)⟩
theorem challenge_spec {w : Vec 6 (ZMod 16)} (mu : Array U8 64#usize) (v : Slice U32) (hv : nats v.val = ofFn fun k => (w k).val) :
    sign.challenge mu v ⦃ ct ch => bytes ct.val = take 48 (H (bytes mu.val ++ w1Encode w)) ++ List.replicate 16 0 ∧
      IsHat ch (Wrapped.chal H (bytes mu.val) w) ⦄ := by
  obtain ⟨lv, gv⟩ := nats_get hv
  have ks : key.SET = .MlDsa65 := by simp [key.SET]
  unfold sign.challenge
  rw [ks]
  step with w1_polys_spec v lv as ⟨a, ha⟩
  step as ⟨s, hs⟩
  have g (i : Fin 6) (j : Fin 256) : (s.val[i.val]!).val[j.val]!.val = (elt w i j).val := by
    rw [hs, to_slice_val, ha, ← pair_val, gv]; rfl
  step with Mldsa.commitment_hash_spec .MlDsa65 mu s ⟨by simp [hs]; decide, fun i hi j hj => by
    rw [g ⟨i, hi⟩ ⟨j, hj⟩]; exact ZMod.val_lt _⟩ as ⟨ct, hc⟩
  have hc : bytes ct.val = take 48 (H (bytes mu.val ++ w1Encode w)) ++ List.replicate 16 0 := by
    rw [hc, H, Fips204.take_out _ (by decide), ← w1Encode_rows g]; rfl
  step as ⟨s1, h1⟩
  step with challenge_row s1 (by simp [h1]) as ⟨c, h2⟩
  step with ntt_row h2 as ⟨ch, h3⟩
  refine ⟨hc, ?_⟩
  rw [h1, to_slice_val, hc, List.take_left' (by rw [take, List.length_take, List.length_ofFn]; rfl)] at h3
  exact h3

/-! ## `D` modulo 1024 -/
theorem offset_eq (d : Fq) : GyreHelped.offset d =
    if 513 < d.val % 1024 then ((d.val % 1024 : ℕ) : ℤ) - 1025 else ((d.val % 1024 : ℕ) : ℤ) - 1 := by
  have := d.val_lt
  simp only [GyreHelped.offset, q] at this ⊢
  split_ifs <;> omega
/-- The test and the high bits read `D` modulo 1024 alone. -/
theorem passes_mod {d D : Vec 6 Fq} (h : ∀ k, (d k).val = (D k).val % 1024) (t c v) : Passes d t c v ↔ Passes D t c v := by
  have e (k) : GyreHelped.offset (d k) = GyreHelped.offset (D k) := by rw [offset_eq, offset_eq, h, Nat.mod_mod]
  simp only [Passes, e]
theorem highOfPacked_mod {d D : Vec 6 Fq} (h : ∀ k, (d k).val = (D k).val % 1024) : Layer.highOfPacked d = Layer.highOfPacked D := by
  funext y k
  rw [Layer.highOfPacked, Layer.highOfPacked, h, ← ZMod.natCast_mod (_ % 1024), ← ZMod.natCast_mod (D k).val,
    Nat.mod_mod_of_dvd _ (by decide)]

/-! ## The test -/
theorem wide_u (a : U32) : Std.lift (UScalar.hcast .I64 a) ⦃ y => y.val = a.val ⦄ := UScalar.hcast_inBounds_spec _ a (by scalar_tac)
theorem wide_i (a : I32) : Std.lift (IScalar.cast .I64 a) ⦃ y => y.val = a.val ⦄ := IScalar.cast_inBounds_spec _ a (by scalar_tac)
theorem narrow (a : I64) (h : -2 ^ 31 ≤ a.val ∧ a.val < 2 ^ 31) : Std.lift (IScalar.cast .I32 a) ⦃ y => y.val = a.val ⦄ :=
  IScalar.cast_inBounds_spec _ a (by scalar_tac)
theorem offset_spec (a : U32) : public_test.offset a ⦃ r => r.val = if 513 < a.val then (a.val : ℤ) - 1025 else a.val - 1 ⦄ := by
  unfold public_test.offset
  refine ite_spec (fun c => ?_) fun c => ?_ <;> step with wide_u a as ⟨x, hx⟩ <;> step as ⟨y, hy⟩ <;> split_ifs <;> scalar_tac
theorem well_formed_spec (d w1 psi psi' : Slice U32) (e : Slice I32) : public_test.well_formed d w1 psi psi' e ⦃ b => b = true ↔
    (d.val.length = 1536 ∧ w1.val.length = 1536 ∧ psi.val.length = 1280 ∧ psi'.val.length = 1536 ∧ e.val.length = 1536) ∧
    (∀ j < 1536, d.val[j]!.val < 1024 ∧ w1.val[j]!.val < 16 ∧ psi'.val[j]!.val < q ∧ |e.val[j]!.val| < 261888) ∧
    ∀ j < 1280, psi.val[j]!.val < q ⦄ := by
  have n1 : public_test.N1.val = 1280 := by simp [public_test.N1]
  have n2 : public_test.N2.val = 1536 := by simp [public_test.N2]
  have g2 : public_test.GAMMA2.val = 261888 := by simp [public_test.GAMMA2]
  have hq := Mldsa.Q_val
  unfold public_test.well_formed
  refine spec_bind (Pₘ := fun b => b = true ↔ (d.val.length = 1536 ∧ w1.val.length = 1536 ∧ psi.val.length = 1280 ∧
    psi'.val.length = 1536 ∧ e.val.length = 1536)) ?_ fun b hb => ?_
  · iterate 4 refine ite_spec (fun _ => ?_) fun _ => (spec_ok _).2 ⟨nofun, fun _ => by scalar_tac⟩
    exact (spec_ok _).2 (decide_eq_true_iff.trans ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩)
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨nofun, fun h => absurd (hb.2 h.1) c⟩
  have hl := hb.1 c
  obtain ⟨l1, l2, l3, l4, l5⟩ := hb.1 c
  unfold public_test.well_formed_loop0 public_test.well_formed_loop1
  refine spec_bind (all_loop _ (fun j => d.val[j]!.val < 1024 ∧ w1.val[j]!.val < 16 ∧ psi'.val[j]!.val < q ∧
    |e.val[j]!.val| < 261888) _ _ _ (by simp) ?_ ?_) fun b1 h1 => spec_mono (all_loop _ (fun j => psi.val[j]!.val < q) _ _ _
      (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' x _ hj en
    simp only [public_test.well_formed_loop0.body, en, bind_tc_ok, q, abs_lt]
    step with read_slice d j (by omega) as ⟨a1, h1⟩
    rw [← h1]
    refine ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ => ?_
    step with read_slice w1 j (by omega) as ⟨a2, h2⟩
    rw [← h2]
    refine ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ => ?_
    step with read_slice psi' j (by omega) as ⟨a3, h3⟩
    rw [← h3]
    refine ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ => ?_
    step with read_slice e j (by omega) as ⟨a4, h4⟩
    step with narrow public_test.GAMMA2 (by omega) as ⟨a5, h5⟩
    step as ⟨a6, h6⟩
    refine ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by rw [← h4] at *; scalar_tac⟩) fun _ => ?_
    step with read_slice e j (by omega) as ⟨a7, h7⟩
    step with narrow public_test.GAMMA2 (by omega) as ⟨a8, h8⟩
    rw [← h4] at h7 ⊢
    exact ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ =>
      (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
  · intro it it' x e
    simp [public_test.well_formed_loop0.body, e]
  · intro j it it' x _ hj en
    simp only [public_test.well_formed_loop1.body, en, bind_tc_ok, q]
    step with read_slice psi j (by omega) as ⟨a1, h1⟩
    rw [← h1]
    exact ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ =>
      (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
  · intro it it' x e
    simp [public_test.well_formed_loop1.body, e]
  · rw [hr, h1, n1, n2, and_iff_right hl]
    simp

/-- The three clauses on `ψ'` at one place, on numbers. -/
def T1 (d p : ℕ) : Prop := (if 513 < d then (d : ℤ) - 1025 else d - 1) + 16 * 196 ≤ p ∧
  (p : ℤ) < (if 513 < d then (d : ℤ) - 1025 else d - 1) + q - 16 * 196
def T2 (p w : ℕ) : Prop := -261683 ≤ (((p + w) / 16 : ℕ) : ℤ) - 261888 ∧ (((p + w) / 16 : ℕ) : ℤ) - 261888 ≤ 261682
def T3 (p w : ℕ) (e : ℤ) : Prop :=
  261888 < (((p + w) / 16 : ℕ) : ℤ) - 261888 + 9 + e ∨ (((p + w) / 16 : ℕ) : ℤ) - 261888 - 8 + e ≤ -261888
set_option maxHeartbeats 1000000 in
theorem clauses_spec (d w1 psi psi' : Slice U32) (e : Slice I32) (l1 : d.val.length = 1536) (l2 : w1.val.length = 1536)
    (l3 : psi.val.length = 1280) (l4 : psi'.val.length = 1536) (l5 : e.val.length = 1536) :
    public_test.clauses d w1 psi psi' e ⦃ c => ∃ t1 t2 t3 t4, c.val = [t1, t2, t3, t4] ∧
      (t1 = true ↔ ∀ j < 1536, T1 d.val[j]!.val psi'.val[j]!.val) ∧ (t2 = true ↔ ∀ j < 1536, T2 psi'.val[j]!.val w1.val[j]!.val) ∧
      (t3 = true ↔ #{j ∈ range 1536 | T3 psi'.val[j]!.val w1.val[j]!.val e.val[j]!.val} ≤ 55) ∧
      (t4 = true ↔ ∀ j < 1280, 8 * 196 ≤ psi.val[j]!.val ∧ psi.val[j]!.val < q - 8 * 196) ⦄ := by
  have n1 : public_test.N1.val = 1280 := by simp [public_test.N1]
  have n2 : public_test.N2.val = 1536 := by simp [public_test.N2]
  have g2 : public_test.GAMMA2.val = 261888 := by simp [public_test.GAMMA2]
  have be : public_test.BETA.val = 196 := by simp [public_test.BETA]
  have ml : public_test.M2_LOW.val = -9 := by simp [public_test.M2_LOW]
  have mh : public_test.M2_HIGH.val = 8 := by simp [public_test.M2_HIGH]
  have om : public_test.OMEGA.val = 55 := by simp [public_test.OMEGA]
  have lo : public_test.LOW ⦃ r => r.val = 261691 ⦄ := by
    unfold public_test.LOW
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    omega
  unfold public_test.clauses
  step with wide_u as ⟨Q, hQ⟩
  rw [Mldsa.Q_val] at hQ
  have a1 : public_test.clauses_loop0 ⟨0#usize, public_test.N2⟩ d w1 psi' e Q true true 0#u32 ⦃ r =>
      (r.1 = true ↔ ∀ j < 1536, T1 d.val[j]!.val psi'.val[j]!.val) ∧ (r.2.1 = true ↔ ∀ j < 1536, T2 psi'.val[j]!.val w1.val[j]!.val) ∧
      r.2.2.val = #{j ∈ range 1536 | T3 psi'.val[j]!.val w1.val[j]!.val e.val[j]!.val} ⦄ := by
    unfold public_test.clauses_loop0
    refine index_loop _ (fun n (r : Bool × Bool × U32) => (r.1 = true ↔ ∀ j < n, T1 d.val[j]!.val psi'.val[j]!.val) ∧
      (r.2.1 = true ↔ ∀ j < n, T2 psi'.val[j]!.val w1.val[j]!.val) ∧
      r.2.2.val = #{j ∈ range n | T3 psi'.val[j]!.val w1.val[j]!.val e.val[j]!.val}) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' ⟨t1, t2, n⟩ hj en ⟨i1, i2, i3⟩
      dsimp only at i1 i2 i3
      have hn : n.val ≤ j.val := i3 ▸ (card_filter_le _ _).trans (card_range _).le
      simp only [public_test.clauses_loop0.body, en, bind_tc_ok, Nat.forall_lt_succ_right, ← i1, ← i2, range_add_one, filter_insert]
      step with read_slice d j (by omega) as ⟨x, hx⟩
      step with offset_spec as ⟨o, ho⟩
      step with read_slice psi' j (by omega) as ⟨y, hy⟩
      step with wide_u as ⟨p, hp⟩
      rw [← hx, ← hy]
      have bo : -1025 ≤ o.val ∧ o.val < 2 ^ 32 := by rw [ho]; split_ifs <;> scalar_tac
      have bp : 0 ≤ p.val ∧ p.val < 2 ^ 32 := by scalar_tac
      step as ⟨u2, h2⟩
      step as ⟨u3, h3⟩
      refine spec_bind (Pₘ := fun r => r.2 = it' ∧ (r.1 = true ↔ t1 = true ∧ T1 x.val y.val)) ?_ ?_
      · rw [T1, ← ho, ← hp, q]
        refine ite_spec (fun _ => (spec_ok _).2 ⟨rfl, nofun, fun _ => by scalar_tac⟩) fun _ => ?_
        step as ⟨u4, h4⟩
        step as ⟨u5, h5⟩
        step as ⟨u6, h6⟩
        split <;> simp only [bind_tc_ok, spec_ok, true_and]
        · exact ⟨nofun, fun _ => by scalar_tac⟩
        · exact ⟨fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
      rintro ⟨t1', _⟩ ⟨rfl, g1⟩
      step with read_slice w1 j (by omega) as ⟨w, hw⟩
      step with wide_u as ⟨u5, h5⟩
      rw [← hw]
      have bw : 0 ≤ u5.val ∧ u5.val < 2 ^ 32 := by scalar_tac
      step as ⟨u6, h6⟩
      step as ⟨u7, h7⟩
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h7
      step as ⟨v, hv⟩
      have ev : v.val = (((y.val + w.val) / 16 : ℕ) : ℤ) - 261888 := by omega
      step as ⟨u8, h8⟩
      step with lo as ⟨u9, h9⟩
      step as ⟨u10, h10⟩
      refine spec_bind (Pₘ := fun r => r = true ↔ t2 = true ∧ T2 y.val w.val) ?_ fun t2' g2 => ?_
      · rw [T2, ← ev]
        refine ite_spec (fun _ => (spec_ok _).2 ⟨nofun, fun _ => by scalar_tac⟩) fun _ => ?_
        step as ⟨u11, h11⟩
        step with lo as ⟨u12, h12⟩
        exact ite_spec (fun _ => (spec_ok _).2 ⟨nofun, fun _ => by scalar_tac⟩) fun _ =>
          (spec_ok _).2 ⟨fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
      step with read_slice e j (by omega) as ⟨z, hz⟩
      step with wide_i as ⟨t0, h0⟩
      rw [← hz, T3, ← ev]
      have bz : -2 ^ 31 ≤ t0.val ∧ t0.val < 2 ^ 31 := by scalar_tac
      have nm : j.val ∉ {j ∈ range j.val | T3 psi'.val[j]!.val w1.val[j]!.val e.val[j]!.val} :=
        fun h => lt_irrefl _ (mem_range.1 (mem_filter.1 h).1)
      step as ⟨u12, h12⟩
      step as ⟨u13, h13⟩
      refine ite_spec (fun c => ?_) fun c => ?_
      · step as ⟨k, hk⟩
        exact ⟨_, rfl, g1, g2, by rw [if_pos (.inl (by scalar_tac)), card_insert_of_notMem nm, hk, i3]⟩
      step as ⟨u14, h14⟩
      step as ⟨u15, h15⟩
      step as ⟨u16, h16⟩
      refine ite_spec (fun c => ?_) fun c => ?_
      · step as ⟨k, hk⟩
        exact ⟨_, rfl, g1, g2, by rw [if_pos (.inr (by scalar_tac)), card_insert_of_notMem nm, hk, i3]⟩
      · exact (spec_ok _).2 ⟨_, rfl, g1, g2, by rw [if_neg (by scalar_tac), i3]⟩
    · rintro it it' ⟨t1, t2, n⟩ en h
      simp only [public_test.clauses_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, n2 ▸ h⟩
  step with a1 as ⟨t1, t2, n, g1, g2', g3⟩
  unfold public_test.clauses_loop1
  refine spec_bind (all_loop _ (fun j => 8 * 196 ≤ psi.val[j]!.val ∧ psi.val[j]!.val < q - 8 * 196) _ _ _ (by simp) ?_ ?_)
    fun t4 g4 => (spec_ok _).2 ⟨t1, t2, _, t4, rfl, g1, g2', ?_, ?_⟩
  · intro j it it' x _ hj en
    simp only [public_test.clauses_loop1.body, en, bind_tc_ok, q]
    step with read_slice psi j (by omega) as ⟨y, hy⟩
    step with wide_u as ⟨p, hp⟩
    rw [← hy]
    step as ⟨u2, h2⟩
    refine ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ => ?_
    step as ⟨u3, h3⟩
    step as ⟨u4, h4⟩
    exact ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ =>
      (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
  · intro it it' x e
    simp [public_test.clauses_loop1.body, e]
  · rw [decide_eq_true_iff, ← g3]; scalar_tac
  · rw [g4, n1]; simp
end Refine.GyreHelped
