import Refine.GyreHelped.Proof.HandRequest
/-! # The public part of groups -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

theorem flatten_get {α : Type} {w : ℕ} : ∀ {L : List (List α)}, (∀ x ∈ L, x.length = w) → ∀ (i : ℕ) {j : ℕ}, j < w →
    L.flatten[w * i + j]? = L[i]?.bind (·[j]?)
  | [], _, _, _, _ => by simp
  | x :: L, h, 0, j, hj => by
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [h x List.mem_cons_self]; exact hj)]; rfl
  | x :: L, h, i + 1, j, hj => by
    rw [List.flatten_cons, List.getElem?_append_right (by rw [h x List.mem_cons_self, Nat.mul_succ]; omega), h x List.mem_cons_self,
      show w * (i + 1) + j - w = w * i + j by rw [Nat.mul_succ]; omega, flatten_get (fun y hy => h y (List.mem_cons_of_mem _ hy)) i hj]
    rfl
theorem flatMap_ofFn_get {α β : Type} {n w : ℕ} (f : Fin n → β) (g : β → List α) (h : ∀ x, (g x).length = w) (i : Fin n) {j : ℕ}
    (hj : j < w) : ((ofFn f).flatMap g)[w * i.val + j]? = (g (f i))[j]? := by
  rw [List.flatMap_def, flatten_get (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact h y) _ hj, List.getElem?_map,
    List.getElem?_ofFn, dif_pos i.2]
  rfl
theorem flatMap_length {α β : Type} {w : ℕ} (l : List β) (g : β → List α) (h : ∀ x ∈ l, (g x).length = w) :
    (l.flatMap g).length = w * l.length := by
  rw [List.flatMap_def, flatten_length fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h y hy, List.length_map]
theorem ofFn_eq_range {α : Type} {n : ℕ} {f : Fin n → α} {g : ℕ → α} (h : ∀ i : Fin n, f i = g i) : ofFn f = (List.range n).map g := by
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, h]

theorem _root_.Refine.GyreHelped.Lane.bytes_length (l : Lane) : l.bytes.length = 3073 := by
  rw [Lane.bytes, List.length_cons, flatMap_length (w := 2) _ _ fun _ _ => le_length _ _, List.length_ofFn]
theorem shownBytes_length {g k : ℕ} (x : Fin g → Fin k → Lane) : (shownBytes x).length = g * k * 3073 := by
  rw [shownBytes, flatMap_length (w := 3073 * k) _ _ fun y _ => by
    rw [flatMap_length (w := 3073) _ _ fun l _ => l.bytes_length, List.length_ofFn], List.length_ofFn]
  ring
theorem shownBytes_get {g k : ℕ} (x : Fin g → Fin k → Lane) (p : Fin g) (s : Fin k) {r : ℕ} (hr : r < 3073) :
    (shownBytes x)[(p * k + s) * 3073 + r]? = (x p s).bytes[r]? := by
  have := s.2
  rw [shownBytes, show (p.val * k + s) * 3073 + r = 3073 * k * p + (3073 * s + r) by ring,
    flatMap_ofFn_get (w := 3073 * k) _ _ (fun y => by rw [flatMap_length (w := 3073) _ _ fun l _ => l.bytes_length, List.length_ofFn]) _
      (by omega), flatMap_ofFn_get _ _ Lane.bytes_length _ hr]

/-- The flag and the values of lane `n` in a string. -/
def flagAt (y : Bytes) (n : ℕ) : ℕ := (y.getD (n * 3073) 0).val
def lowAt (y : Bytes) (n c : ℕ) : ℕ := (y.getD (n * 3073 + 1 + 2 * c) 0).val + (y.getD (n * 3073 + 2 + 2 * c) 0).val * 2 ^ 8
def LaneOk (y : Bytes) (n : ℕ) : Prop := flagAt y n ≤ 1 ∧ ∀ c < 1536, lowAt y n c < 1024

theorem _root_.Refine.GyreHelped.Lane.bytes_get (l : Lane) (c : Fin (6 * 256)) {b : ℕ} (hb : b < 2) :
    l.bytes[1 + 2 * c.val + b]? = some (.ofNat 256 ((l.2 c).val / 256 ^ b)) := by
  rw [Lane.bytes, show 1 + 2 * c.val + b = 2 * c.val + b + 1 by omega, List.getElem?_cons_succ,
    flatMap_ofFn_get _ _ (fun _ => le_length _ _) _ hb]
  simp [le, hb]
theorem flagAt_shown {g k : ℕ} (x : Fin g → Fin k → Lane) (p : Fin g) (s : Fin k) :
    flagAt (shownBytes x) (p * k + s) = if (x p s).1 then 1 else 0 := by
  have := shownBytes_get x p s (r := 0) (by omega)
  rw [flagAt, List.getD_eq_getElem?_getD, ← Nat.add_zero (_ * 3073), this, Lane.bytes]
  split_ifs <;> rfl
theorem lowAt_shown {g k : ℕ} (x : Fin g → Fin k → Lane) (p : Fin g) (s : Fin k) (c : Fin (6 * 256)) :
    lowAt (shownBytes x) (p * k + s) c = ((x p s).2 c).val := by
  have := c.2
  have := ((x p s).2 c).2
  have h0 := (shownBytes_get x p s (r := 1 + 2 * c + 0) (by omega)).trans (Lane.bytes_get _ c (by omega))
  have h1 := (shownBytes_get x p s (r := 1 + 2 * c + 1) (by omega)).trans (Lane.bytes_get _ c (by omega))
  rw [lowAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    show (p.val * k + s) * 3073 + 1 + 2 * c = (p.val * k + s) * 3073 + (1 + 2 * c + 0) by omega, h0,
    show (p.val * k + s) * 3073 + 2 + 2 * c = (p.val * k + s) * 3073 + (1 + 2 * c + 1) by omega, h1]
  simp only [Option.getD_some, Fin.val_ofNat]
  omega
theorem shownBytes_injective {g k : ℕ} : Function.Injective (shownBytes (g := g) (k := k)) := by
  intro x y h
  funext p s
  refine Prod.ext ?_ (funext fun c => Fin.ext ?_)
  · have := flagAt_shown x p s
    rw [h, flagAt_shown] at this
    revert this; cases (x p s).1 <;> cases (y p s).1 <;> simp
  · rw [← lowAt_shown, h, lowAt_shown]
theorem lane_bytes {y : Bytes} {m : ℕ} (ok : LaneOk y m) (hl : m * 3073 + 3073 ≤ y.length) {r : ℕ} (hr : r < 3073) :
    (Lane.bytes (decide (flagAt y m = 1), fun c => ⟨lowAt y m c, ok.2 c c.2⟩))[r]? = y[m * 3073 + r]? := by
  have at' (j : ℕ) (hj : j = m * 3073 + r) : y[m * 3073 + r]? = some (y.getD j 0) := by
    subst hj; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  by_cases r0 : r = 0
  · rw [at' (m * 3073) (by omega), r0, Lane.bytes, List.getElem?_cons_zero]
    have h1 := ok.1
    refine congrArg some (Fin.ext ?_)
    change _ = flagAt y m
    by_cases h3 : flagAt y m = 1
    · rw [if_pos (decide_eq_true h3), h3]; rfl
    · rw [if_neg fun k => h3 (of_decide_eq_true k)]
      show 0 = _; omega
  · obtain ⟨c, b, hb, rfl⟩ : ∃ c b, b < 2 ∧ r = 1 + 2 * c + b := ⟨(r - 1) / 2, (r - 1) % 2, by omega, by omega⟩
    rw [Lane.bytes_get _ ⟨c, by omega⟩ hb]
    have h0 := (y.getD (m * 3073 + 1 + 2 * c) 0).2
    have h1 := (y.getD (m * 3073 + 2 + 2 * c) 0).2
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · rw [at' (m * 3073 + 1 + 2 * c) (by omega)]
      refine congrArg some (Fin.ext ?_)
      simp only [Fin.val_ofNat, lowAt]
      omega
    · rw [at' (m * 3073 + 2 + 2 * c) (by omega)]
      refine congrArg some (Fin.ext ?_)
      simp only [Fin.val_ofNat, lowAt]
      omega
theorem exists_shown {g k : ℕ} {y : Bytes} (hl : y.length = g * k * 3073) (h : ∀ p < g, ∀ s < k, LaneOk y (p * k + s)) :
    ∃ x : Fin g → Fin k → Lane, shownBytes x = y := by
  refine ⟨fun p s => (flagAt y (p * k + s) = 1, fun c => ⟨lowAt y (p * k + s) c, (h p p.2 s s.2).2 c c.2⟩), ?_⟩
  refine List.ext_getElem? fun n => ?_
  by_cases hn : g * k * 3073 ≤ n
  · rw [List.getElem?_eq_none (by rw [shownBytes_length]; exact hn), List.getElem?_eq_none (by omega)]
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  have h1 : n / 3073 < g * k := by omega
  have h2 : n / 3073 / k < g := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have e0 : n / 3073 / k * k + n / 3073 % k = n / 3073 := Nat.div_add_mod' _ _
  obtain ⟨p, s, r, hr, rfl, hm⟩ : ∃ (p : Fin g) (s : Fin k) (r : ℕ), r < 3073 ∧ n = (p * k + s) * 3073 + r ∧ p * k + s < g * k :=
    ⟨⟨_, h2⟩, ⟨_, Nat.mod_lt (n / 3073) hk⟩, n % 3073, by omega, by simp only [e0]; omega, by simp only [e0]; omega⟩
  rw [shownBytes_get _ p s hr]
  exact lane_bytes (h p p.2 s s.2) (by omega) hr

/-- The value `x` holds the public part `lane`. -/
def IsShown {g k : ℕ} (x : hand_off.Shown) (lane : Fin g → Fin k → Lane) : Prop :=
  x.d_low.val.map (·.val.map fun v => nats v.val) = (ofFn fun p => ofFn fun s => ofFn fun c => ((lane p s).2 c).val) ∧
    x.void.val.map (·.val) = ofFn fun p => ofFn fun s => (lane p s).1

theorem bytes_getD (b : List U8) (i : ℕ) : ((bytes b).getD i 0).val = b[i]!.val := by
  rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, bytes, List.getElem?_map]
  cases b[i]? <;> rfl

theorem lows_spec (b : Slice U8) (o : Bool) (a : Usize) (n : ℕ) (ha : a.val = n * 3073) (h : a.val + 3073 ≤ b.val.length) :
    hand_off.read_shown_loop0_loop0_loop0 ⟨0#usize, key.N2⟩ b o a (alloc.vec.Vec.with_capacity U32 key.N2) ⦃ o' v =>
      (o' = true ↔ o = true ∧ ∀ c < 1536, lowAt (bytes b.val) n c < 1024) ∧
        nats v.val = (List.range 1536).map (lowAt (bytes b.val) n) ⦄ := by
  unfold hand_off.read_shown_loop0_loop0_loop0
  have hN := N2_val
  have hb : b.val.length ≤ Usize.max := by scalar_tac
  refine index_loop _ (fun k (z : Bool × alloc.vec.Vec U32) => (z.1 = true ↔ o = true ∧ ∀ c < k, lowAt (bytes b.val) n c < 1024) ∧
    nats z.2.val = (List.range k).map (lowAt (bytes b.val) n)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨o1, v⟩ hi e ⟨h1, h2⟩
    have lv : v.val.length = i.val := by simpa using congrArg List.length h2
    simp only [hand_off.read_shown_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with slice_at b i2 (by omega) as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step with slice_at b i7 (by omega) as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨x, ex⟩
    have hx : x.val = lowAt (bytes b.val) n i.val := by
      have b3 : i3.val < 256 := by scalar_tac
      have b8 : i8.val < 256 := by scalar_tac
      have v4 : i4.val = i3.val := by rw [e4]; simp
      have v9 : i9.val = i8.val := by rw [e9]; simp
      rw [lowAt, bytes_getD, bytes_getD, show n * 3073 + 1 + 2 * i.val = i2.val by omega,
        show n * 3073 + 2 + 2 * i.val = i7.val by omega, ← e3, ← e8, ← v4, ex]
      refine Scalar.or_high (by omega) ?_
      rw [e10, v9, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
    refine spec_bind (Pₘ := fun y => y = true ↔ o1 = true ∧ x.val < 1024) (by split <;> simp <;> scalar_tac) ?_
    intro o2 ho2
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only at h1 ⊢
      rw [ho2, h1, hx, Nat.forall_lt_succ_right, and_assoc]
    · simp only at h2 ⊢
      rw [hv', nats_append, h2, List.range_succ, List.map_append, List.map_singleton, ← hx]; rfl
  · rintro it it' ⟨o1, v⟩ e h
    simp only [hand_off.read_shown_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hN ▸ h⟩

theorem lanes_spec (k g : Usize) (b : Slice U8) (o : Bool) (h : (g.val * k.val + k.val) * 3073 ≤ b.val.length) :
    hand_off.read_shown_loop0_loop0 ⟨0#usize, k⟩ k b o g (alloc.vec.Vec.with_capacity _ k) (alloc.vec.Vec.with_capacity _ k) ⦃ o' u v =>
      (o' = true ↔ o = true ∧ ∀ s < k.val, LaneOk (bytes b.val) (g.val * k.val + s)) ∧
        (u.val.map fun x => nats x.val) = (List.range k.val).map (fun s => (List.range 1536).map (lowAt (bytes b.val) (g.val * k.val + s))) ∧
        v.val = (List.range k.val).map fun s => decide (flagAt (bytes b.val) (g.val * k.val + s) = 1) ⦄ := by
  unfold hand_off.read_shown_loop0_loop0
  have hb : b.val.length ≤ Usize.max := by scalar_tac
  refine index_loop _ (fun j (z : Bool × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec Bool) =>
    (z.1 = true ↔ o = true ∧ ∀ s < j, LaneOk (bytes b.val) (g.val * k.val + s)) ∧
    (z.2.1.val.map fun x => nats x.val) = (List.range j).map (fun s => (List.range 1536).map (lowAt (bytes b.val) (g.val * k.val + s))) ∧
    z.2.2.val = (List.range j).map fun s => decide (flagAt (bytes b.val) (g.val * k.val + s) = 1)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o1, u, v⟩ hi e ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have lu : u.val.length = i.val := by simpa using congrArg List.length h2
    have lv : v.val.length = i.val := by simpa using congrArg List.length h3
    simp only [hand_off.read_shown_loop0_loop0.body, e, bind_tc_ok]
    generalize hm : g.val * k.val = m at *
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨a, ea⟩
    have ha : a.val = (m + i.val) * 3073 := by rw [ea, e1, e0, e2, hm]
    step with slice_at b a (by omega) as ⟨i3, e3⟩
    have fl : i3.val = flagAt (bytes b.val) (m + i.val) := by rw [flagAt, bytes_getD, ← ha, e3]
    refine spec_bind (Pₘ := fun y => y = true ↔ o1 = true ∧ i3.val ≤ 1) (by split <;> simp <;> scalar_tac) ?_
    intro o2 ho2
    step with slice_at b a (by omega) as ⟨i4, e4⟩
    step as ⟨v', hv'⟩
    step with lows_spec b o2 a (m + i.val) ha (by omega) as ⟨o3, w, ho3, hw⟩
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only
      rw [ho3, ho2, h1, fl, Nat.forall_lt_succ_right (n := i.val)]
      simp only [and_assoc]; rfl
    · simp only
      rw [hu', List.map_append, h2, List.range_succ (n := i.val), List.map_append, List.map_singleton, List.map_singleton, hw]
    · simp only
      rw [hv', h3, List.range_succ, List.map_append, List.map_singleton, ← fl, e4, ← e3]
      simp [nums]
  · rintro it it' ⟨o1, u, v⟩ e h
    simp only [hand_off.read_shown_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem read_shown_spec [Wide] {g k : ℕ} (lanes groups : Usize) (b : Slice U8) (hk : lanes.val = k) (hg : groups.val = g) (k1 : k ≤ 1024)
    (g1 : g ≤ 1024) : hand_off.read_shown lanes groups b ⦃ r =>
      Gives IsShown r ((read (shownBytes (g := g) (k := k)) (bytes b.val)).elim (.error .Malformed) .ok) ⦄ := by
  subst hk hg
  unfold hand_off.read_shown
  have hU := usize_max
  have : groups.val * lanes.val ≤ 1024 * 1024 := Nat.mul_le_mul g1 k1
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  split
  · rw [read_none fun x e => by have := shownBytes_length x; rw [e, bytes_length] at this; scalar_tac]
    rw [spec_ok]; rfl
  have hl : b.val.length = groups.val * lanes.val * 3073 := by scalar_tac
  let y := bytes b.val
  refine spec_bind (Pₘ := fun z => (z.1 = true ↔ ∀ p < groups.val, ∀ s < lanes.val, LaneOk y (p * lanes.val + s)) ∧
    z.2.1.val.map (·.val.map fun v => nats v.val) = (List.range groups.val).map (fun p => (List.range lanes.val).map fun s =>
      (List.range 1536).map (lowAt y (p * lanes.val + s))) ∧
    z.2.2.val.map (·.val) = (List.range groups.val).map fun p => (List.range lanes.val).map fun s =>
      decide (flagAt y (p * lanes.val + s) = 1)) ?_ ?_
  · unfold hand_off.read_shown_loop0
    refine index_loop _ (fun j (z : Bool × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32)) × alloc.vec.Vec (alloc.vec.Vec Bool)) =>
      (z.1 = true ↔ ∀ p < j, ∀ s < lanes.val, LaneOk y (p * lanes.val + s)) ∧
      z.2.1.val.map (·.val.map fun v => nats v.val) = (List.range j).map (fun p => (List.range lanes.val).map fun s =>
        (List.range 1536).map (lowAt y (p * lanes.val + s))) ∧
      z.2.2.val.map (·.val) = (List.range j).map fun p => (List.range lanes.val).map fun s =>
        decide (flagAt y (p * lanes.val + s) = 1)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨o1, u, v⟩ hi e ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      have lu : u.val.length = i.val := by simpa using congrArg List.length h2
      have lv : v.val.length = i.val := by simpa using congrArg List.length h3
      simp only [hand_off.read_shown_loop0.body, e, bind_tc_ok]
      step with lanes_spec lanes i b o1 (by
        rw [hl, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)) as ⟨o2, u1, v1, k1, k2, k3⟩
      step as ⟨u', hu'⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp only
        rw [k1, h1, Nat.forall_lt_succ_right]
      · simp only
        rw [hu', List.map_append, h2, List.range_succ (n := i.val), List.map_append, List.map_singleton, List.map_singleton, k2]
      · simp only
        rw [hv', List.map_append, h3, List.range_succ (n := i.val), List.map_append, List.map_singleton, List.map_singleton, k3]
    · rintro it it' ⟨o1, u, v⟩ e h
      simp only [hand_off.read_shown_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  rintro ⟨o, u, v⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  show (if o = true then _ else _) ⦃ _ ⦄
  split
  · obtain ⟨x, hx⟩ := exists_shown (by rw [bytes_length, hl]) (h1.1 ‹_›)
    rw [show bytes b.val = shownBytes x from hx.symm, read_enc fun z e => shownBytes_injective e, spec_ok]
    refine ⟨h2.trans (ofFn_eq_range fun p => ofFn_eq_range fun s => ?_).symm,
      h3.trans (ofFn_eq_range fun p => ofFn_eq_range fun s => ?_).symm⟩
    · rw [← hx, show 1536 = 6 * 256 from rfl]
      exact ofFn_eq_range fun c => (lowAt_shown x p s c).symm
    · rw [← hx, flagAt_shown]; cases (x p s).1 <;> rfl
  · rw [read_none fun x e => ‹¬ _› (h1.2 fun p hp s hs => ?_), spec_ok]
    · rfl
    · have e : y = shownBytes x := e.symm
      rw [e]
      refine ⟨by rw [flagAt_shown x ⟨p, hp⟩ ⟨s, hs⟩]; split_ifs <;> omega, fun c hc => ?_⟩
      rw [lowAt_shown x ⟨p, hp⟩ ⟨s, hs⟩ ⟨c, hc⟩]; exact Fin.is_lt _
end Refine.GyreHelped.Hand
