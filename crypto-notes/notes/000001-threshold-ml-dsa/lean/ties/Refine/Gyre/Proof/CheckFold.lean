import Refine.Gyre.Proof.CheckSums
import Gyre.Engine.Proof.Run
/-! # One fold by 16 -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Finset
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

/-- The state holds a claim of `M` terms. Before the first fold the vectors are `C s • f` and `g`, in blocks of 16. -/
structure Now (c : check.Check) (M : ℕ) (w X Y : ℕ → Engine.Ext Fq) (Z : Engine.Ext Fq) : Prop where
  (inner : Row c.inner.val 16 w) (z : ExtIs c.z Z) (x0 : ∀ i, M ≤ i → X i = 0) (y0 : ∀ i, M ≤ i → Y i = 0) (small : M ≤ 2 ^ 24)
  shape : match c.claims with
    | none => Row c.x.val M X ∧ Row c.y.val M Y
    | some cl => ∃ C f g, Row c.x.val ((M + 15) / 16) C ∧ Has cl.x.val (16 * ((M + 15) / 16)) f ∧ Has cl.y.val (16 * ((M + 15) / 16)) g ∧
      X = (fun s => (C (s / 16)).act (.of (f s))) ∧ Y = fun s => .of (g s)
variable {c : check.Check} {M : ℕ} {w X Y : ℕ → Engine.Ext Fq} {Z : Engine.Ext Fq} {τ : ℕ → Fq} {fresh : Slice U32}

theorem block (C : ℕ → Engine.Ext Fq) (f : ℕ → Fq) (r) (s : ℕ) :
    at16 (fun s => (C (s / 16)).act (.of (f s))) r s = interpolate 16 (fun j => (C s).act (.of (f (16 * s + j)))) r := by
  unfold at16 interpolate
  refine Finset.sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  beta_reduce
  rw [show (j + 16 * s) / 16 = s by omega, Nat.add_comm j]
theorem flat_get (F : ℕ → Engine.Ext Fq) (n : ℕ) : (List.range n).flatMap (fun u => List.ofFn (F u)) =
    (List.range (16 * n)).map fun i => nth (F (i / 16)) (i % 16) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have hi : i < 16 := by simpa using h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_ofFn, List.getElem_map, List.getElem_range,
      Function.comp, show (16 * n + i) / 16 = n by omega, show (16 * n + i) % 16 = i by omega, nth, dif_pos hi]

theorem ask_now [gyre.Ext] (h : Now c M w X Y Z) (hf : Reads fresh.val 2944 τ) (a : Usize) (ha : a.val + 480 ≤ 2944) :
    check.Check.ask c fresh a ⦃ r => Holds r.val ((List.range 30).flatMap fun u =>
      List.ofFn (hAt ((M + 15) / 16) X Y (u + 1) - Engine.Ext.read τ (a.val + 16 * u))) ⦄ := by
  unfold check.Check.ask check.Check.ask_loop
  have := h.small
  have := hf.1
  refine spec_bind (Pₘ := fun r => Row r.val 30 fun u => hAt ((M + 15) / 16) X Y (u + 1)) ?_ fun s hs => ?_
  · have sh := h.shape
    split
    · rename_i e
      rw [e] at sh
      exact later_sums_spec (by simpa using sh.1) (by simpa using sh.2) h.x0 h.y0 (by omega)
    · rename_i cl e
      rw [e] at sh
      obtain ⟨C, f, g, h1, h2, h3, rfl, rfl⟩ := sh
      refine spec_mono (first_sums_spec (by simpa using h1) h2 h3 (by omega)) fun r hr => hr.congr fun u _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [block, interpolate_scaled, at16]
      simp only [Nat.add_comm _ (16 * s)]
      rw [interpolate_of (fun j => g (16 * s + j))]
      apply Engine.Ext.ev_injective
      simp; ring
  step as ⟨o, ho⟩
  rw [flat_get]
  have e480 : check.FOLD_VALUES.val = 480 := by unfold check.FOLD_VALUES; rfl
  refine index_loop _ (fun k (o : field.Shares) => Has o.val k fun i =>
    nth (hAt ((M + 15) / 16) X Y (i / 16 + 1) - Engine.Ext.read τ (a.val + 16 * (i / 16))) (i % 16)) _ _ _ _ (by simp)
    (ho ▸ has_nil) ?_ ?_
  · rintro i it it' o hi e ho
    simp only [check.Check.ask_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨k, hk⟩
    refine spec_bind (row_array hs hu (by omega)) fun b hb => ?_
    step as ⟨x, hx⟩
    step as ⟨p, hp⟩
    have hk' : i.val % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have ix := hb.at ⟨i.val % 16, hk'⟩
    rw [← getElem!_pos b.val k.val (by scalar_tac), hk] at hx
    refine spec_bind (read_slice hf hp (by omega)) fun y hy => spec_bind (sub_is (hx ▸ ix) hy) fun d hd =>
      spec_bind (push_has ho (hd.of_eq ?_) (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
    simp only [nth, dif_pos hk', Pi.sub_apply, Engine.Ext.read, Nat.add_assoc, Nat.div_add_mod]
  · rintro it it' o e ho
    simp only [check.Check.ask_loop.body, e, bind_tc_ok]
    rw [e480] at ho
    exact (spec_ok _).2 ⟨_, rfl, holds_range.2 ho⟩

/-- The opened values with their masks, and the new claim. -/
def opened' (o : List Fq) (l : ℕ → Engine.Ext Fq) (u : ℕ) : Engine.Ext Fq := fun k => held (o.getD (16 * u + k) 0) (l u k)
def newZ (w : ℕ → Engine.Ext Fq) (Z : Engine.Ext Fq) (g : ℕ → Engine.Ext Fq) (ρ : Engine.Ext Fq) : Engine.Ext Fq :=
  interpolate 31 (fun u => if u = 0 then Z - ∑ j ∈ range 15, (w (j + 1)).act (g j) else g (u - 1)) ρ
theorem opened_eq (o : List Fq) (l : ℕ → Engine.Ext Fq) (u : ℕ) : Engine.Ext.read (o.getD · 0) (16 * u) + l u = opened' o l u :=
  funext fun k => by simp [opened', held, Engine.Ext.read]
theorem fold_sums [gyre.Ext] (h : Now c M w X Y Z) (hf : Reads fresh.val 2944 τ) (a : Usize) (ha : a.val + 480 ≤ 2944)
    {o : Slice U32} {v : List Fq} (ho : Holds o.val v) (hv : v.length = 480) {L : alloc.vec.Vec Word16} {ρ : Engine.Ext Fq}
    (hL : Row L.val 31 fun j => lagrange 31 j ρ) :
    check.Check.fold_loop0 ⟨1#usize, 31#usize⟩ c.inner o fresh a L c.z extension.ZERO ⦃ x z =>
      let g := opened' v fun u => .read τ (a.val + 16 * u)
      ExtIs x (Z - ∑ j ∈ range 15, (w (j + 1)).act (g j)) ∧ ExtIs z (∑ j ∈ range 30, (lagrange 31 (j + 1) ρ).act (g j)) ⦄ := by
  unfold check.Check.fold_loop0
  have := hf.1
  let g := opened' v fun u => .read τ (a.val + 16 * u)
  refine index_loop _ (fun k (p : Word16 × Word16) => 1 ≤ k ∧ ExtIs p.1 (Z - ∑ j ∈ range (min (k - 1) 15), (w (j + 1)).act (g j)) ∧
    ExtIs p.2 (∑ j ∈ range (k - 1), (lagrange 31 (j + 1) ρ).act (g j))) _ _ _ _ (by simp)
    ⟨by simp, by simpa using h.z, by simpa using zero_is⟩ ?_ ?_
  · rintro u it it' ⟨x, z⟩ hu e ⟨h1, hx, hz⟩
    have hu' : u.val < 31 := by simpa using hu
    obtain ⟨k, hk⟩ : ∃ k, u.val = k + 1 := ⟨u.val - 1, by omega⟩
    simp only [check.Check.fold_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (read_spec ho.reads (by omega)) fun b hb => ?_
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    refine spec_bind (read_spec hf (by omega)) fun m hm => spec_bind (plus_spec hb hm) fun y hy => ?_
    rw [show i1.val = 16 * k by omega, show i4.val = a.val + 16 * k by omega, opened_eq v (fun u => .read τ (a.val + 16 * u))] at hy
    simp only [hk, Nat.add_sub_cancel] at hx hz ⊢
    refine spec_bind (Pₘ := fun x' => ExtIs x' (Z - ∑ j ∈ range (min (k + 1) 15), (w (j + 1)).act (g j))) ?_ fun x' hx' =>
      spec_bind (row_vec hL hk (by omega)) fun l hl => spec_bind (times_spec hl hy) fun t ht => spec_bind (plus_spec hz ht)
      fun z' hz' => (spec_ok _).2 ⟨_, rfl, by omega, hx', hz'.of_eq (by rw [sum_range_succ, Engine.Ext.act_eq (lagrange 31 (k + 1) ρ)])⟩
    split
    · have : k < 15 := by scalar_tac
      refine spec_bind (row_array h.inner hk (by omega)) fun n hn => spec_bind (times_spec hn hy) fun t ht =>
        spec_mono (minus_spec hx ht) fun r hr => hr.of_eq ?_
      rw [show min k 15 = k by omega, show min (k + 1) 15 = k + 1 by omega, sum_range_succ, sub_sub, Engine.Ext.act_eq (w (k + 1))]
    · have : 15 ≤ k := by scalar_tac
      exact (spec_ok _).2 (by rwa [show min (k + 1) 15 = min k 15 by omega])
  · rintro it it' ⟨x, z⟩ e ⟨-, hx, hz⟩
    simp only [check.Check.fold_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx, hz⟩
theorem fold_first [gyre.Ext] {cl : check.Claims} {x y S : alloc.vec.Vec Word16} {m : ℕ} {C : ℕ → Engine.Ext Fq} {f g : ℕ → Fq} {ρ}
    (hx : Row x.val m C) (hy : y.val = []) (hf : Has cl.x.val (16 * m) f) (hg : Has cl.y.val (16 * m) g) (hm : m < 2 ^ 27)
    (hS : Row S.val 16 fun j => lagrange 16 j ρ) :
    check.Check.fold_loop1 ⟨0#usize, x.len⟩ cl x y S ⦃ x' y' =>
      Row x'.val m (at16 (fun s => (C (s / 16)).act (.of (f s))) ρ) ∧ Row y'.val m (at16 (fun s => .of (g s)) ρ) ⦄ := by
  unfold check.Check.fold_loop1
  have hl : x.len.val = m := hx.1
  have big := usize_big
  refine index_loop _ (fun k (p : alloc.vec.Vec Word16 × alloc.vec.Vec Word16) =>
    Row p.1.val m (fun s => if s < k then at16 (fun s => (C (s / 16)).act (.of (f s))) ρ s else C s) ∧
    Row p.2.val k (at16 (fun s => .of (g s)) ρ)) _ _ _ _ (by simp)
    ⟨hx.congr fun _ _ => by simp, hy ▸ rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro s it it' ⟨x1, y1⟩ hs e ⟨h1, h2⟩
    simp only [check.Check.fold_loop1.body, e, bind_tc_ok]
    dsimp only at h1 h2
    refine spec_bind (row_vec h1 rfl (by omega)) fun a ha => ?_
    step as ⟨p, hp⟩
    refine spec_bind (weigh_spec (by simpa using hS) (n := 16 * m) (f := f) (by simpa using hf.reads) (by omega)) fun b hb =>
      spec_bind (times_spec ha hb) fun t ht => ?_
    have := h1.1
    step as ⟨_, back, _, eb⟩
    step as ⟨p2, hp2⟩
    refine spec_bind (weigh_spec (by simpa using hS) (n := 16 * m) (f := g) (by simpa using hg.reads) (by omega)) fun d hd =>
      spec_bind (row_push h2 (hd.of_eq (Engine.Ext.ev_injective ?_)) (by omega)) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_, hy'⟩
    · simp [at16, interpolate, hp2, mul_comm, Nat.add_comm]
    · rw [eb]
      show Row (x1.set s t).val _ _
      rw [alloc.vec.Vec.set_val_eq]
      refine h1.set (ht.of_eq (Engine.Ext.ev_injective ?_)) fun i _ hi => if_congr (by omega) rfl rfl
      rw [if_neg (by omega), if_pos (by omega), block]
      simp [interpolate, hp, Finset.mul_sum, mul_comm, mul_left_comm]
  · rintro it it' ⟨x1, y1⟩ e ⟨h1, h2⟩
    simp only [check.Check.fold_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun s hs => if_pos (by omega), hl ▸ h2⟩
theorem fold_now [gyre.Ext] (h : Now c M w X Y Z) (hf : Reads fresh.val 2944 τ) (a : Usize) (ha : a.val + 480 ≤ 2944)
    {o : Slice U32} {v : List Fq} (ho : Holds o.val v) (hv : v.length = 480) {r : Word16} {ρ : Engine.Ext Fq} (hr : ExtIs r ρ) :
    check.Check.fold c o fresh a r ⦃ c' => c'.claims = none ∧ Now c' ((M + 15) / 16) (fun _ => .of 1) (at16 X ρ) (at16 Y ρ)
      (newZ w Z (opened' v fun u => .read τ (a.val + 16 * u)) ρ) ⦄ := by
  unfold check.Check.fold
  have := h.small
  refine spec_bind (weights_at_spec hr 31#usize (by simp)) fun L hL => spec_bind (fold_sums h hf a ha ho hv hL) ?_
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  refine spec_bind (row_vec hL rfl (by simp)) fun l hl => spec_bind (times_spec hl hx) fun t ht => spec_bind (plus_spec hz ht)
    fun z' hz' => spec_bind (weights_at_spec hr 16#usize (by simp)) fun S hS => ?_
  have ez : ExtIs z' (newZ w Z (opened' v fun u => .read τ (a.val + 16 * u)) ρ) := hz'.of_eq (by
    rw [newZ, interpolate, sum_range_succ' _ 30]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, Engine.Ext.act_eq]
    rfl)
  have sh := h.shape
  have wipe (y : alloc.vec.Vec Word16) := wipe_vec (inst := Array.Insts.ZeroizeZeroize 16#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) (fun _ => wipe_array (fun _ => (spec_ok _).2 trivial) _) y
  split
  · rename_i e
    rw [e] at sh
    exact spec_bind (fold_wide_spec (by simpa using sh.1) h.x0 (by omega) (by simpa using hS)) fun x' hx' =>
      spec_bind (fold_wide_spec (by simpa using sh.2) h.y0 (by omega) (by simpa using hS)) fun y' hy' =>
      spec_bind (wipe _) fun _ _ => spec_bind (wipe _) fun _ _ => spec_bind (constant_spec is_one) fun n hn =>
      (spec_ok _).2 ⟨rfl, row_replicate hn 16, ez, at16_zero h.x0 ρ, at16_zero h.y0 ρ, by omega, hx', hy'⟩
  · rename_i cl e
    rw [e] at sh
    obtain ⟨C, f, g, h1, h2, h3, eX, eY⟩ := sh
    refine spec_bind (fold_first h1 rfl h2 h3 (by omega) hS) ?_
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    exact spec_bind (constant_spec is_one) fun n hn =>
      (spec_ok _).2 ⟨rfl, row_replicate hn 16, ez, at16_zero h.x0 ρ, at16_zero h.y0 ρ, by omega, eX ▸ hx', eY ▸ hy'⟩
end Refine.Gyre
