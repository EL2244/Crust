import Refine.SeedEngine.Proof.Link.Factors
import Refine.SeedEngine.Proof.Fq
/-! # Inner products modulo q or p, and the cells of the gap -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open ControlFlow

theorem q_val : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q]
/-- M is one of the two moduli, and zero in the ring R. -/
structure Modulo (M : U32) (R : Type) [CommRing R] : Prop where
  pos : 0 < M.val
  small : M.val ≤ 8380417
  zero : ((M.val : ℕ) : R) = 0
  reduce : ∀ x : U64, x.val < 2 ^ 52 → link.modulo M x ⦃ r => r.val = x.val % M.val ⦄
theorem modulo_q : Modulo mldsa.ring.Q Fq := by
  refine ⟨by rw [q_val]; decide, by rw [q_val], by rw [q_val]; exact ZMod.natCast_self _, fun x h => ?_⟩
  unfold link.modulo
  rw [if_pos rfl, q_val]
  exact Refine.Mldsa.reduce_spec x h
theorem modulo_p : Modulo fp.MOD Fs := by
  have e : fp.MOD.val = 1021 := by simp [fp.MOD]
  refine ⟨by rw [e]; decide, by rw [e]; decide, by rw [e]; exact ZMod.natCast_self _, fun x _ => ?_⟩
  unfold link.modulo
  rw [if_neg (fun c => by have := congrArg UScalar.val c; rw [e, q_val] at this; exact absurd this (by decide)), e]
  exact fp.reduce_word_spec x
variable {R : Type} [CommRing R] {M : U32}
/-- The word a is under M and stands for y. -/
def In (M : U32) (a : U32) (y : R) : Prop := a.val < M.val ∧ (a.val : R) = y
/-- All words are under M, and their images in R. -/
def Under (M : U32) (l : List U32) : Prop := ∀ z ∈ l, z.val < M.val
def images (R : Type) [CommRing R] (l : List U32) : List R := (nats l).map (↑)
theorem modulo_spec (hM : Modulo M R) (x : U64) (h : x.val < 2 ^ 52) : link.modulo M x ⦃ r => In M r (x.val : R) ⦄ := by
  refine spec_mono (hM.reduce x h) fun r e => ⟨e ▸ Nat.mod_lt _ hM.pos, ?_⟩
  conv_rhs => rw [← Nat.mod_add_div x.val M.val]
  rw [e, Nat.cast_add, Nat.cast_mul, hM.zero, zero_mul, add_zero]

/-- The first k products. -/
def firstProducts (R : Type) [CommRing R] (a b : List U32) (k : ℕ) : R := ∑ i ∈ range k, ((a[i]!).val : R) * (b[i]!).val

theorem run_spec (hM : Modulo M R) (a b : Slice U32) (first stop : Usize) (sum : U64) (ra : Under M a.val) (rb : Under M b.val)
    (hl : a.val.length = b.val.length)
    (h1 : first.val ≤ stop.val) (h2 : stop.val ≤ a.val.length) (h3 : stop.val ≤ first.val + 56) (hs : sum.val < M.val)
    (e : (sum.val : R) = firstProducts R a.val b.val first.val) :
    link.inner_loop0_loop0 ⟨first, stop⟩ a b sum ⦃ r => r.val < 2 ^ 52 ∧ (r.val : R) = firstProducts R a.val b.val stop.val ⦄ := by
  unfold link.inner_loop0_loop0
  refine index_loop _ (fun k (s : U64) => first.val ≤ k ∧ s.val ≤ 2 ^ 23 + (k - first.val) * 2 ^ 46 ∧ (s.val : R) = firstProducts R a.val b.val k)
    _ _ _ _ h1 ⟨le_rfl, by have := hM.small; omega, e⟩ ?_ ?_
  · rintro i it it' s hi e ⟨u1, u2, u3⟩
    simp only [link.inner_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨x', hx'⟩
    step as ⟨y, hy⟩
    step as ⟨y', hy'⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    have ex : x'.val = (a.val[i.val]!).val := by rw [hx', U32.cast_U64_val_eq, hx, getElem!_pos]
    have ey : y'.val = (b.val[i.val]!).val := by rw [hy', U32.cast_U64_val_eq, hy, getElem!_pos]
    have lx := under_get hM.pos ra i.val
    have ly := under_get hM.pos rb i.val
    have lt : x'.val * y'.val ≤ 2 ^ 23 * 2 ^ 23 := by
      have := hM.small
      exact Nat.mul_le_mul (by omega) (by omega)
    have ez : z.val = x'.val * y'.val := by
      rw [hz, core.num.U64.wrapping_mul_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
    have ew : w.val = s.val + z.val := by
      rw [hw, core.num.U64.wrapping_add_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
    refine ⟨_, rfl, by omega, by omega, ?_⟩
    rw [ew, ez, ex, ey, firstProducts, sum_range_succ, ← firstProducts, ← u3]; push_cast; rfl
  · rintro it it' s e ⟨u1, u2, u3⟩
    simp only [link.inner_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, u3⟩

theorem inner_spec (W : Words64) (hM : Modulo M R) (a b : Slice U32) (ra : Under M a.val) (rb : Under M b.val)
    (hl : a.val.length = b.val.length) (hc : a.val.length < 2 ^ 60) : link.inner M a b ⦃ r => In M r (dot (images R a.val) (images R b.val)) ⦄ := by
  have um := umax W
  unfold link.inner
  step as ⟨n, hn⟩
  have hn : n.val = (a.val.length + 55) / 56 := by simpa using hn
  unfold link.inner_loop0
  refine index_loop _ (fun k (s : U32) => In M s (firstProducts R a.val b.val (min (56 * k) a.val.length)))
    _ _ _ _ (by simp) ⟨hM.pos, by simp [firstProducts]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨u1, u2⟩
    simp only [link.inner_loop0.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨z, hz⟩
    step as ⟨d, hd⟩
    apply spec_bind (Pₘ := fun c : Usize => c.val = min (56 * (i.val + 1)) a.val.length)
    · split
      · rw [spec_ok]; scalar_tac
      · step as ⟨c, hc⟩
        scalar_tac
    intro c ec
    have ez : z.val = s.val := by rw [hz, U32.cast_U64_val_eq]
    step with run_spec hM a b f c z ra rb hl (by omega) (by omega) (by omega) (by omega)
      (by rw [ez, hf, ← min_eq_left (show 56 * i.val ≤ a.val.length by omega), ← u2]) as ⟨w, g1, g2⟩
    step with modulo_spec hM w g1 as ⟨o, ho⟩
    exact ⟨_, rfl, by rwa [g2, ec] at ho⟩
  · rintro it it' s e h
    simp only [link.inner_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [min_eq_right (by omega)] at h
    let _ : Inhabited R := ⟨0⟩
    rw [Residue.dot_eq _ _ (n := a.val.length) (by simp [hl, images])]
    convert h using 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    simp [hi, hl ▸ hi, images, nats]

theorem dot_take {a b : List R} {n : ℕ} (h : b.length ≤ n) : dot (a.take n) b = dot a b := by
  unfold dot
  induction a generalizing b n with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      cases n with
      | zero => simp at h
      | succ n => simp [ih (b := b) (n := n) (by simpa using h)]

/-- The rows hold the residues G, by slot and sum. -/
def Cells (M : U32) (v : List (Array U32 26#usize)) (n : ℕ) (G : ℕ → ℕ → R) : Prop :=
  v.length = n ∧ ∀ s < n, ∀ t < 26, In M ((v[s]!).val[t]!) (G s t)
theorem Cells.congr {v n} {G G' : ℕ → ℕ → R} (h : Cells M v n G) (e : ∀ s < n, ∀ t < 26, G s t = G' s t) : Cells M v n G' :=
  ⟨h.1, fun s hs t ht => e s hs t ht ▸ h.2 s hs t ht⟩
theorem Cells.set {v n} {G : ℕ → ℕ → R} (h : Cells M v n G) {s : ℕ} (hs : s < v.length) (t : Usize) (ht : t.val < 26) {x a} (hx : In M x a) :
    Cells M (v.set s (v[s].set t x)) n fun s' t' => if s' = s ∧ t' = t.val then a else G s' t' := by
  refine ⟨by rw [List.length_set, h.1], fun s' hs' t' ht' => ?_⟩
  rw [Groups.get_set hs]
  by_cases c : s' = s
  · subst c
    rw [if_pos rfl, Array.set_val_eq, Groups.get_set (by simpa using ht)]
    by_cases c : t' = t.val
    · simpa [c] using hx
    · have := h.2 s' hs' t' ht'
      rw [getElem!_pos v s' hs] at this
      simpa [c] using this
  · simpa [c] using h.2 s' hs' t' ht'
theorem Cells.at {v n} {G : ℕ → ℕ → R} (h : Cells M v n G) {s : ℕ} (hs : s < v.length) {t : ℕ} (ht : t < v[s].val.length) : In M (v[s].val[t]) (G s t) := by
  have := h.2 s (h.1 ▸ hs) t (by simpa using ht)
  rwa [getElem!_pos v s hs, getElem!_pos _ t ht] at this

theorem notes_spec (hM : Modulo M R) {n} {G : ℕ → ℕ → R} (out : alloc.vec.Vec (Array U32 26#usize)) (h : Cells M out.val n G) (hn : 0 < n)
    (nu e : Slice U32) (c : Usize) (hc : c.val ≤ 20) (l1 : c.val ≤ nu.val.length) (l2 : c.val ≤ e.val.length) (r1 : Under M nu.val)
    (r2 : Under M e.val) : link.State.gap_loop0_loop0_loop0 ⟨0#usize, c⟩ out M nu e ⦃ r =>
      Cells M r.val n fun s t => G s t + if s = 0 ∧ t < c.val then ((nu.val[t]!).val + (e.val[t]!).val : R) else 0 ⦄ := by
  unfold link.State.gap_loop0_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U32 26#usize)) =>
    Cells M r.val n fun s t => G s t + if s = 0 ∧ t < k then ((nu.val[t]!).val + (e.val[t]!).val : R) else 0) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' v hi e' u
    simp only [link.State.gap_loop0_loop0_loop0.body, e', bind_tc_ok]
    have lv := u.1
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨y', hy'⟩
    step as ⟨z', hz'⟩
    step as ⟨w, hw⟩
    have hq := hM.small
    obtain ⟨x1, x2⟩ : In M x _ := by rw [hx]; subst ha; exact u.at _ _
    have y1 : y.val < M.val := r1 _ (hy ▸ List.getElem_mem _)
    have y2 : y'.val < M.val := r2 _ (hy' ▸ List.getElem_mem _)
    have ez : z.val = x.val + y.val := by
      rw [hz, core.num.U32.wrapping_add_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    have ez' : z'.val = z.val + y'.val := by
      rw [hz', core.num.U32.wrapping_add_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    have ew : w.val = x.val + y.val + y'.val := by rw [hw, U32.cast_U64_val_eq, ez', ez]
    step with modulo_spec hM w (by omega) as ⟨o, ho⟩
    step as ⟨a1, back, ha1, hb⟩
    step as ⟨a2, ha2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, ha2, ha1]
    refine (u.set _ i (by omega) ho).congr fun s hs t ht => ?_
    by_cases c : s = 0 ∧ t = i.val
    · obtain ⟨rfl, rfl⟩ := c
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by omega⟩, ew, getElem!_pos nu.val _ (by omega), getElem!_pos e.val _ (by omega), ← hy, ← hy']
      rw [if_neg (by simp), add_zero] at x2
      rw [← x2]; simp [add_assoc]
    · rw [if_neg (show ¬ (s = (0#usize : Usize).val ∧ t = i.val) from c)]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' v e' u
    simp only [link.State.gap_loop0_loop0_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, u⟩

theorem side_spec (W : Words64) (hM : Modulo M R) {n} {G : ℕ → ℕ → R} (out : alloc.vec.Vec (Array U32 26#usize)) (h : Cells M out.val n G)
    (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32))) (i place slot c : Usize) (side : Slice U32) (hi : i.val < v.val.length)
    (hc : c.val ≤ 20) (l1 : v.val[i.val].val.length = c.val) (hs : slot.val < n) (r1 : Under M side.val)
    (l2 : place.val + side.val.length < 2 ^ 60) (hv : ∀ b ∈ v.val[i.val].val, Under M b.val ∧ place.val + side.val.length ≤ b.val.length) :
    link.State.gap_loop1_loop0_loop0 ⟨0#usize, c⟩ v out M i place side slot ⦃ r => Cells M r.val n fun s t => G s t -
      if s = slot.val ∧ t < c.val then dot (((((nats3 v)[i.val]!)[t]!).drop place.val).map (↑)) (images R side.val) else 0 ⦄ := by
  have um := umax W
  unfold link.State.gap_loop1_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U32 26#usize)) => Cells M r.val n fun s t => G s t -
      if s = slot.val ∧ t < k then dot (((((nats3 v)[i.val]!)[t]!).drop place.val).map (↑)) (images R side.val) else 0)
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro t it it' o ht e' u
    simp only [link.State.gap_loop1_loop0_loop0.body, e', bind_tc_ok]
    have lv := u.1
    step as ⟨v1, hv1⟩
    subst hv1
    step as ⟨v2, hv2⟩
    obtain ⟨b1, b2⟩ := hv v2 (hv2 ▸ List.getElem_mem _)
    step as ⟨j, hj⟩
    have hj : j.val = place.val + side.val.length := by simpa using hj
    step as ⟨s, hs1, hs2⟩
    have es : s.val = (v2.val.drop place.val).take side.val.length := by rw [hs1, List.slice, hj, Nat.add_sub_cancel_left]
    have ls : s.val.length = side.val.length := by rw [es]; simp; omega
    step with inner_spec W hM s side (fun x hx => b1 x (List.mem_of_mem_drop (List.mem_of_mem_take (es ▸ hx)))) r1 ls (by omega) as ⟨y, y0⟩
    obtain ⟨y1, y2⟩ := y0
    have ey : (y.val : R) = dot (((((nats3 v)[i.val]!)[t.val]!).drop place.val).map (↑)) (images R side.val) := by
      have : ((nats3 v)[i.val]!)[t.val]! = nats v2.val := by simp [nats3, hi, hv2, show t.val < v.val[i.val].val.length by omega]
      rw [y2, this, es, images, nats, List.map_take, List.map_take, dot_take (by simp [images])]
      simp [nats, List.map_drop]
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    step as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    step as ⟨w, hw⟩
    have hq := hM.small
    obtain ⟨x1, x2⟩ : In M x _ := by rw [hx]; subst ha; exact u.at _ _
    have ez : z.val = x.val + M.val := by
      rw [hz, core.num.U32.wrapping_add_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    have ez' : z'.val = x.val + M.val - y.val := by
      rw [hz', core.num.U32.wrapping_sub_val_eq, Scalar.size_eq, ez]; show (_ + (2 ^ 32 - _)) % 2 ^ 32 = _; omega
    have ew : w.val = x.val + M.val - y.val := by rw [hw, U32.cast_U64_val_eq, ez']
    step with modulo_spec hM w (by omega) as ⟨p, hp⟩
    step as ⟨a1, back, ha1, hb⟩
    step as ⟨a2, ha2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, ha2, ha1]
    refine (u.set _ t (by omega) hp).congr fun s hs t' ht' => ?_
    by_cases c : s = slot.val ∧ t' = t.val
    · obtain ⟨rfl, rfl⟩ := c
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by omega⟩, ew, ← ey, Nat.cast_sub (by omega), Nat.cast_add, hM.zero, add_zero]
      rw [if_neg (by simp), sub_zero] at x2
      rw [← x2]
    · rw [if_neg c]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' o e' u
    simp only [link.State.gap_loop1_loop0_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, u⟩

end Refine.SeedEngine.Batch.Proof.Link
