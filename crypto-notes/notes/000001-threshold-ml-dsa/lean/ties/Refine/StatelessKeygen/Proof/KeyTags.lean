import Refine.StatelessKeygen.Proof.KeySets
/-! # Key tags -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

/-- The first n bytes of y are those of x under the stream f, and the others are those of x. -/
def Masked (x y : List U8) (f : ℕ → Fin 256) (n : ℕ) : Prop :=
  y.length = x.length ∧ ∀ i < x.length, (y[i]!).val = if i < n then (x[i]!).val ^^^ (f i).val else (x[i]!).val
theorem Masked.xor {x y f n} (h : Masked x y f n) (hn : x.length ≤ n) : bytes y = xor (bytes x) f := by
  refine List.ext_getElem (by simp [Stateless.xor, h.1]) fun i h1 h2 => Fin.ext ?_
  have hi : i < x.length := by simpa [h.1] using h1
  have := h.2 i hi
  rw [if_pos (by omega), getElem!_pos y i (h.1 ▸ hi), getElem!_pos x i hi] at this
  simp only [bytes, List.getElem_map, byte_val, this, Stateless.xor, List.getElem_zipIdx, Fin.val_ofNat, Nat.zero_add]
  exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x[i].hBounds (f i).isLt)).symm
theorem mask_block {x f} (y pad : alloc.vec.Vec U8) (a n : Usize) (h : Masked x y.val f a.val) (hn : a.val + n.val ≤ x.length)
    (lp : pad.val.length = n.val) (hp : ∀ i < n.val, (pad.val[i]!).val = (f (a.val + i)).val) :
    keygen.key.give_one_loop0_loop0 ⟨0#usize, n⟩ y a pad ⦃ r => Masked x r.val f (a.val + n.val) ⦄ := by
  have hy := y.property
  unfold keygen.key.give_one_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => Masked x r.val f (a.val + k)) _ _ _ _ (by simp) h ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have := h.1
    simp only [keygen.key.give_one_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index, lift]
    step with Nunatak.vec_read pad i (by omega) as ⟨p, ep⟩
    step as ⟨j, ej⟩
    step with Nunatak.vec_write r j (by omega) as ⟨u, back, eu, eb⟩
    refine ⟨_, rfl, by rw [eb, List.length_set, h1], fun m hm => ?_⟩
    rw [eb, Nunatak.set_at _ _ _ _ (by omega)]
    by_cases c : m = j.val
    · rw [if_pos c, if_pos (by omega), UScalar.val_xor, eu, h2 _ (by omega), if_neg (by omega), ep, hp _ hi, c, ej]
    · rw [if_neg c, h2 m hm]; simp only [show m < a.val + (i.val + 1) ↔ m < a.val + i.val by omega]
  · rintro it it' r e hI
    simp only [keygen.key.give_one_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem read_at {l : List U8} {f n i} (e : bytes l = Mldsa.read f 0 n) (hi : i < n) : (l[i]!).val = (f i).val := by
  have ll : l.length = n := by simpa [Mldsa.read] using congrArg List.length e
  have := List.getElem_of_eq e (i := i) (by simpa [ll] using hi)
  simp only [bytes, Mldsa.read, List.getElem_map, List.getElem_ofFn, Nat.zero_add] at this
  rw [getElem!_pos l i (by omega), ← this, byte_val]
theorem openGiven_eq (C : Calls) (key kd : Bytes) (P : ℕ) (x : Given) (n : ℕ) (hn : n = if x.full then 76032 else 64) :
    C.openGiven key kd P x = if x.dest = P ∧ x.src ≠ P ∧ x.about ≠ P ∧ x.src ≠ x.about ∧ x.body.length = n + 32 ∧
      C.M key "key-tags" (Calls.givenCode kd x.full x.src P x.about ++ str8 (x.body.take n)) = x.body.drop n then
    some (C.padded key (Calls.givenCode kd x.full x.src P x.about) x.full (x.body.take n)) else none := by
  subst hn; rfl
theorem open_block_eq : keygen.key.open_given_loop0_loop0 = keygen.key.give_one_loop0_loop0 := rfl

variable [Outside] {C : Calls} (law : Laws C)
include law
/-- One block of a body goes under its pad. -/
theorem pad_block {β : Type} {post : β → Prop} (pair kd) (full : Bool) (g p w : Usize) (hg : g.val < 4) (hp : p.val < 4)
    (hw : w.val < 4) (x : List U8) (n : Usize) (hn : n.val = if full then 6912 else 64)
    (hx : x.length = if full then 76032 else 64) (y : alloc.vec.Vec U8) (a poly : Usize) (ha : a.val = n.val * poly.val)
    (lt : a.val < x.length) (f) (hf : f = fun i => C.F (bytes pair.val) "key-tags"
      (Calls.givenCode (bytes kd.val) full g.val p.val w.val ++ n4 (i / n.val)) (i % n.val))
    (h : Masked x y.val f a.val) (k : alloc.vec.Vec U8 → Usize → Usize → Result β)
    (hk : ∀ (y' : alloc.vec.Vec U8) (a' poly' : Usize), Masked x y'.val f a'.val → a'.val = n.val * poly'.val → a.val < a'.val →
      k y' a' poly' ⦃ post ⦄) : (do
        let pad ← keygen.key.given_pad pair kd full g p w poly n
        let y' ← keygen.key.give_one_loop0_loop0 ⟨0#usize, n⟩ y a pad
        let a' ← a + n
        let poly' ← poly + 1#usize
        k y' a' poly') ⦃ post ⦄ := by
  have big := usize_big
  have fit : a.val + n.val ≤ x.length ∧ poly.val < 11 ∧ 0 < n.val ∧ x.length ≤ 76032 := by
    cases full <;> simp only [if_true, Bool.false_eq_true, if_false] at hn hx <;> rw [hn] at ha <;> omega
  step with given_pad_spec law pair kd full g p w poly n hg hp hw (by omega) as ⟨pad, lp, ep⟩
  step with mask_block y pad a n h fit.1 lp (fun i hi => by
    rw [read_at ep hi, hf, ha]
    simp only [Nat.mul_add_div fit.2.2.1, Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]) as ⟨y', hy⟩
  step as ⟨a', ea⟩
  step as ⟨poly', eq⟩
  exact hk y' a' poly' (ea ▸ hy) (by rw [ea, eq, ha]; ring) (by omega)
theorem give_one_spec (pair kd) (g p w : Usize) (full) (t : Slice RustTag) (hg : g.val < 4) (hp : p.val < 4) (hw : w.val < 4)
    (h : t.val.length = 2816) (lo : ∀ x ∈ t.val, Low x.val) : keygen.key.give_one pair kd g p w full t ⦃ r =>
      toGiven r = C.give (bytes pair.val) (bytes kd.val) g.val p.val w.val full (tagged t.val) ∧ (toGiven r).Fits ⦄ := by
  have big := usize_big
  unfold keygen.key.give_one keygen.key.give_one_loop0
  simp only [Stateless.vec_wipe]
  step with tag_bytes_spec t h.le lo as ⟨b, eb, lb⟩
  step as ⟨m, _⟩
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec U8 => x.val.length = (if full then 76032 else 64) ∧ bytes x.val =
    if full then tagged t.val else C.setHash (bytes kd.val) p.val w.val (tagged t.val)) ?_ ?_
  · cases full
    · simp only [Bool.false_eq_true, if_false]
      step with tags_digest_spec law kd p w b.deref hp hw (by simp; omega) as ⟨d, ed⟩
      step as ⟨s, es⟩
      step as ⟨x, ex⟩
      · simp [alloc.vec.Vec.with_capacity, es]; omega
      rw [Stateless.deref_val, eb] at ed
      exact ⟨by simp [ex, es, alloc.vec.Vec.with_capacity], by simp [ex, es, ed, alloc.vec.Vec.with_capacity]⟩
    · simp only [if_true]
      step as ⟨x, ex⟩
      · simp [alloc.vec.Vec.with_capacity]
      exact ⟨by simp [ex, lb, h, alloc.vec.Vec.with_capacity], by simp [ex, eb, alloc.vec.Vec.with_capacity]⟩
  rintro x ⟨lx, ex⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = if full then 6912 else 64) ?_ fun n hn => ?_
  · cases full
    · simpa using lx
    · exact block_len_spec true
  let f : ℕ → Fin 256 := fun i => C.F (bytes pair.val) "key-tags"
    (Calls.givenCode (bytes kd.val) full g.val p.val w.val ++ n4 (i / n.val)) (i % n.val)
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec U8 => y.val.length = x.val.length ∧ bytes y.val = xor (bytes x.val) f)
    (loop.spec_decr_nat (fun s => x.val.length - s.2.1.val) (fun s => Masked x.val s.1.val f s.2.1.val ∧
      s.2.1.val = n.val * s.2.2.val) _ _ _ ?_ ⟨⟨rfl, by simp⟩, by simp⟩) ?_
  · rintro ⟨y, a, poly⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    have l1 := h1.1
    simp only [keygen.key.give_one_loop0.body, Stateless.vec_wipe]
    refine key_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨h1.1, h1.xor (by scalar_tac)⟩
    have lt : a.val < x.val.length := by scalar_tac
    exact pad_block law pair kd full g p w hg hp hw x.val n hn lx y a poly h2 lt f rfl h1 _
      fun y' a' poly' m1 m2 m3 => (spec_ok _).2 ⟨⟨m1, m2⟩, by dsimp only; omega⟩
  rintro y ⟨ly, ey⟩
  have sz : x.val.length ≤ 76032 := by rw [lx]; split <;> omega
  step with given_code_spec kd full g p w hg hp hw as ⟨c, ec, lc⟩
  step with given_mac_spec law pair c y.deref lc (by simp; omega) as ⟨tag, et⟩
  step as ⟨s, es⟩
  step as ⟨z, ez⟩
  have ep : bytes y.val = C.padded (bytes pair.val) (Calls.givenCode (bytes kd.val) full g.val p.val w.val) full
      (if full then tagged t.val else C.setHash (bytes kd.val) p.val w.val (tagged t.val)) := by
    rw [ey, ex, Calls.padded, ← hn]
  rw [Stateless.deref_val, ec, ep] at et
  refine ⟨?_, hg, hp, hw, by simp [toGiven, ez, es]; omega⟩
  simp only [toGiven, Calls.give, ez, bytes_append, es, Array.val_to_slice, et, ep]
theorem open_given_spec (pair kd) (me : Usize) (x) (hm : me.val < 4) (hx : (toGiven x).Fits) :
    keygen.key.open_given pair kd me x ⦃ r =>
      r.map (bytes ·.val) = C.openGiven (bytes pair.val) (bytes kd.val) me.val (toGiven x) ∧
      ∀ b ∈ r, b.val.length = if x.full then 76032 else 64 ⦄ := by
  have big := usize_big
  obtain ⟨hg, -, hw, -⟩ := hx
  unfold keygen.key.open_given keygen.key.open_given_loop0
  step as ⟨want, ew⟩
  have sz : want.val ≤ 76032 := by rw [ew]; split <;> omega
  rw [openGiven_eq C _ _ _ _ want.val ew, ← ew]
  simp only [toGiven, bytes_length] at hg hw ⊢
  have no {P : Prop} [Decidable P] {z : Option Bytes} (h : ¬ P) : (ok none : Result (Option (alloc.vec.Vec U8))) ⦃ r =>
      r.map (bytes ·.val) = (if P then z else none) ∧ ∀ b ∈ r, b.val.length = want.val ⦄ := by simp [h]
  refine key_ite (fun c => no fun h => by scalar_tac) fun c1 => key_ite (fun c => no fun h => by scalar_tac) fun c2 =>
    key_ite (fun c => no fun h => by scalar_tac) fun c3 => key_ite (fun c => no fun h => by scalar_tac) fun c4 => ?_
  step as ⟨m, em⟩
  refine key_ite (fun c => no fun h => by scalar_tac) fun c5 => ?_
  have lb : x.body.val.length = want.val + 32 := by scalar_tac
  step as ⟨s, es, _⟩
  step as ⟨y, ey⟩
  have vy : y.val = x.body.val.take want.val := by rw [ey, es]; simp
  have ly : y.val.length = want.val := by rw [vy, List.length_take]; omega
  step with given_code_spec kd x.full x.from me x.about hg hm hw as ⟨c, ec, lc⟩
  step with given_mac_spec law pair c y.deref lc (by simp; omega) as ⟨tag, et⟩
  step as ⟨s2, es2⟩
  step as ⟨s3, es3, _⟩
  step as ⟨same, e⟩
  rw [es2, Array.val_to_slice, et, es3, Stateless.deref_val, ec, vy, bytes_take, bytes_drop] at e
  refine key_ite (fun z => ?_) fun z => no fun h => z (e.2 h.2.2.2.2.2)
  rw [if_pos ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, lb, e.1 z⟩]
  step with block_len_spec x.full as ⟨n, hn⟩
  let f : ℕ → Fin 256 := fun i => C.F (bytes pair.val) "key-tags"
    (Calls.givenCode (bytes kd.val) x.full x.from.val me.val x.about.val ++ n4 (i / n.val)) (i % n.val)
  refine spec_bind (Pₘ := fun u : alloc.vec.Vec U8 => u.val.length = y.val.length ∧ bytes u.val = xor (bytes y.val) f)
    (loop.spec_decr_nat (fun s => y.val.length - s.2.1.val) (fun s => Masked y.val s.1.val f s.2.1.val ∧
      s.2.1.val = n.val * s.2.2.val) _ _ _ ?_ ⟨⟨rfl, by simp⟩, by simp⟩) ?_
  · rintro ⟨u, a, poly⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [keygen.key.open_given_loop0.body, Stateless.vec_wipe, open_block_eq]
    refine key_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨h1.1, h1.xor (by scalar_tac)⟩
    have lt : a.val < y.val.length := by scalar_tac
    exact pad_block law pair kd x.full x.from me x.about hg hm hw y.val n hn (ly.trans ew) u a poly h2 lt f rfl h1 _
      fun y' a' poly' m1 m2 m3 => (spec_ok _).2 ⟨⟨m1, m2⟩, by dsimp only; omega⟩
  rintro u ⟨lu, eu⟩
  refine (spec_ok _).2 ⟨?_, fun b hb => by cases hb; omega⟩
  rw [Option.map_some, eu, vy, bytes_take, Calls.padded, ← hn]

end Refine.StatelessKeygen
