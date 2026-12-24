import Refine.Gyre.Proof.Roots
import Refine.Gyre.Proof.Apply
import Refine.Gyre.Statement.Circuit
/-! # The small functions of the circuit -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (number ones held small factor const twoBits)
variable {f g β : ℕ → Fq} {n : ℕ}

@[step] theorem SLOTS_spec : circuit.SLOTS ⦃ r => r.val = 2830 ⦄ := by
  have := N1_val; have := N2_val
  unfold circuit.SLOTS; step*
@[step] theorem M_BITS_spec : circuit.M_BITS ⦃ r => r.val = 65090 ⦄ := by unfold circuit.M_BITS; step*
@[step] theorem TRITS_spec : circuit.TRITS ⦃ r => r.val = 5632 ⦄ := by
  have := N1_val; have := N2_val
  unfold circuit.TRITS; step*
@[step] theorem KEY_BITS_spec : circuit.KEY_BITS ⦃ r => r.val = 264 ⦄ := by unfold circuit.KEY_BITS; step*
@[step] theorem KEY_TRITS_spec : circuit.KEY_TRITS ⦃ r => r.val = 5640 ⦄ := by unfold circuit.KEY_TRITS; step*
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem Has.deref {v : alloc.vec.Vec U32} (h : Has v.val n f) : Has v.deref.val n f := deref_val v ▸ h
theorem Reads.deref {v : alloc.vec.Vec U32} (h : Reads v.val n f) : Reads v.deref.val n f := deref_val v ▸ h
theorem is_nat (x : U32) (k : ℕ) [k.AtLeastTwo] (h : x.val = k) (hk : k < q) : Is x (OfNat.ofNat k) :=
  (is_lit x k h hk).of_eq Nat.cast_ofNat

/-- The round holds the gates `g` and no plain value. -/
def Gates (r : circuit.Round) (n : ℕ) (g : ℕ → Fq × Fq × Fq) : Prop :=
  Has r.x.val n (fun i => (g i).1) ∧ Has r.y.val n (fun i => (g i).2.1) ∧ Has r.l.val n (fun i => (g i).2.2) ∧ r.plain.val = []
theorem Gates.roundIs {r : circuit.Round} {G : ℕ → Fq × Fq × Fq} (h : Gates r n G) {p : field.Shares} {k : ℕ} (hp : Has p.val k f) :
    RoundIs { r with plain := p } ⟨(List.range n).map G, (List.range k).map f⟩ := by
  refine ⟨?_, ?_, ?_, holds_range.2 hp⟩ <;> rw [List.map_map]
  exacts [holds_range.2 h.1, holds_range.2 h.2.1, holds_range.2 h.2.2.1]
theorem Gates.roundIs' {r : circuit.Round} {G : ℕ → Fq × Fq × Fq} (h : Gates r n G) :
    RoundIs r ⟨(List.range n).map G, (List.range 0).map f⟩ := h.roundIs (p := r.plain) (h.2.2.2 ▸ has_nil)
theorem Gates.congr {r : circuit.Round} {G G' : ℕ → Fq × Fq × Fq} (h : Gates r n G) (e : ∀ i < n, G i = G' i) : Gates r n G' :=
  ⟨h.1.congr fun i hi => by rw [e i hi], h.2.1.congr fun i hi => by rw [e i hi], h.2.2.1.congr fun i hi => by rw [e i hi], h.2.2.2⟩
theorem round_room (k : Usize) (G : ℕ → Fq × Fq × Fq) : circuit.Round.with_room k ⦃ r => Gates r 0 G ⦄ := by
  unfold circuit.Round.with_room
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
  exact ⟨ha ▸ has_nil, hb ▸ has_nil, hc ▸ has_nil, by simpa using hd⟩
theorem round_push {r : circuit.Round} {G : ℕ → Fq × Fq × Fq} {x y l : U32} (h : Gates r n G) (hx : Is x (G n).1)
    (hy : Is y (G n).2.1) (hl : Is l (G n).2.2) (hn : n < 2 ^ 31) : circuit.Round.push r x y l ⦃ r' => Gates r' (n + 1) G ⦄ := by
  unfold circuit.Round.push
  exact spec_bind (push_has h.1 hx hn) fun a ha => spec_bind (push_has h.2.1 hy hn) fun b hb =>
    spec_bind (push_has h.2.2.1 hl hn) fun c hc => (spec_ok _).2 ⟨ha, hb, hc, h.2.2.2⟩
@[step] theorem round_opens (r : circuit.Round) (h : r.x.val.length + r.plain.val.length ≤ Usize.max) :
    circuit.Round.opens r ⦃ k => k.val = r.x.val.length + r.plain.val.length ⦄ := by
  unfold circuit.Round.opens; step*
@[step] theorem spend_spec (r : circuit.Ready) : circuit.Ready.spend r ⦃ r' =>
    r'.xi.val = [] ∧ r'.m.val = [] ∧ r'.m2.val = [] ∧ r'.x.val = [] ∧ r'.e.val = [] ∧ r'.d = r.d ⦄ := by
  unfold circuit.Ready.spend
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨e, he⟩
  simp_all

theorem number_spec {bits : Slice U32} (h : Reads bits.val n β) {i len : Usize} {k : ℕ} (e : i.val = k) (hl : len.val ≤ 23)
    (hn : k + len.val ≤ n) : circuit.number bits i len ⦃ r => Is r (number β k len.val) ⦄ := by
  subst e
  unfold circuit.number circuit.number_loop
  have := h.1
  refine spec_bind (index_loop _ (fun k (s : U64) => s.val + q ≤ q * 2 ^ k ∧ (s.val : Fq) = number β i.val k)
    (fun s : U64 => s.val + q ≤ q * 2 ^ len.val ∧ (s.val : Fq) = number β i.val len.val) _ _ _ (by simp) ⟨by simp, by simp [Gyre.Circuit.number]⟩
    ?_ ?_) fun s hs => ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    simp only [circuit.number_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (read_slice h e1 (by omega)) fun x hx => ?_
    have hp : 2 ^ j.val ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hx1 : x.val * 2 ^ j.val ≤ q * 2 ^ j.val := Nat.mul_le_mul_right _ hx.1.le
    have hq : q * 2 ^ j.val ≤ q * 2 ^ 22 := Nat.mul_le_mul_left _ hp
    step as ⟨y, hy⟩
    step as ⟨z, hz, _⟩
    have ez : z.val = x.val * 2 ^ j.val := by
      rw [hz, hy, UScalar.cast_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := x.val) (by scalar_tac), Nat.mod_eq_of_lt]
      rw [U64.size, U64.numBits]; unfold q at *; simp only [UScalarTy.numBits]; omega
    step as ⟨s', es⟩
    refine ⟨_, rfl, by rw [pow_succ, ← mul_assoc]; omega, ?_⟩
    rw [es, ez, Gyre.Circuit.number, Finset.sum_range_succ, ← Gyre.Circuit.number, ← h2, ← hx.2]
    push_cast; simp [mul_comm]
  · rintro it it' s e hs
    simp only [circuit.number_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  have hp : q * 2 ^ len.val ≤ q * 2 ^ 23 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hl)
  refine spec_mono (Mldsa.reduce_spec s (by have := hs.1; unfold q at *; omega)) fun r hr => ?_
  exact ⟨hr ▸ Nat.mod_lt _ (by decide), by rw [hr, ZMod.natCast_mod, hs.2]⟩
theorem ones_spec {bits : Slice U32} (h : Reads bits.val n β) {i len : Usize} {k : ℕ} (e : i.val = k) (hl : len.val ≤ 23)
    (hn : k + len.val ≤ n) : circuit.ones bits i len ⦃ r => Is r (ones β k len.val) ⦄ := by
  subst e
  unfold circuit.ones circuit.ones_loop
  have := h.1
  refine spec_bind (index_loop _ (fun k (s : U64) => s.val ≤ q * k ∧ (s.val : Fq) = ones β i.val k)
    (fun s : U64 => s.val ≤ q * len.val ∧ (s.val : Fq) = ones β i.val len.val) _ _ _ (by simp) ⟨by simp, by simp [ones]⟩
    ?_ ?_) fun s hs => ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    simp only [circuit.ones_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (read_slice h e1 (by omega)) fun x hx => ?_
    have := hx.1
    step as ⟨y, hy⟩
    have ey : y.val = x.val := by rw [hy]; simp
    step as ⟨s', es⟩
    refine ⟨_, rfl, by unfold q at *; omega, ?_⟩
    rw [es, ey, ones, Finset.sum_range_succ, ← ones, ← h2, ← hx.2, Nat.cast_add]
  · rintro it it' s e hs
    simp only [circuit.ones_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  refine spec_mono (Mldsa.reduce_spec s (by have := hs.1; unfold q at *; omega)) fun r hr => ?_
  exact ⟨hr ▸ Nat.mod_lt _ (by decide), by rw [hr, ZMod.natCast_mod, hs.2]⟩
theorem held_eq (o l : Fq) : o + l = held o l := by simp [held]
theorem products_spec {opened tape : Slice U32} {m : ℕ} (ho : Reads opened.val m f) (ht : Reads tape.val n g) {a b k : Usize}
    (ha : a.val + k.val ≤ m) (hb : b.val + k.val ≤ n) (hk : k.val < 2 ^ 30) :
    circuit.products opened a tape b k ⦃ r => Has r.val k.val fun i => held (f (a.val + i)) (g (b.val + i)) ⦄ := by
  unfold circuit.products circuit.products_loop
  have := ho.1; have := ht.1
  step as ⟨o, eo⟩
  refine index_loop _ (fun j (s : field.Shares) => Has s.val j fun i => held (f (a.val + i)) (g (b.val + i))) _ _ _ _ (by simp)
    (eo ▸ has_nil) ?_ ?_
  · intro j it it' s hj e hs
    simp only [circuit.products_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (read_slice ho e1 (by omega)) fun x hx => ?_
    step as ⟨i2, e2⟩
    exact spec_bind (read_slice ht e2 (by omega)) fun y hy => spec_bind (add_is hx hy) fun z hz =>
      spec_bind (push_has hs (hz.of_eq (held_eq _ _)) (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
  · intro it it' s e hs
    simp only [circuit.products_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem squares_spec {tape : Slice U32} (ht : Reads tape.val n f) {b t : Usize} (hn : b.val + 2 * t.val ≤ n) (hn' : n < 2 ^ 30) :
    circuit.squares tape b t ⦃ r => Gates r (b.val + t.val) fun i => if i < b.val then (f i, f i, 0)
      else (f (b.val + (i - b.val)), f (b.val + (i - b.val)), f (b.val + t.val + (i - b.val))) ⦄ := by
  unfold circuit.squares circuit.squares_loop0 circuit.squares_loop1
  step as ⟨i, _⟩
  generalize hG : (fun i => if i < b.val then (f i, f i, (0 : Fq))
      else (f (b.val + (i - b.val)), f (b.val + (i - b.val)), f (b.val + t.val + (i - b.val)))) = G
  have G1 (i) (hi : i < b.val) : G i = (f i, f i, 0) := hG ▸ if_pos hi
  have G2 (i) : G (b.val + i) = (f (b.val + i), f (b.val + i), f (b.val + t.val + i)) := by
    rw [← hG]; simp only [Nat.add_sub_cancel_left]; exact if_neg (by omega)
  refine spec_bind (round_room i G) fun r hr => spec_bind (index_loop _ (fun j (s : circuit.Round) => Gates s j G)
    (fun s => Gates s b.val G) _ _ _ (by simp) hr ?_ ?_) fun r1 h1 => ?_
  · intro j it it' s hj e hs
    simp only [circuit.squares_loop0.body, e, bind_tc_ok]
    exact spec_bind (read_slice ht rfl (by omega)) fun x hx => spec_bind (read_slice ht rfl (by omega)) fun y hy =>
      spec_bind (round_push hs (G1 _ hj ▸ hx) (G1 _ hj ▸ hy) (G1 _ hj ▸ is_zero) (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
  · intro it it' s e hs
    simp only [circuit.squares_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  refine index_loop _ (fun j (s : circuit.Round) => Gates s (b.val + j) G) _ _ _ _ (by simp) h1 ?_ ?_
  · intro j it it' s hj e hs
    simp only [circuit.squares_loop1.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (read_slice ht e1 (by omega)) fun x hx => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (read_slice ht e2 (by omega)) fun y hy => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    exact spec_bind (read_slice ht (k := b.val + t.val + j.val) (by omega) (by omega)) fun z hz =>
      spec_bind (round_push hs (G2 _ ▸ hx) (G2 _ ▸ hy) (G2 _ ▸ hz) (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
  · intro it it' s e hs
    simp only [circuit.squares_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem small_spec {trits : Slice U32} (h : Reads trits.val n f) {c : Usize} {k : ℕ} (e : c.val = k) (hc : 2 * k + 1 < n) :
    circuit.small trits c ⦃ r => Is r (small f k) ⦄ := by
  subst e
  unfold circuit.small
  have := h.1
  step as ⟨i, ei⟩
  refine spec_bind (read_slice h ei (by omega)) fun x hx => spec_bind (mul_is (is_nat 3#u32 3 rfl (by decide)) hx) fun y hy => ?_
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (read_slice h (k := 2 * c.val + 1) (by omega) hc) fun z hz => spec_mono (add_is hy hz) fun r hr => hr.of_eq ?_
  simp [small]
theorem slot_tests_spec {scaled : Slice U32} (h : Reads scaled.val 5660 f) :
    circuit.slot_tests scaled ⦃ r => Gates r 2830 fun s => (f (2 * s), f (2 * s + 1), 0) ⦄ := by
  unfold circuit.slot_tests circuit.slot_tests_loop
  step as ⟨i, _⟩
  refine spec_bind (round_room i fun s => (f (2 * s), f (2 * s + 1), 0)) fun r hr => ?_
  step as ⟨m, hm⟩
  refine index_loop _ (fun j (s : circuit.Round) => Gates s j fun s => (f (2 * s), f (2 * s + 1), 0)) _ _ _ _ (by simp) hr ?_ ?_
  · intro j it it' s hj e hs
    simp only [circuit.slot_tests_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (read_slice h e1 (by omega)) fun x hx => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    exact spec_bind (read_slice h (k := 2 * j.val + 1) (by omega) (by omega)) fun y hy =>
      spec_bind (round_push hs hx hy is_zero (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
  · intro it it' s e hs
    simp only [circuit.slot_tests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ hs⟩
theorem compare_spec {b c bc digit : U32} {x y p : Fq} (hb : Is b x) (hc : Is c y) (hp : Is bc p) (hd : digit.val < 4) :
    circuit.compare b c bc digit ⦃ u v => Is u (twoBits (digit.val < ·) x y p) ∧ Is v (twoBits (digit.val = ·) x y p) ⦄ := by
  unfold circuit.compare
  split
  · rw [show digit.val = 0 by scalar_tac]
    refine spec_bind (add_is hb hc) fun _ h1 => spec_bind (sub_is h1 hp) fun _ h2 => spec_bind (sub_is is_one hb) fun _ h3 =>
      spec_bind (sub_is h3 hc) fun _ h4 => spec_bind (add_is h4 hp) fun _ h5 => (spec_ok _).2 ⟨h2.of_eq ?_, h5.of_eq ?_⟩ <;>
      simp [twoBits, Fin.sum_univ_four]
    ring
  split
  · rw [show digit.val = 1 by scalar_tac]
    refine spec_bind (sub_is hc hp) fun _ h1 => (spec_ok _).2 ⟨hb.of_eq ?_, h1.of_eq ?_⟩ <;> simp [twoBits, Fin.sum_univ_four]
  split
  · rw [show digit.val = 2 by scalar_tac]
    refine spec_bind (sub_is hb hp) fun _ h1 => (spec_ok _).2 ⟨hp.of_eq ?_, h1.of_eq ?_⟩ <;> simp [twoBits, Fin.sum_univ_four]
  · rw [show digit.val = 3 by scalar_tac]
    refine (spec_ok _).2 ⟨is_zero.of_eq ?_, hp.of_eq ?_⟩ <;> simp [twoBits, Fin.sum_univ_four]
end Refine.Gyre
