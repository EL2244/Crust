import Refine.GlazeLevers.Proof.Plan.Fits
import Refine.GlazeLasting.Proof.Session.Sample
/-! # The coordinator's sums -/
noncomputable section
namespace Refine.GlazeLevers.Sums
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open Glaze (Words64 text)
open GlazeLasting (get_of_map map_of_get unpack_length unpack_lt)
open GlazeLasting.Session (big_size clone_vec)
open MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Wire (Form Holding formOf pack unpack)

theorem nats_at {N} {v : List (UScalar N)} {l} (h : nats v = l) {i} (hi : i < v.length) : (v[i]).val = l[i]! := get_of_map (f := UScalar.val) h hi
theorem nats_len {N} {v : List (UScalar N)} {l} (h : nats v = l) : v.length = l.length := by simp [← h, nats]
theorem adder_new {v n b} (hv : formOf v = ⟨n, b, 0⟩) : session.Adder.new v ⦃ x => AdderIs x ⟨b, .replicate n 0⟩ n 0 ⦄ := by
  unfold session.Adder.new
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun u ⟨hu, _⟩ => (spec_ok _).2 ⟨hv, ?_, by simp, by simp⟩
  simp [hu, nats, show v.count.val = n from congrArg Form.count hv]
variable (w : Words64)
include w
theorem adder_take {x a n k} (h : AdderIs x a (256 * n) k) (hn : n ≤ 2 ^ 16) (hb : a.bits ≤ 80) (hk : k < 2 ^ 32) (y : Slice U8) :
    x.take y ⦃ r => r.2.form = x.form ∧ Took (AdderIs · · (256 * n) ·) x k r (a.take (bytes y.val)) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨fine, len, -⟩ := fine_form w hn (show a.bits ≤ 128 by omega)
  have e : a.sums.length * a.bits / 8 = 32 * n * a.bits := by rw [h3, Nat.mul_assoc, Nat.mul_assoc]; omega
  unfold session.Adder.take Adder.take
  simp only [lift, bind_tc_ok, bytes_length, e]
  refine spec_bind (len_one h1 hn (by omega)) fun i hi => ?_
  split
  · next c => rw [if_neg (by simp at c; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  next c =>
  have ly : y.val.length = 32 * n * a.bits := by simp at c; scalar_tac
  rw [if_pos ly]
  refine spec_bind (Long.read_long (h1 ▸ fine) (by rw [h1, len, ly])) fun u hu => ?_
  rw [h1, Form.read, ← h3] at hu; dsimp only at hu
  generalize hU : unpack a.bits a.sums.length (bytes y.val) = U at hu ⊢
  have lU : U.length = a.sums.length := hU ▸ unpack_length ..
  have sU : ∀ i < U.length, U[i]! ≤ 2 ^ a.bits - 1 := fun i hi => by
    have := unpack_lt a.bits a.sums.length (bytes y.val) U[i]! (by rw [hU, getElem!_pos U i hi]; exact List.getElem_mem hi); omega
  have sS : ∀ i < U.length, a.sums[i]! ≤ k * (2 ^ a.bits - 1) := fun i hi => h4 _ (by rw [getElem!_pos a.sums i (by omega)]; exact List.getElem_mem _)
  have top : k * (2 ^ a.bits - 1) + (2 ^ a.bits - 1) ≤ 2 ^ 32 * 2 ^ 80 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul hk ((Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos hb))
  have lu := nats_len hu; have lx := nats_len h2
  unfold session.Adder.take_loop
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U128 => nats v.val = (List.range U.length).map fun i => a.sums[i]! + U[i]!)
    (set_loop (fun v : alloc.vec.Vec U128 => v.val) (fun i z => z.val = a.sums[i]! + U[i]!) (fun _ => True) _ _ _ (by simp; omega) trivial ?_ ?_) fun v hv => ?_
  · intro i it it' t hi e _ len same
    have hi : i.val < U.length := by simpa [lu] using hi
    have len : t.val.length = U.length := by simpa [lu] using len
    simp only [session.Adder.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, hb⟩; step as ⟨c, back, hc, hback⟩
    have eb : b.val = U[i.val]! := hb ▸ nats_at hu _
    have ec : c.val = a.sums[i.val]! := by rw [hc, ← getElem!_pos t.val i.val (by omega), same, getElem!_pos x.sums.val i.val (by omega)]; exact nats_at h2 _
    have := sU _ hi; have := sS _ hi
    step as ⟨d, hd⟩
    exact ⟨_, d, rfl, by simp [hback], by omega⟩
  · intro it it' t e _ len all
    simp only [session.Adder.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, map_of_get (f := UScalar.val) (by simpa [lu] using len) fun i hi => all i (by simpa [lu] using hi)⟩
  have same : List.zipWith (· + ·) a.sums U = (List.range U.length).map fun i => a.sums[i]! + U[i]! :=
    List.ext_getElem (by simp [lU]) fun i p q => by have : i < U.length := by simpa using q
                                                    simp [this, show i < a.sums.length by omega]
  refine (spec_ok _).2 ⟨rfl, rfl, h1, hv.trans same.symm, by simp [lU, h3], ?_⟩
  dsimp only; rw [same]
  intro z hz; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
  have := sU _ (List.mem_range.1 hi); have := sS _ (List.mem_range.1 hi); rw [Nat.succ_mul]; omega
theorem by_rank_spec (v : Slice U128) {V n} (s : Usize) (b : U32) (hv : nats v.val = V) (lV : V.length = 256 * n) (hn : n ≤ 640) (h0 : 0 < s.val)
    (hb : b.val ≤ 64) (small : ∀ x ∈ V, x < 2 ^ b.val) : session.by_rank v s b ⦃ r => r.val.map text = byRank V s.val b.val ⦄ := by
  have := big_size; have := degree_val; have lv := nats_len hv
  let part (k r : ℕ) := (ranked k s.val r).flatMap fun e => (V.drop (256 * e)).take 256
  have lpart (k r) (hk : k ≤ n) : (part k r).length = 256 * (ranked k s.val r).length := by
    rw [GlazeLasting.Session.flat_length (n := 256) fun e he => by have := (ranked_mem.1 he).1; simp; omega, Nat.mul_comm]
  unfold session.by_rank byRank
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_vec _ (fun _ => rfl) _)) fun held ⟨hh, _⟩ =>
    spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_vec _ (fun _ => rfl) _)) fun out ⟨ho, _⟩ => ?_
  step as ⟨c, hc⟩
  have hc : c.val = n := by rw [hc, degree_val]; simp; omega
  rw [show V.length / 256 = n by omega]
  unfold session.by_rank_loop0
  refine spec_bind (Pₘ := fun t : alloc.vec.Vec (alloc.vec.Vec U128) => t.val.length = s.val ∧ ∀ r < s.val, nats t.val[r]!.val = part n r)
    (index_loop _ (fun k (t : alloc.vec.Vec (alloc.vec.Vec U128)) => t.val.length = s.val ∧ ∀ r < s.val, nats t.val[r]!.val = part k r) _ _ _ _ (by simp)
      ⟨by simp [hh], fun r hr => by simp [hh, hr, part, ranked, nats]⟩ ?_ ?_) fun t ⟨lt, ht⟩ => ?_
  · rintro e it it' t he q ⟨g1, g2⟩
    have he : e.val < n := hc ▸ he
    have := Nat.mod_lt e.val h0
    simp only [session.by_rank_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩; step as ⟨u, back, hu, hback⟩; step as ⟨a, ha⟩; step as ⟨e1, he1⟩; step as ⟨z, hz⟩
    rw [degree_val] at ha hz
    step as ⟨y, hy, ly⟩
    have old := g2 i.val (by omega)
    rw [getElem!_pos t.val i.val (by omega), ← hu] at old
    have := nats_len old; have := lpart e.val i.val he.le; have := ranked_le e.val s.val i.val
    refine spec_bind (extend_spec' _ (fun _ => rfl) u y (by simp only [Slice.length] at ly; omega)) fun u' hu' => (spec_ok _).2 ⟨_, rfl, by simp [hback, g1], fun r hr => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq, GlazeLasting.Session.set_get _ (show i.val < t.val.length by omega), part, ranked_succ, List.flatMap_append]
    split
    · next d =>
      rw [if_pos (by omega), hu', nats, List.map_append, ← nats, old, d, hy, List.slice, show z.val - a.val = 256 by omega, ha, List.map_take, List.map_drop, ← nats, hv]
      simp [part]
    · next d => rw [if_neg (by omega)]; simpa using g2 r hr
  · rintro it it' t q g
    simp only [session.by_rank_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hc ▸ g⟩
  unfold session.by_rank_loop1
  refine set_loop (fun v : alloc.vec.Vec (alloc.vec.Vec U8) => v.val) (fun r x => text x = pack b.val (part n r)) (fun _ => True) _ _ _ (by simp [ho]) trivial ?_ ?_
  · intro r it it' o hr q _ len same
    have := ranked_le n s.val r.val
    obtain ⟨fine, len', top⟩ := fine_form w (n := (ranked n s.val r.val).length) (b := b.val) (by omega) (by omega)
    have old := ht r.val hr
    rw [getElem!_pos t.val r.val (by omega)] at old
    have lo := (nats_len old).trans (lpart n r.val le_rfl)
    simp only [session.by_rank_loop1.body, q, bind_tc_ok, Std.uncurry_apply_pair, moulin_core.pack.Vector.integers]
    step as ⟨u, hu⟩; step as ⟨z, back, hz, hback⟩; step as ⟨u', hu'⟩
    have ez : z.val = [] := by rw [hz, ← getElem!_pos o.val r.val (by omega), same, ho]; simp [hr]
    have fu : formOf ⟨u.len, b, 0#u64⟩ = ⟨256 * (ranked n s.val r.val).length, b.val, 0⟩ := by simp [formOf, hu, lo]
    refine spec_bind (Long.write_long (fu ▸ fine) z (by simp [hu, hu']) ?_ (by rw [fu, len', ez]; simp; omega)) fun y hy => (spec_ok _).2 ⟨_, y, rfl, by simp [hback], ?_⟩
    · rw [deref_val, hu', old]
      intro a ha; obtain ⟨e, -, ha⟩ := List.mem_flatMap.1 ha
      exact small a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
    · rw [text, hy, ez, deref_val, hu', old]; rfl
  · intro it it' o q _ len all
    simp only [session.by_rank_loop1.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, map_of_get len all⟩
omit w in
theorem carried_spec [R : Ring.Laws] (v : Slice U128) {V} (hv : nats v.val = V) (dv : 256 ∣ V.length) (few : V.length < 2 ^ 31) (small : ∀ x ∈ V, x < 2 ^ 64) :
    session.carried v ⦃ r => Holding r.val (Ring.carried V) ⦄ := by
  have lv := nats_len hv
  unfold session.carried session.carried_loop
  refine spec_bind (Pₘ := fun u : alloc.vec.Vec U64 => nats u.val = V) (push_loop (fun u : alloc.vec.Vec U64 => u.val) (fun i x => x.val = V[i]!) (fun _ => True)
    _ _ _ _ (by simp) trivial ?_ ?_) fun u hu => ?_
  · intro i it it' t _ hi e _ len
    have hi : i.val < v.val.length := by simpa using hi
    simp only [session.carried_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    have ea : a.val = V[i.val]! := ha ▸ nats_at hv hi
    have := small V[i.val]! (by rw [getElem!_pos V _ (by omega)]; exact List.getElem_mem _)
    refine spec_bind (push_val _ _ (by simp [alloc.vec.Vec.with_capacity] at len; omega)) fun y hy => (spec_ok _).2 ⟨_, _, rfl, hy, ?_⟩
    rw [UScalar.cast_val_eq, ea]; exact Nat.mod_eq_of_lt this
  · intro it it' t l e _ h1 h2 h3
    simp only [session.carried_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [alloc.vec.Vec.with_capacity] at h1
    refine (spec_ok _).2 ⟨_, rfl, (map_of_get (f := UScalar.val) (n := V.length) (g := (V[·]!)) (by simp [h1, h2, lv]) fun i hi => ?_).trans
      (List.ext_getElem (by simp) fun i p q => by simp [q])⟩
    simpa [h1] using h3 i (by simpa [lv] using hi)
  have := R.carried u.deref (by simpa [nats_len hu] using dv)
  rwa [deref_val, hu] at this

theorem close_sums {x p s a k} (h : SumsAre x p s a k) (hk : k ≤ s) : x.close ⦃ r => (text r.1, r.2.val.map text) = p.closeSums s a.sums ⦄ := by
  obtain ⟨fit, ⟨h2, h32⟩, ⟨-, a2, a3, a4⟩, eb, es, ef⟩ := h
  have f := fits_small fit; have sm := Plan.small p; have wd := widths h2 h32; have := big_size; have lx := nats_len a2
  have top (y) (hy : y ∈ a.sums) : y < 2 ^ qb s * 2 ^ p.sb := by
    have := a4 y hy; rw [eb] at this
    have p2 : 0 < 2 ^ p.sb := by positivity
    exact this.trans_lt ((Nat.mul_le_mul_right _ (hk.trans wd.2.2.2.1)).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)))
  obtain ⟨u, v, huv⟩ : ∃ u v, x.forms.val = [u, v] := List.length_eq_two.1 (by simp)
  simp only [huv, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ef
  obtain ⟨c1, b1, -⟩ : u.count.val = 256 * p.last ∧ u.bits.val = p.sb ∧ u.modulus.val = 0 := by simpa [formOf] using ef.1
  obtain ⟨c2, b2, -⟩ : v.count.val = 256 * (p.samples - p.last) ∧ v.bits.val = p.sb + qb s ∧ v.modulus.val = 0 := by simpa [formOf] using ef.2
  obtain ⟨f1, l1, t1⟩ := fine_form w (n := p.last) (b := p.sb) (by omega) (by omega)
  obtain ⟨f2, l2, t2⟩ := fine_form w (n := p.samples - p.last) (b := p.sb + qb s) (by omega) (by omega)
  unfold session.Sums.close Plan.closeSums session.Sums.close_loop
  step as ⟨u', hu'⟩; step as ⟨v', hv'⟩
  simp only [huv, List.getElem_cons_zero, List.getElem_cons_succ] at hu' hv'; subst hu' hv'
  let I (j : ℕ) (r : alloc.vec.Vec U128 × alloc.vec.Vec U128) := nats r.1.val = (a.sums.take j).map (· % 2 ^ p.sb) ++ a.sums.drop j ∧ nats r.2.val = (a.sums.take j).map (· / 2 ^ p.sb)
  refine spec_bind (Pₘ := I (256 * p.last)) (index_loop _ I _ _ _ _ (by simp) ⟨by simpa using a2, by simp [nats, alloc.vec.Vec.with_capacity]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨t, q⟩ hi e ⟨g1, g2⟩
    have li : i.val < a.sums.length := by omega
    have lt : t.val.length = a.sums.length := by have := nats_len g1; simp at this; omega
    have lq : q.val.length = i.val := by have := nats_len g2; simp at this; omega
    simp only [session.Sums.close_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    have ey : y.val = a.sums[i.val] := by rw [hy, nats_at g1]; simp [li, li.le]
    step as ⟨z, hz, _⟩
    refine spec_bind (push_val _ _ (by omega)) fun q' hq' => ?_
    step as ⟨o, ho⟩
    have ho : o.val = 2 ^ p.sb := by
      rw [ho, b1, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits]; exact Nat.pow_lt_pow_right (by omega) (by simp; omega))
    have : 0 < 2 ^ p.sb := by positivity
    step as ⟨m, hm⟩; step as ⟨y', back, hy', hback⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq, nats, List.map_set]
      rw [← nats, g1, UScalar.val_and, hy', ← hy, ey, show m.val = 2 ^ p.sb - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, List.take_succ_eq_append_getElem li, List.set_append_right _ _ (by simp),
        List.drop_eq_getElem_cons li, List.length_map, List.length_take_of_le li.le, Nat.sub_self, List.set_cons_zero, List.map_append, List.append_assoc]
      rfl
    · simp only [hq', nats, List.map_append]
      rw [← nats, g2, List.take_succ_eq_append_getElem li, List.map_append, List.map_singleton, List.map_singleton, hz, ey, b1, Nat.shiftRight_eq_div_pow]
  · rintro it it' ⟨t, q⟩ e g
    simp only [session.Sums.close_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, c1 ▸ g⟩
  rintro ⟨t, q⟩ ⟨g1, g2⟩
  dsimp only at g1 g2
  have lt : t.val.length = a.sums.length := by have := nats_len g1; simp at this; omega
  have ll : (a.sums.take (256 * p.last)).length = 256 * p.last := by simp; omega
  simp only [Std.uncurry_apply_pair]
  step as ⟨y, hy, ly⟩
  have ey : nats y.val = (a.sums.take (256 * p.last)).map (· % 2 ^ p.sb) := by
    rw [hy, nats, List.slice, List.map_take, List.map_drop, ← nats, g1, c1, List.drop_zero, Nat.sub_zero, List.take_left' (by rw [List.length_map, ll])]
  refine spec_bind (MoulinUnaided.Wire.write_wide (ef.1 ▸ f1) (by omega) _ ly ?_ (by rw [ef.1, l1]; simp; omega)) fun o ho => ?_
  · rw [ey, b1]; exact List.forall_mem_map.2 fun _ _ => Nat.mod_lt _ (by positivity)
  step as ⟨z, hz, lz⟩
  have ez : nats z.val = a.sums.drop (256 * p.last) := by rw [hz, nats, List.map_drop, ← nats, g1, c1, List.drop_left' (by rw [List.length_map, ll])]
  have lo : o.val.length = 32 * p.last * p.sb := by
    rw [← bytes_length, ho, ey, b1]; simp only [List.length_append, GlazeLasting.pack_length, List.length_map, ll]; rw [← l1]; simp [Form.len, bytes]
  refine spec_bind (MoulinUnaided.Wire.write_wide (ef.2 ▸ f2) (by omega) _ (by rw [nats_len ez, List.length_drop]; omega) ?_ (by rw [ef.2, l2]; omega)) fun o' ho' => ?_
  · rw [ez, b2, Nat.add_comm, pow_add]; exact fun y hy => top y (List.mem_of_mem_drop hy)
  step as ⟨i, hi⟩
  refine spec_bind (width_spec i (by omega) (by omega)) fun b hb => ?_
  rw [hi, es, ← wd.1] at hb
  refine spec_bind (by_rank_spec w (n := p.last) _ x.signers b (by rw [deref_val, g2]) (by rw [List.length_map, ll]) (by omega) (by omega) (by omega) ?_) fun r hr => (spec_ok _).2 ?_
  · rw [hb]; exact List.forall_mem_map.2 fun y hy => Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact top y (List.mem_of_mem_take hy))
  · rw [hr, hb, es, text, ho', ho, ey, ez, b1, b2]; exact ⟨rfl, rfl⟩
omit w in
theorem carry_small {s c x : ℕ} (hx : x ≤ s * (2 ^ c - 1)) (hs : 0 < s) : (2 * x + s + 2 ^ c) / 2 ^ (c + 1) ≤ s := by
  have p : 0 < 2 ^ c := by positivity
  refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
  rw [Nat.mul_sub_one] at hx
  have : 2 ^ (c + 1) * s.succ = 2 * (s * 2 ^ c) + 2 * 2 ^ c := by rw [Nat.succ_eq_add_one]; ring
  have := Nat.le_mul_of_pos_right s p
  omega
theorem close_carries [Ring.Laws] {x p s a k} (h : CarriesAre x p s a k) (hk : k ≤ s) :
    x.close ⦃ r => Holding r.1.val (closeCarries s a.sums).1 ∧ r.2.val.map text = (closeCarries s a.sums).2 ⦄ := by
  obtain ⟨fit, ⟨h2, h32⟩, ⟨a1, a2, a3, a4⟩, eb, es⟩ := h
  have f := fits_small fit; have wd := widths h2 h32; have lx := nats_len a2
  have bits : x.adder.form.bits.val = cb s := eb ▸ congrArg Form.bits a1
  have top (y) (hy : y ∈ a.sums) : y ≤ s * (2 ^ cb s - 1) := (a4 y hy).trans (eb ▸ Nat.mul_le_mul_right _ hk)
  have p7 : 2 ^ cb s ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (by omega)
  unfold session.Carries.close session.Carries.close_loop closeCarries
  generalize hY : a.sums.map _ = Y
  have sY : ∀ y ∈ Y, y ≤ s := hY ▸ List.forall_mem_map.2 fun y hy => carry_small (top y hy) (by omega)
  have lY : Y.length = 256 * p.products.length := by simp [← hY, a3]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U128 => nats v.val = Y)
    (set_loop (fun v : alloc.vec.Vec U128 => v.val) (fun i z => z.val = Y[i]!) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun v hv => ?_
  · intro i it it' t hi e _ len same
    have hi : i.val < a.sums.length := by simpa [lx] using hi
    have len : t.val.length = a.sums.length := by simpa [lx] using len
    simp only [session.Carries.close_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨c, hc⟩
    have ec : c.val = a.sums[i.val] := by
      rw [hc, ← getElem!_pos t.val i.val (by omega), same, getElem!_pos x.adder.sums.val i.val (by omega), nats_at a2, getElem!_pos a.sums i.val hi]
    have := (top _ (List.getElem_mem hi)).trans (Nat.mul_le_mul h32 (show 2 ^ cb s - 1 ≤ 128 by omega))
    have cs : (UScalar.cast .U128 x.signers).val = s := by rw [UScalar.cast_val_eq, es]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨d, hd⟩; step as ⟨g, hg⟩; step as ⟨o, ho⟩
    have ho : o.val = 2 ^ cb s := by rw [ho, bits, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits]; simp; omega)
    step as ⟨m, hm⟩; step as ⟨b, hb⟩; step as ⟨z, hz, _⟩; step as ⟨_, back, _, hback⟩
    exact ⟨_, z, rfl, by simp [hback], by rw [hz, hm, hg, hd, ec, cs, ho, hb, bits, Nat.shiftRight_eq_div_pow, ← hY]; simp [hi]⟩
  · intro it it' t e _ len all
    simp only [session.Carries.close_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, (map_of_get (f := UScalar.val) (n := Y.length) (g := (Y[·]!)) (by simp at len; omega) fun i hi => all i (by simp; omega)).trans
      (List.ext_getElem (by simp) fun i p q => by simp [q])⟩
  refine spec_bind (carried_spec _ (by rw [deref_val, hv]) (by simp [lY]) (by omega) fun y hy => by have := sY y hy; omega) fun c hc => ?_
  refine spec_bind (width_spec _ (by omega) (by omega)) fun b hb => ?_
  rw [es] at hb
  refine spec_bind (by_rank_spec w _ x.signers b (by rw [deref_val, hv]) lY (by omega) (by omega) (by unfold yb at wd; omega) ?_) fun r hr => (spec_ok _).2 ⟨hc, ?_⟩
  · exact fun y hy => (sY y hy).trans_lt (hb ▸ wd.2.2.2.2.2.1)
  · rw [hr, hb, es]; rfl

omit w in
theorem _root_.Refine.GlazeLevers.Plan.claim : Plan.Claim := fun w _ _ _ _ _ B =>
  { clone := plan_clone, fits := fits_spec w, first := first_spec, fields := fields_spec
    lengths := fun p s r h h2 h32 hr => lengths_spec p h s h2 h32 B r hr
    sums := fun p s h h2 h32 => by
      have f := fits_small h
      unfold session.Sums.new
      refine spec_bind (bits_spec p) fun b hb => spec_bind (elements_spec _ _ (by have := f.1; simp only [planOf] at this; omega)) fun v hv =>
        spec_bind (adder_new (hb ▸ hv)) fun a ha => spec_bind (sum_forms_spec p h s h2 h32) fun c hc => (spec_ok _).2 ⟨h, ⟨h2, h32⟩, ha, rfl, rfl, hc⟩
    takeSamples := fun {x p s a k} y ⟨h, hs, ha, eb, es, ef⟩ hk => by
      have f := fits_small h; have := Plan.small p
      unfold session.Sums.take
      refine spec_bind (adder_take w ha (by omega) (by omega) hk y) fun ⟨b, c⟩ ⟨_, hr⟩ => (spec_ok _).2 ?_
      unfold Adder.take at hr ⊢; split_ifs at hr ⊢
      · exact ⟨hr.1, h, hs, hr.2, eb, es, ef⟩
      · cases hr; rfl
    closeSums := close_sums w
    carries := fun p s h h2 h32 => by
      unfold session.Carries.new
      exact tops_spec p h s h2 h32 B fun v hv => spec_bind (adder_new hv) fun a ha => (spec_ok _).2 ⟨h, ⟨h2, h32⟩, ha, rfl, rfl⟩
    takeBits := fun {x p s a k} y ⟨h, hs, ha, eb, es⟩ hk => by
      have f := fits_small h; have := widths hs.1 hs.2
      unfold session.Carries.take
      refine spec_bind (adder_take w ha (by omega) (by omega) hk y) fun ⟨b, c⟩ ⟨_, hr⟩ => (spec_ok _).2 ?_
      unfold Adder.take at hr ⊢; split_ifs at hr ⊢
      · exact ⟨hr.1, h, hs, hr.2, eb, es⟩
      · cases hr; rfl
    closeCarries := close_carries w }

end Refine.GlazeLevers.Sums
