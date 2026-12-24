import Refine.Frazil.Proof.Draw.Modulus
import Refine.Frazil.Proof.Draw.Uses
import Refine.Frazil.Proof.Draw.Bits
import Refine.SeedEngine.Proof.Fq.Residues
/-! # Weights modulo the product of the small primes -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)

theorem times_power_spec (x a e m : U64) (hm : 0 < m.val ∧ m.val < 2 ^ 32) (hx : x.val < m.val) (ha : a.val < 2 ^ 32) (he : e.val < 2 ^ 32) :
    draw.times_power x a e m ⦃ r => r.val < m.val ∧ (r.val : ZMod m.val) = x.val * (a.val : ZMod m.val) ^ e.val ⦄ := by
  unfold draw.times_power draw.times_power_loop
  refine index_loop _ (fun k (s : U64 × U64) => s.1.val < m.val ∧ s.2.val < 2 ^ 32 ∧
    (s.1.val : ZMod m.val) = x.val * (a.val : ZMod m.val) ^ (e.val % 2 ^ k) ∧ (s.2.val : ZMod m.val) = (a.val : ZMod m.val) ^ 2 ^ k) _ _ _ _
    (by simp) ⟨hx, ha, by simp [Nat.mod_one], by simp⟩ ?_ ?_
  · rintro i it it' ⟨out, sq⟩ hi nx ⟨h1, h2, h3, h4⟩
    have hi : i.val < 32 := hi
    dsimp only at h1 h2 h3 h4
    simp only [draw.times_power_loop.body, nx, bind_tc_ok]
    have small : ∀ u v : ℕ, u < 2 ^ 32 → v < 2 ^ 32 → u * v ≤ U64.max := fun u v hu hv => by
      have := Nat.mul_lt_mul'' hu hv
      simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have bit : i2 = 1#u64 ↔ e.val.testBit i.val := by
      rw [UScalar.eq_equiv, e2, UScalar.val_and, e1, Nat.testBit, Nat.and_comm]
      simp [Nat.one_and_eq_mod_two]
    refine spec_bind (Pₘ := fun (o : U64) => o.val < m.val ∧ (o.val : ZMod m.val) = x.val * (a.val : ZMod m.val) ^ (e.val % 2 ^ (i.val + 1))) ?_
      fun o ⟨o1, o2⟩ => ?_
    · rw [Proof.Residue.mod_succ_bit]
      split
      · have := small out.val sq.val (by omega) h2
        step as ⟨y, ey⟩
        step as ⟨z, ez⟩
        refine ⟨ez ▸ Nat.mod_lt _ hm.1, ?_⟩
        rw [ez, ZMod.natCast_mod, ey, Nat.cast_mul, h3, h4, if_pos (bit.1 ‹_›), pow_add, mul_assoc]
      · rw [if_neg (mt bit.2 ‹_›)]
        exact (spec_ok _).2 ⟨h1, h3⟩
    have := small sq.val sq.val h2 h2
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, o1, by have := Nat.mod_lt y.val hm.1; show z.val < _; omega, o2, ?_⟩
    show (z.val : ZMod m.val) = _
    rw [ez, ZMod.natCast_mod, ey, Nat.cast_mul, h4, ← pow_add, pow_succ, Nat.mul_two]
  · rintro it it' ⟨out, sq⟩ nx ⟨h1, -, h3, -⟩
    simp only [draw.times_power_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [h3, Nat.mod_eq_of_lt (show e.val < 2 ^ (32#usize).val from he)]⟩

/-- Each point of a holder is a unit whose order divides o. -/
def Orders' (M o n : ℕ) : Prop := ∀ u < n, (pointM M u) ^ o = 1

theorem single_M {M o n : ℕ} (h : Orders' M o n) (ho : 1 ≤ o) {u j : ℕ} (hu : u < n) (h32 : u < 32) (hj : j ≤ M) :
    (((u + M - j) % M : ℕ) : ZMod M) * ((u + 1 : ℕ) : ZMod M) ^ (o - 1) = phi (pointM M) 0 (2 ^ u) j := by
  have e : pointM M u * pointM M u ^ (o - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel ho, h u hu]
  rw [phi, Proof.members_two_pow h32, Finset.prod_singleton, Proof.inverse_eq (h := -pointM M u ^ (o - 1)) (by rw [← e]; ring),
    ZMod.natCast_mod, Nat.cast_sub (by omega)]
  simp only [pointM]; push_cast; simp only [ZMod.natCast_self]; ring

theorem products_spec (j : Usize) (m o : U64) (a b : Usize) {n : ℕ} (hm : 32 ≤ m.val ∧ m.val < 2 ^ 32) (ho : 1 ≤ o.val ∧ o.val < 2 ^ 32)
    (h : Orders' m.val o.val n) (hj : j.val < 32) (hab : a.val ≤ b.val) (hb : b.val ≤ n) (hn : n ≤ 32) (h16 : b.val - a.val ≤ 16) :
    draw.products j (m, o) a b ⦃ v => v.val.length = 2 ^ (b.val - a.val) ∧ ∀ S < 2 ^ (b.val - a.val), (v.val[S]!).val < m.val ∧
      ((v.val[S]!).val : ZMod m.val) = bitsProd (b.val - a.val) (fun u => phi (pointM m.val) 0 (2 ^ (a.val + u)) j.val) S ⦄ := by
  have big : 2 ^ (b.val - a.val) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) h16
  unfold draw.products
  dsimp only
  step as ⟨i, hi⟩
  refine spec_bind (table_shl _ (by omega)) fun i1 e1 => ?_
  rw [hi] at e1
  refine spec_bind (fromElem_spec _ _ rfl i1) fun out ho' => ?_
  refine spec_bind (Pₘ := fun (f : alloc.vec.Vec U64) => f.val.length = b.val - a.val ∧ ∀ u < b.val - a.val, (f.val[u]!).val < m.val ∧
    ((f.val[u]!).val : ZMod m.val) = phi (pointM m.val) 0 (2 ^ (a.val + u)) j.val) ?_ fun f ⟨fl, hf⟩ => ?_
  · unfold draw.products_loop0
    refine index_loop _ (fun t (f : alloc.vec.Vec U64) => a.val ≤ t ∧ f.val.length = t - a.val ∧ ∀ u < t - a.val, (f.val[u]!).val < m.val ∧
      ((f.val[u]!).val : ZMod m.val) = phi (pointM m.val) 0 (2 ^ (a.val + u)) j.val) _ _ _ _ hab ⟨le_rfl, by simp, by simp⟩ ?_ ?_
    · rintro u it it' f hu nx ⟨p1, l, p⟩
      simp only [draw.products_loop0.body, nx, bind_tc_ok]
      step as ⟨x, ex⟩
      have ex : x.val = u.val := by rw [ex, usize_cast_u64]
      step as ⟨x1, e1⟩
      step as ⟨y, ey⟩
      have ey : y.val = j.val := by rw [ey, usize_cast_u64]
      step as ⟨x2, e2⟩
      step as ⟨x3, e3⟩
      step as ⟨z, ez⟩
      have ez : z.val = u.val := by rw [ez, usize_cast_u64]
      step as ⟨z1, f1⟩
      step as ⟨o1, f2⟩
      refine spec_bind (times_power_spec x3 z1 o1 m (by omega) (e3 ▸ Nat.mod_lt _ (by omega)) (by omega) (by omega)) fun g ⟨g1, g2⟩ => ?_
      have := usize_big
      step as ⟨f', ef⟩
      refine ⟨_, rfl, by omega, by simp [ef, l]; omega, fun v hv => ?_⟩
      by_cases c : v < u.val - a.val
      · rw [ef, List.getElem!_append_left _ _ _ (by omega)]; exact p v c
      · have ev : v = f.val.length := by omega
        rw [ef, ev, List.getElem!_append_right _ _ _ le_rfl, Nat.sub_self, l, show a.val + (u.val - a.val) = u.val by omega]
        refine ⟨g1, g2.trans ?_⟩
        rw [e3, e2, e1, ex, ey, f1, ez, f2]
        exact single_M h ho.1 (by omega) (by omega) (by omega)
    · rintro it it' f nx ⟨-, l, p⟩
      simp only [draw.products_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, l, p⟩
  unfold draw.products_loop1
  refine index_loop _ (fun t (v : alloc.vec.Vec U64) => 1 ≤ t ∧ v.val.length = 2 ^ (b.val - a.val) ∧ ∀ S < t, (v.val[S]!).val < m.val ∧
      ((v.val[S]!).val : ZMod m.val) = bitsProd (b.val - a.val) (fun u => phi (pointM m.val) 0 (2 ^ (a.val + u)) j.val) S) _ _ _ _
    (by simp [ho', e1, Nat.one_le_two_pow]) ?_ ?_ ?_
  · refine ⟨by simp, by simp [ho', e1], fun S hS => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    rw [ho', getElem!_pos _ _ (by simp [e1]), bitsProd_zero]
    simp only [List.getElem_replicate]
    exact ⟨by show 1 < _; omega, by simp⟩
  · rintro set it it' v hs nx ⟨p1, l, p⟩
    have hs : set.val < 2 ^ (b.val - a.val) := by simpa [ho', e1] using hs
    simp only [draw.products_loop1.body, nx, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have ey : y.val = set.val &&& (set.val - 1) := by rw [ey, UScalar.val_and, ex]
    have bl : y.val < set.val := by rw [ey]; exact Nat.and_le_right.trans_lt (by omega)
    refine spec_bind (cell_spec v y (by omega)) fun c hc => ?_
    refine spec_bind (lowest_spec set (by omega) hs (by omega)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨t', ht'⟩
    have ht' : t'.val = t.val := by rw [ht']; scalar_tac
    refine spec_bind (cell_spec f t' (by omega)) fun g hg => ?_
    have pc := hc ▸ p _ bl
    have pg := hg ▸ hf _ (show t'.val < _ by omega)
    have : c.val * g.val ≤ U64.max := by
      have := Nat.mul_lt_mul'' (pc.1.trans hm.2) (pg.1.trans hm.2)
      simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega
    step as ⟨r, er⟩
    step as ⟨r', er'⟩
    step as ⟨o, back, _, hback⟩
    refine ⟨_, rfl, by omega, by simp [hback, l], fun S hS => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst S
      refine ⟨er' ▸ Nat.mod_lt _ (by omega), ?_⟩
      rw [t1.prod t2, ← ey, er', ZMod.natCast_mod, er, Nat.cast_mul, pc.2, pg.2, ht']
    · exact p S (by omega)
  · rintro it it' v nx ⟨-, l, p⟩
    simp only [draw.products_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun S hS => p S (by simpa [ho', e1] using hS)⟩

theorem orders_of {M o : ℕ} (ho : Nat.totient M = o) (hc : ∀ u < 25, Nat.Coprime (u + 1) M) : Orders' M o 25 := fun u hu => by
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient (hc u hu))
  rwa [ho, Nat.cast_pow, Nat.cast_one] at this
theorem totient_five {a b c d e : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (h1 : a.Coprime (b * (c * (d * e)))) (h2 : b.Coprime (c * (d * e))) (h3 : c.Coprime (d * e)) (h4 : d.Coprime e) :
    Nat.totient ([a, b, c, d, e].prod) = ([a, b, c, d, e].map (· - 1)).prod := by
  simp only [List.prod_cons, List.prod_nil, List.map, mul_one]
  rw [Nat.totient_mul h1, Nat.totient_mul h2, Nat.totient_mul h3, Nat.totient_mul h4, Nat.totient_prime ha, Nat.totient_prime hb,
    Nat.totient_prime hc, Nat.totient_prime hd, Nat.totient_prime he]
theorem orders_M₀ (p : Profile) : Orders' (M₀ p) ((primes p).map (· - 1)).prod 25 := by
  unfold M₀ primes
  split <;> refine orders_of (totient_five ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by decide) <;> norm_num

theorem overM_new {σ : Source} {p : Profile} (G : Good σ p) (h : ¬ Three p) : draw.OverM.new σ.keys p ⦃ WeighsM σ.keys (M₀ p) ⦄ := by
  obtain ⟨-, -, n25, -, -, -, -, -, -, hme, -, -, -, -, lo, hi, -⟩ := G.sizes
  have en : σ.keys.terms.n.val = p.n.val := congrArg _ G.serves.1
  have w64 : System.Platform.numBits = 64 := G.words
  unfold draw.OverM.new
  step as ⟨half, eh⟩
  refine spec_bind (Proof.primes_on G.listed) fun a ea => spec_bind (Proof.modulus_on G.listed) fun m em => ?_
  rw [m₀, if_neg h] at em
  have pr : ∀ i < 5, 1 ≤ (primes p)[i]! ∧ (primes p)[i]! ≤ 64 := by unfold primes; split <;> decide
  refine spec_bind (Pₘ := fun (o : U64) => o.val = ((primes p).map (· - 1)).prod) ?_ fun o eo => ?_
  · unfold draw.OverM.new_loop
    refine index_loop _ (fun k (o : U64) => o.val = ∏ i ∈ Finset.range k, ((primes p)[i]! - 1) ∧ o.val ≤ 64 ^ k) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · rintro i it it' o hi nx ⟨p1, p2⟩
      have hi : i.val < 5 := hi
      simp only [draw.OverM.new_loop.body, nx, bind_tc_ok]
      refine spec_bind (at_spec a i hi) fun x ex => ?_
      have ex : x.val = (primes p)[i.val]! := by rw [ex, ← ea, Proof.Gr.nats_at]
      have := pr _ hi
      step as ⟨y, ey⟩
      have ey : y.val = x.val := by rw [ey]; scalar_tac
      step as ⟨z, ez⟩
      have b1 : o.val * z.val ≤ 64 ^ (i.val + 1) := by rw [pow_succ]; exact Nat.mul_le_mul p2 (by omega)
      have b2 : 64 ^ (i.val + 1) ≤ 64 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : o.val * z.val ≤ U64.max := by simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega
      step as ⟨r, er⟩
      exact ⟨_, rfl, by rw [er, Finset.prod_range_succ, p1, ez, ey, ex], er ▸ b1⟩
    · rintro it it' o nx ⟨p1, -⟩
      simp only [draw.OverM.new_loop.body, nx, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, p1.trans ?_⟩
      show ∏ i ∈ Finset.range 5, _ = _
      unfold primes; split <;> decide
  have ob : 1 ≤ o.val ∧ o.val < 2 ^ 32 := by rw [eo]; unfold primes; split <;> decide
  have ord : Orders' m.val o.val 25 := em ▸ eo ▸ orders_M₀ p
  have hme : σ.keys.me.val < 25 := lt_of_lt_of_le hme n25
  refine spec_bind (products_spec σ.keys.me m o 0#usize half (by omega) ob ord (by omega) (by simp) (by omega) (by omega) (by simp; omega))
    fun low ⟨ll, hl⟩ => ?_
  refine spec_bind (products_spec σ.keys.me m o half σ.keys.terms.n (by omega) ob ord (by omega) (by omega) (by omega) (by omega) (by omega))
    fun high ⟨lh, hh⟩ => ?_
  refine spec_bind (new_spec G.words m (by omega) (by omega)) fun x hx => (spec_ok _).2 fun U hU => ?_
  unfold draw.OverM.of
  dsimp only
  step as ⟨i, ei⟩
  refine spec_bind (table_shl half (by omega)) fun i1 e1 => ?_
  have := Nat.two_pow_pos half.val
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3 : i3.val = U.val % 2 ^ half.val := by rw [e3, Scalar.and_low (k := half.val) (by omega), ei, cast_set]
  have lt : i3.val < 2 ^ ((half : Usize).val - (0#usize).val) := by rw [e3]; exact Nat.mod_lt _ this
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have e5 : i5.val = U.val / 2 ^ half.val := by rw [e5, e4, cast_set, Nat.shiftRight_eq_div_pow]
  have lt' := e5 ▸ high_lt (h := half.val) (by omega) hU
  refine spec_bind (cell_spec low i3 (by omega)) fun c ec => spec_bind (cell_spec high i5 (by omega)) fun d ed => ?_
  have pc := ec ▸ hl _ lt
  have pd := ed ▸ hh _ lt'
  have b : c.val * d.val < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul'' (by omega) (by omega)
  have : c.val * d.val ≤ U64.max := by simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega
  step as ⟨y, ey⟩
  step as ⟨z, ez⟩
  have ez : z.val = y.val := by rw [ez]; scalar_tac
  refine spec_bind (divide_spec hx z (by omega)) fun ⟨u, v⟩ ⟨_, ev⟩ => (spec_ok _).2 ?_
  rw [← em]
  refine ⟨ev ▸ Nat.mod_lt _ (by omega), ?_⟩
  rw [ev, ZMod.natCast_mod, ez, ey, Nat.cast_mul, pc.2, pd.2, phi_halves _ _ (h := half.val) _ (by omega) (by omega) hU, e3, e5]; rfl

end Refine.Frazil.Draw
