import Refine.GraupelFhe.Proof.Scalar
/-! # The roots of unity and the matrices of Tables -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

/-- A loop that pushes one value at each turn, onto an empty vector. -/
theorem push_loop {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → v.val.length = i.val →
      body (it, v) ⦃ r => ∃ x v', P i.val x ∧ r = cont (it', v') ∧ v'.val = v.val ++ [x] ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ v => v.val.length = b.val ∧ ∀ j < b.val, P j v.val[j]! ⦄ := by
  refine index_loop body (fun k v => v.val.length = k ∧ ∀ j < k, P j v.val[j]!) _ _ _ _ (by simp) (by simp [h0])
    (fun i it it' v hi hn hv => spec_mono (hs i it it' v hi hn hv.1) ?_)
    (fun it it' v hn hv => spec_mono (hd it it' v hn) fun r e => ⟨v, e, hv⟩)
  rintro _ ⟨x, v', hx, rfl, e⟩
  refine ⟨v', rfl, by simp [e, hv.1], fun j hj => ?_⟩
  by_cases c : j < i.val
  · have := hv.2 j c
    rwa [e, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
  · have : j = v.val.length := by omega
    subst this
    simpa [e, hv.1] using hv.1 ▸ hx

theorem cast64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := usize_cast_u64 x

@[step] theorem forward_matrix_spec (r : Usize) (w p : U64) (hr : 1 < r.val) (hr' : r.val ≤ 11) (hp : 1 < p.val) :
    kernel.forward_matrix r w p ⦃ m => m.val.length = (r.val - 1) * (r.val - 1) ∧ ∀ k < (r.val - 1) * (r.val - 1),
      m.val[k]!.val = w.val ^ (generator r.val ^ (k / (r.val - 1) + k % (r.val - 1)) % r.val) % p.val ⦄ := by
  have hb : (r.val - 1) * (r.val - 1) ≤ 100 := Nat.mul_le_mul (m₂ := 10) (n₂ := 10) (by omega) (by omega)
  unfold kernel.forward_matrix kernel.forward_matrix_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨n, hn⟩
  have en : n.val = (r.val - 1) * (r.val - 1) := by rw [hn, hi, hi1]
  rw [← en]
  refine push_loop _ (fun k (x : U64) => x.val = w.val ^ (generator r.val ^ (k / (r.val - 1) + k % (r.val - 1)) % r.val) % p.val)
    n _ rfl (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [kernel.forward_matrix_loop.body, e])
  simp only [kernel.forward_matrix_loop.body, e, bind_tc_ok]
  have := Nat.div_le_self k.val (r.val - 1)
  have := Nat.mod_le k.val (r.val - 1)
  step*

@[step] theorem inverse_matrix_spec (r : Usize) (w p : U64) (hr : 1 < r.val) (hr' : r.val ≤ 11) (hp : p.val.Prime)
    (hp' : 2 < p.val) (hp2 : p.val < 2 ^ 30) :
    kernel.inverse_matrix r w p ⦃ m => m.val.length = (r.val - 1) * (r.val - 1) ∧ ∀ k < (r.val - 1) * (r.val - 1),
      m.val[k]!.val = (inverseAxis r.val (w.val : ZMod p.val) (k / (r.val - 1)) (k % (r.val - 1))).val ⦄ := by
  have hb : (r.val - 1) * (r.val - 1) ≤ 100 := Nat.mul_le_mul (m₂ := 10) (n₂ := 10) (by omega) (by omega)
  unfold kernel.inverse_matrix kernel.inverse_matrix_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨n, hn⟩
  have en : n.val = (r.val - 1) * (r.val - 1) := by rw [hn, hi, hi1]
  rw [← en]
  refine push_loop _ (fun k (x : U64) => x.val = (inverseAxis r.val (w.val : ZMod p.val) (k / (r.val - 1)) (k % (r.val - 1))).val)
    n _ rfl (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [kernel.inverse_matrix_loop.body, e])
  simp only [kernel.inverse_matrix_loop.body, e, bind_tc_ok]
  have := Nat.div_le_self k.val (r.val - 1)
  have := Nat.mod_le k.val (r.val - 1)
  step as ⟨a, ha⟩
  step as ⟨b, hb'⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨s, hs⟩
  step as ⟨g, hg⟩
  have := Nat.mod_lt (generator r.val ^ s.val) (show 0 < r.val by omega)
  step as ⟨x5, h5⟩
  step as ⟨x6, h6⟩
  step as ⟨x7, h7⟩
  have := Nat.mod_lt (w.val ^ x6.val) (show 0 < p.val by omega)
  step as ⟨x8, h8⟩
  step as ⟨x9, h9⟩
  step as ⟨x10, h10⟩
  step as ⟨x11, h11⟩
  step as ⟨x12, h12⟩
  step as ⟨x13, h13⟩
  step as ⟨v', hv'⟩
  refine ⟨_, _, ?_, rfl, hv'⟩
  have : NeZero p.val := ⟨by omega⟩
  rw [h13, ← ZMod.val_natCast]
  congr 1
  have e9 : (x9.val : ZMod p.val) = (w.val : ZMod p.val) ^ x6.val - 1 := by
    have : x9.val + 1 = x7.val + p.val := by omega
    have e : ((x9.val + 1 : ℕ) : ZMod p.val) = ((x7.val + p.val : ℕ) : ZMod p.val) := by rw [this]
    push_cast at e
    rw [ZMod.natCast_self, h7, ZMod.natCast_mod, Nat.cast_pow] at e
    linear_combination e
  rw [Nat.cast_mul, h10, ZMod.natCast_mod, e9, h12, ZMod.natCast_zmod_val, h11, cast64, h6, cast64, h5, hg, hs, hb', hd, ha, hc,
    inverseAxis]

/-- The test of primitive, on numbers. -/
def Prim (odd : List ℕ) (m p w : ℕ) : Bool := w ^ (m / 2) % p != 1 && odd.all fun r => w ^ (m / r) % p != 1

@[step] theorem primitive_spec (w : U64) (odd : Slice Usize) (m p : U64) (hp : 1 < p.val) (ho : ∀ r ∈ odd.val, 0 < r.val) :
    kernel.primitive w odd m p ⦃ b => b = Prim (odd.val.map (·.val)) m.val p.val w.val ⦄ := by
  unfold kernel.primitive kernel.primitive_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_mono (all_loop _ (fun f => w.val ^ (m.val / odd.val[f]!.val) % p.val ≠ 1) _ _ _ (by simp)
    (fun f it it' x _ hf e => ?_) (fun it it' x e => by simp [kernel.primitive_loop.body, e])) fun b hb => ?_
  · simp only [kernel.primitive_loop.body, e, bind_tc_ok]
    have hf' : f.val < odd.val.length := by simpa using hf
    step as ⟨r, hr⟩
    have := ho r (by rw [hr]; simp)
    step as ⟨r1, hr1⟩
    have := cast64 r
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, UScalar.eq_equiv]
    rw [hy, hq, hr1, cast64, hr]
    simp [hf']
  · rw [Bool.eq_iff_iff, hb]
    simp only [Prim, Bool.and_eq_true, bne_iff_ne, ne_eq, UScalar.eq_equiv, List.all_map, List.all_eq_true, Function.comp]
    rw [hi1, hi]
    refine and_congr (by simp) ⟨fun h r hr => ?_, fun h f _ hf => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hr
      simpa [hf] using h f (by simp) (by simpa using hf)
    · have hf' : f < odd.val.length := by simpa using hf
      simpa [hf'] using h _ (List.getElem_mem hf')

theorem first_root_spec (odd : Slice Usize) (m p : U64) (g : ℕ) (hp : 1 < p.val) (hm : 0 < m.val) (ho : ∀ r ∈ odd.val, 0 < r.val)
    (h2 : 2 ≤ g) (hg : g < 100) (hy : Prim (odd.val.map (·.val)) m.val p.val (g ^ ((p.val - 1) / m.val) % p.val) = true)
    (hn : ∀ k < g, 2 ≤ k → Prim (odd.val.map (·.val)) m.val p.val (k ^ ((p.val - 1) / m.val) % p.val) = false) :
    kernel.first_root odd m p ⦃ w => w.val = g ^ ((p.val - 1) / m.val) % p.val ⦄ := by
  unfold kernel.first_root
  have : kernel.first_root_loop odd m p 2#u64 ⦃ x => x.val = g ⦄ := by
    unfold kernel.first_root_loop
    refine loop.spec_decr_nat (fun x => g - x.val) (fun x => 2 ≤ x.val ∧ x.val ≤ g) _ _ _ ?_ ⟨by simp, by simpa using h2⟩
    rintro x ⟨h1, h3⟩
    unfold kernel.first_root_loop.body
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨b, hb⟩
    rw [hi2, hi1, hi] at hb
    by_cases c : x.val = g
    · rw [c, hy] at hb
      simp [hb, c]
    · rw [hn _ (by omega) h1] at hb
      simp only [hb, Bool.false_eq_true, if_false]
      step as ⟨y, hy⟩
      omega
  step with this as ⟨x, hx⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi2, hi1, hi, hx]

/-- The tables for the root w of order m = 512 times the odd primes. -/
structure IsTables (t : kernel.Tables) {p : ℕ} (os : List ℕ) (m : ℕ) (w : ZMod p) : Prop where
  psi : t.psi.val = (w ^ (m / 512)).val
  omega : t.omega.val.length = os.length ∧ ∀ f < os.length, t.omega.val[f]!.val = (w ^ (m / os[f]!)).val
  twiddles : t.twiddles.val.length = 256 ∧ ∀ i < 256, t.twiddles.val[i]!.val = (Digest.Transform.zeta (w ^ (m / 512)) i).val
  inverses : t.inverse_twiddles.val.length = 256 ∧
    ∀ i < 256, t.inverse_twiddles.val[i]!.val = (Digest.Transform.zeta (w ^ (m / 512)) i)⁻¹.val
  forward : t.forward.val.length = os.length ∧ ∀ f < os.length, t.forward.val[f]!.val.length = (os[f]! - 1) * (os[f]! - 1) ∧
    ∀ k < (os[f]! - 1) * (os[f]! - 1), t.forward.val[f]!.val[k]!.val =
      (forwardAxis os[f]! (w ^ (m / os[f]!)) (k / (os[f]! - 1)) (k % (os[f]! - 1))).val
  backward : t.inverse.val.length = os.length ∧ ∀ f < os.length, t.inverse.val[f]!.val.length = (os[f]! - 1) * (os[f]! - 1) ∧
    ∀ k < (os[f]! - 1) * (os[f]! - 1), t.inverse.val[f]!.val[k]!.val =
      (inverseAxis os[f]! (w ^ (m / os[f]!)) (k / (os[f]! - 1)) (k % (os[f]! - 1))).val
  row : t.inverse_row.val = (256 : ZMod p)⁻¹.val

theorem get_push {T : Type} [Inhabited T] {l : List T} {x : T} {P : ℕ → T → Prop} (h : ∀ j < l.length, P j l[j]!)
    (hx : P l.length x) : ∀ j < l.length + 1, P j (l ++ [x])[j]! := by
  intro j hj
  by_cases c : j < l.length
  · have := h j c
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c, ← List.getElem!_eq_getElem?_getD]
  · obtain rfl : j = l.length := by omega
    simpa using hx

/-- The list has k values, which meet P. -/
def Filled {T : Type} [Inhabited T] (l : List T) (k : ℕ) (P : ℕ → T → Prop) : Prop := l.length = k ∧ ∀ j < k, P j l[j]!
theorem Filled.push {T : Type} [Inhabited T] {l l' : List T} {k : ℕ} {P : ℕ → T → Prop} {x : T} (h : Filled l k P) (hx : P k x)
    (e : l' = l ++ [x]) : Filled l' (k + 1) P := by
  obtain ⟨rfl, h⟩ := h
  subst e
  exact ⟨by simp, get_push h hx⟩
theorem Filled.nil {T : Type} [Inhabited T] (P : ℕ → T → Prop) : Filled [] 0 P := ⟨rfl, by simp⟩

theorem val_pow {p : ℕ} [NeZero p] (a e : ℕ) : a ^ e % p = ((a : ZMod p) ^ e).val := by
  rw [← Nat.cast_pow, ZMod.val_natCast]

theorem Tables.new_spec (odd : Slice Usize) (p : U64) (os : List ℕ) (m g : ℕ) (hos : odd.val.map (·.val) = os)
    (hlen : os.length ≤ 3) (ho : ∀ r ∈ os, 1 < r ∧ r ≤ 11) (hm : m = 512 * os.prod) (hp : p.val.Prime) (hp' : 100 < p.val)
    (hp2 : p.val < 2 ^ 30) (h1 : p.val % m = 1) (h2 : 2 ≤ g) (hg : g < 100) (hy : Prim os m p.val (g ^ ((p.val - 1) / m) % p.val) = true)
    (hn : ∀ k < g, 2 ≤ k → Prim os m p.val (k ^ ((p.val - 1) / m) % p.val) = false) :
    kernel.Tables.new odd p ⦃ t => IsTables t os m ((g : ZMod p.val) ^ ((p.val - 1) / m)) ⦄ := by
  have : NeZero p.val := ⟨by omega⟩
  have : Fact p.val.Prime := ⟨hp⟩
  have hl : odd.val.length = os.length := by rw [← hos]; simp
  have hget (f : ℕ) (hf : f < os.length) : odd.val[f]!.val = os[f]! := by subst hos; simp at hf; simp [hf]
  have hin (f : ℕ) (hf : f < os.length) : 1 < os[f]! ∧ os[f]! ≤ 11 := ho _ (by simp [hf])
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (by norm_num) (List.prod_pos fun r hr => by have := ho r hr; omega)
  set w : ZMod p.val := (g : ZMod p.val) ^ ((p.val - 1) / m) with hw
  have hg0 : (g : ZMod p.val) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
  have hwm : w ^ m = 1 := by
    have : m ∣ p.val - 1 := by
      have := Nat.div_add_mod p.val m
      exact ⟨p.val / m, by omega⟩
    rw [hw, ← pow_mul, Nat.div_mul_cancel this, ZMod.pow_card_sub_one_eq_one hg0]
  have hroot (f : ℕ) (hf : f < os.length) : (w ^ (m / os[f]!)) ^ os[f]! = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel, hwm]
    exact hm ▸ Dvd.dvd.mul_left (List.dvd_prod (by simp [hf])) _
  unfold kernel.Tables.new
  have l0 : kernel.Tables.new_loop0 { start := 0#usize, «end» := Slice.len odd } odd 512#u64 ⦃ x => x.val = m ⦄ := by
    unfold kernel.Tables.new_loop0
    refine index_loop _ (fun k x => x.val = 512 * (os.take k).prod ∧ x.val ≤ 512 * 11 ^ k) _ _ _ _ (by simp) (by simp)
      (fun f it it' x hf e hx => ?_) (fun it it' x e hx => ?_)
    · have hf' : f.val < os.length := by simpa [hl] using hf
      simp only [kernel.Tables.new_loop0.body, e, bind_tc_ok]
      step as ⟨r, hr⟩
      have er : r.val = os[f.val]! := by rw [← hget _ hf', hr]; simp [hl, hf']
      step as ⟨r1, hr1⟩
      have := cast64 r
      have := hin _ hf'
      have h3 : 11 ^ f.val ≤ 11 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : x.val * r1.val ≤ 512 * 11 ^ f.val * 11 := Nat.mul_le_mul hx.2 (by simp only [hr1]; omega)
      step as ⟨y, hy⟩
      refine ⟨y, rfl, ?_, by rw [hy, pow_succ]; omega⟩
      rw [hy, hx.1, List.prod_take_succ _ _ hf', hr1, cast64, er]
      simp [hf', mul_assoc]
    · simp only [kernel.Tables.new_loop0.body, e, bind_tc_ok]
      refine ⟨x, rfl, ?_⟩
      rw [hx.1, hm, List.take_of_length_le (by simp [hl])]
  step with l0 as ⟨mm, hmm⟩
  step as ⟨i1, hi1⟩
  step
  step with first_root_spec odd mm p g (by omega) (by omega) (fun r hr => by
    have := ho r.val (hos ▸ List.mem_map_of_mem hr); omega) h2 hg (by rw [hos, hmm]; exact hy) (by rw [hos, hmm]; exact hn) as ⟨rt, hrt⟩
  have ert : (rt.val : ZMod p.val) = w := by rw [hrt, ZMod.natCast_mod, Nat.cast_pow, hmm]
  step as ⟨i2, hi2⟩
  step as ⟨psi, hpsi⟩
  have epsi : psi.val = (w ^ (m / 512)).val := by rw [hpsi, val_pow, ert, hi2, hmm]
  have cpsi : (psi.val : ZMod p.val) = w ^ (m / 512) := by rw [epsi, ZMod.natCast_zmod_val]
  let T1 (i : ℕ) (x : U64) : Prop := x.val = (Digest.Transform.zeta (w ^ (m / 512)) i).val
  let T2 (i : ℕ) (x : U64) : Prop := x.val = (Digest.Transform.zeta (w ^ (m / 512)) i)⁻¹.val
  have l1 : kernel.Tables.new_loop1 { start := 0#usize, «end» := kernel.ROW } p psi (alloc.vec.Vec.new U64) (alloc.vec.Vec.new U64)
      ⦃ x => Filled x.1.val 256 T1 ∧ Filled x.2.val 256 T2 ⦄ := by
    unfold kernel.Tables.new_loop1
    refine index_loop _ (fun k x => Filled x.1.val k T1 ∧ Filled x.2.val k T2) _ _ _ _ (by simp) ⟨.nil _, .nil _⟩
      (fun f it it' ⟨a, b⟩ hf e ⟨ha, hb⟩ => ?_) (fun it it' ⟨a, b⟩ e hx => ?_)
    · have hf' : f.val < 256 := by simpa [kernel.ROW] using hf
      have a1 : a.val.length = f.val := ha.1
      have b1 : b.val.length = f.val := hb.1
      simp only [kernel.Tables.new_loop1.body, e, bind_tc_ok]
      step as ⟨x1, h1⟩
      step as ⟨x2, h2⟩
      step as ⟨x3, h3⟩
      step as ⟨z, hz⟩
      have ez : z.val = (Digest.Transform.zeta (w ^ (m / 512)) f.val).val := by
        rw [hz, val_pow, cpsi, h3, h2, cast64, h1, Nat.mod_eq_of_lt hf', Digest.Transform.zeta]
        congr 2; omega
      step as ⟨a', ha'⟩
      step as ⟨y, hy⟩
      step as ⟨b', hb'⟩
      exact ⟨(a', b'), rfl, ha.push ez ha', hb.push (by rw [ez, ZMod.natCast_zmod_val] at hy; exact hy) hb'⟩
    · simp only [kernel.Tables.new_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa [kernel.ROW] using hx⟩
  step with l1 as ⟨tw, itw, htw, hitw⟩
  let P1 (f : ℕ) (x : U64) : Prop := x.val = (w ^ (m / os[f]!)).val
  let P2 (f : ℕ) (v : alloc.vec.Vec U64) : Prop := v.val.length = (os[f]! - 1) * (os[f]! - 1) ∧
    ∀ k < (os[f]! - 1) * (os[f]! - 1), v.val[k]!.val = (forwardAxis os[f]! (w ^ (m / os[f]!)) (k / (os[f]! - 1)) (k % (os[f]! - 1))).val
  let P3 (f : ℕ) (v : alloc.vec.Vec U64) : Prop := v.val.length = (os[f]! - 1) * (os[f]! - 1) ∧
    ∀ k < (os[f]! - 1) * (os[f]! - 1), v.val[k]!.val = (inverseAxis os[f]! (w ^ (m / os[f]!)) (k / (os[f]! - 1)) (k % (os[f]! - 1))).val
  have l2 : kernel.Tables.new_loop2 { start := 0#usize, «end» := Slice.len odd } odd p mm rt (alloc.vec.Vec.new U64)
      (alloc.vec.Vec.new (alloc.vec.Vec U64)) (alloc.vec.Vec.new (alloc.vec.Vec U64))
      ⦃ x => Filled x.1.val os.length P1 ∧ Filled x.2.1.val os.length P2 ∧ Filled x.2.2.val os.length P3 ⦄ := by
    unfold kernel.Tables.new_loop2
    refine index_loop _ (fun k x => Filled x.1.val k P1 ∧ Filled x.2.1.val k P2 ∧ Filled x.2.2.val k P3) _ _ _ _ (by simp)
      ⟨.nil _, .nil _, .nil _⟩ (fun f it it' ⟨a, b, c⟩ hf e ⟨ha, hb, hc⟩ => ?_) (fun it it' ⟨a, b, c⟩ e hx => ?_)
    · have hf' : f.val < os.length := by simpa [hl] using hf
      have a1 : a.val.length = f.val := ha.1
      have b1 : b.val.length = f.val := hb.1
      have c1 : c.val.length = f.val := hc.1
      have er : (odd.val[f.val]'(by omega)).val = os[f.val]! := by rw [← hget _ hf']; simp [hl, hf']
      simp only [kernel.Tables.new_loop2.body, e, bind_tc_ok]
      have := hin _ hf'
      step as ⟨r, hr⟩
      rw [← hr] at er
      step as ⟨r1, hr1⟩
      have : r1.val ≠ 0 := by rw [hr1, cast64]; omega
      step as ⟨q, hq⟩
      step as ⟨z, hz⟩
      have ez : z.val = (w ^ (m / os[f.val]!)).val := by rw [hz, val_pow, ert, hq, hr1, cast64, hmm, er]
      have cz : (z.val : ZMod p.val) = w ^ (m / os[f.val]!) := by rw [ez, ZMod.natCast_zmod_val]
      step as ⟨a', ha'⟩
      step as ⟨r2, hr2⟩
      obtain rfl : r = r2 := hr.trans hr2.symm
      step as ⟨v, v1, v2⟩
      step as ⟨b', hb'⟩
      step as ⟨r3, hr3⟩
      obtain rfl : r = r3 := hr.trans hr3.symm
      step as ⟨u, u1, u2⟩
      step as ⟨c', hc'⟩
      rw [er] at v1 v2 u1
      rw [er, cz] at u2
      exact ⟨(a', b', c'), rfl, ha.push ez ha', hb.push ⟨v1, fun k hk => by
        rw [v2 k hk, val_pow, cz, forwardAxis, ← pow_eq_pow_mod _ (hroot _ hf')]⟩ hb', hc.push ⟨u1, u2⟩ hc'⟩
    · simp only [kernel.Tables.new_loop2.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa [hl] using hx⟩
  step with l2 as ⟨om, fw, iv, h5, h6, h7⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  refine ⟨epsi, h5, htw, hitw, h6, h7, ?_⟩
  rw [hi5, hi4, cast64]
  simp [kernel.ROW]

end Refine.GraupelFhe
