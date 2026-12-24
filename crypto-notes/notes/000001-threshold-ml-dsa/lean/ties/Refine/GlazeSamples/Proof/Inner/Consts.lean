import Refine.GlazeSamples.Proof.Inner.Powers
/-! # The tables -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Finset
open Refine.Moulin.Slots (brv)
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem paired_spec (x : E) : inner.primes.paired x ⦃ r => ∀ k < 8, half r k = x.val[k]!.val ⦄ := by
  unfold inner.primes.paired inner.primes.paired_loop
  refine count_loop _ 4 (fun n (s : Two) => ∀ j < n, s.val[j]!.val = x.val[2 * j]!.val + x.val[2 * j + 1]!.val * 2 ^ 32) _ _ 0#usize (Nat.zero_le _)
    (fun k c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · intro s k hk inv
    simp only [inner.primes.paired_loop.body, if_pos (show k < 4#usize by scalar_tac), lift, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨a, ea⟩
    step as ⟨i', ei'⟩
    step as ⟨j, ej⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    have la : a.val < 2 ^ 32 := by scalar_tac
    have lb : b.val < 2 ^ 32 := by scalar_tac
    have ec : c.val = b.val * 2 ^ 32 := by rw [ec, wide_val, Nat.shiftLeft_eq, U64.size_eq]; omega
    have eo : (UScalar.cast .U64 a ||| c).val = a.val + b.val * 2 ^ 32 := by
      rw [Scalar.or_high (k := 32) (by rw [wide_val]; exact la) ec, wide_val]
    step as ⟨t, et⟩
    step as ⟨k1, ek⟩
    refine ⟨_, _, rfl, ek, fun m hm => ?_⟩
    rw [et, Array.set_val_eq, at_set]
    split
    · rename_i c
      rw [eo, c.1, ea, eb, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
      simp only [ei, ej, ei']
    · rename_i c
      exact inv m (by by_contra d; exact c ⟨by omega, by simpa using hk⟩)
  · intro s k hk inv
    simp only [inner.primes.paired_loop.body, if_neg (show ¬ k < 4#usize by scalar_tac)]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    have a : x.val[2 * (j / 2)]!.val < 2 ^ 32 := by scalar_tac
    have b : x.val[2 * (j / 2) + 1]!.val < 2 ^ 32 := by scalar_tac
    rw [half, inv _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one j with c | c
    · have e : 2 * (j / 2) = j := by omega
      rw [e] at a b ⊢; rw [c]; omega
    · have e : 2 * (j / 2) + 1 = j := by omega
      rw [e] at b ⊢; rw [c]; omega

theorem root_at (k : Usize) (h : k.val < 8) : Array.index_usize inner.primes.ROOTS k ⦃ r => r.val = rootOf ⟨k.val, h⟩ ⦄ :=
  spec_mono (Array.index_usize_spec _ k (by simpa using h)) fun r e => by
    have : ∀ k : Fin 8, inner.primes.ROOTS.val[k.val]!.val = rootOf k := by unfold inner.primes.ROOTS; decide
    rw [← this ⟨k.val, h⟩, e, getElem!_pos _ _ (by simpa using h)]
theorem reversed (k : U8) : core.num.U8.reverse_bits k ⦃ r => r.val = brv k.val ⦄ := by
  have : ∀ i < 256, (BitVec.ofNat 8 i).reverse.toNat = brv i := by decide +kernel
  unfold core.num.U8.reverse_bits
  have h := this k.val (by scalar_tac)
  rw [show BitVec.ofNat 8 k.val = k.bv by simp] at h
  exact spec_ok _ |>.2 h
theorem rho_ne (k : Fin 8) (n : ℕ) : rho k ^ n ≠ 0 := pow_ne_zero _ fun h => by
  have := congrFun rho_half k
  rw [Pi.pow_apply, h] at this
  simp at this
/-- Words below the primes that hold these residues, up to lane n. -/
def Upto (n : ℕ) (w : Std.Array U64 8#usize) (u : W) : Prop := ∀ k : Fin 8, k.val < n → w.val[k.val]!.val < P k ∧ (w.val[k.val]!.val : ZMod (P k)) = u k
theorem Upto.set {w u} {k : Usize} (hk : k.val < 8) (h : Upto k.val w u) {v : U64} (lt : v.val < P ⟨k.val, hk⟩) (e : (v.val : ZMod (P ⟨k.val, hk⟩)) = u ⟨k.val, hk⟩) :
    Upto (k.val + 1) (w.set k v) u := fun j hj => by
  rw [Array.set_val_eq, at_set]
  split
  · rename_i c
    obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext c.1
    exact ⟨lt, e⟩
  · rename_i c
    exact h j (by by_contra d; exact c ⟨by omega, by simpa using hk⟩)

theorem turn_spec (neg : Bool) (m : Usize) (hm : m.val < 256) (w : Std.Array U64 8#usize) :
    inner.primes.turns_loop0_loop0 neg m w 0#usize ⦃ r => Upto 8 r (if neg then -rho ^ brv m.val else rho ^ brv m.val) ⦄ := by
  unfold inner.primes.turns_loop0_loop0
  refine count_loop _ 8 (fun n s => Upto n s (if neg then -rho ^ brv m.val else rho ^ brv m.val)) _ _ 0#usize (Nat.zero_le _)
    (fun k c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · intro s k hk inv
    simp only [inner.primes.turns_loop0_loop0.body, if_pos (show k < 8#usize by scalar_tac), lift, bind_tc_ok]
    have pl := P_lt ⟨k.val, hk⟩
    refine spec_bind (root_at k hk) fun a ea => spec_bind (reversed _) fun b eb => spec_bind (prime_at k hk) fun p ep => ?_
    have wp : (UScalar.cast .U64 p).val = P ⟨k.val, hk⟩ := (wide_val p).trans ep
    refine spec_bind (power_spec _ _ _ (by omega) (by omega)) fun x ⟨lx, ex⟩ => ?_
    have eb : (UScalar.cast .U64 b).val = brv m.val := by
      rw [show (UScalar.cast .U64 b).val = b.val by scalar_tac, eb, UScalar.cast_val_eq]; congr 1; exact Nat.mod_eq_of_lt (by simpa using hm)
    rw [wide_val a, ea, eb] at ex
    have ex : (x.val : ZMod (P ⟨k.val, hk⟩)) = rho ⟨k.val, hk⟩ ^ brv m.val := by
      revert ex; generalize (UScalar.cast .U64 p).val = q at wp; subst wp; exact id
    rw [wp] at lx
    step as ⟨y, back, ey, eback⟩
    cases neg
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok] at inv ⊢
      step as ⟨k1, ek⟩
      exact ⟨_, _, rfl, ek, eback ▸ inv.set hk lx ex⟩
    · simp only [if_true, bind_assoc] at inv ⊢
      refine spec_bind (prime_at k hk) fun p' ep' => ?_
      step as ⟨z, ez⟩
      have ez : z = x := by rw [ez]; simp [eback]
      subst ez
      have wp' := (wide_val p').trans ep'
      step as ⟨d, ed⟩
      step as ⟨t, et⟩
      step as ⟨k1, ek⟩
      have pos : z.val ≠ 0 := fun c => rho_ne _ _ (by rw [← ex, c, Nat.cast_zero])
      refine ⟨_, _, rfl, ek, ?_⟩
      have : t = s.set k d := by rw [et, eback]; exact Std.Array.ext _ _ (by simp)
      rw [this]
      refine inv.set hk (by omega) ?_
      rw [ed, wp', Nat.cast_sub lx.le, ZMod.natCast_self, ex, zero_sub]; rfl
  · intro s k hk inv
    simp only [inner.primes.turns_loop0_loop0.body, if_neg (show ¬ k < 8#usize by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩
theorem turns_spec (neg : Bool) : inner.primes.turns neg ⦃ t => ∀ m < 256, IsFactor t.val[m]! (if neg then -rho ^ brv m else rho ^ brv m) ⦄ := by
  unfold inner.primes.turns inner.primes.turns_loop0
  refine count_loop _ 256 (fun n (s : Std.Array inner.primes.Factor 256#usize) => ∀ m < n, IsFactor s.val[m]! (if neg then -rho ^ brv m else rho ^ brv m))
    _ _ 0#usize (Nat.zero_le _) (fun k c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · intro s m hm inv
    have d := degree_val
    simp only [inner.primes.turns_loop0.body, if_pos (show m < params.DEGREE by scalar_tac)]
    refine spec_bind (turn_spec neg m hm _) fun w hw => spec_bind (factor_spec w fun k => hw k k.2) fun f hf => ?_
    step as ⟨t, et⟩
    step as ⟨k1, ek⟩
    refine ⟨_, _, rfl, ek, fun j hj => ?_⟩
    rw [et, Array.set_val_eq, at_set]
    split
    · rename_i c; rw [c.1]; exact hf
    · rename_i c; exact inv j (by by_contra d; exact c ⟨by omega, by simpa using hm⟩)
  · intro s m hm inv
    have d := degree_val
    simp only [inner.primes.turns_loop0.body, if_neg (show ¬ m < params.DEGREE by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩
theorem forward_table : inner.primes.FORWARD ⦃ t => ∀ m < 256, IsFactor t.val[m]! (rho ^ brv m) ⦄ := by
  unfold inner.primes.FORWARD; exact turns_spec false
theorem backward_table : inner.primes.BACKWARD ⦃ t => ∀ m < 256, IsFactor t.val[m]! (-rho ^ brv m) ⦄ := by
  unfold inner.primes.BACKWARD; exact turns_spec true

theorem below_spec (k : Usize) (hk : k.val < 8) (p b : U64) (hp : p.val = P ⟨k.val, hk⟩) (hb : b.val = 256) :
    inner.primes.constant_loop0_loop0 k p 0#usize b ⦃ r => (r.val : ZMod (P ⟨k.val, hk⟩)) = (256 * others ⟨k.val, hk⟩ : ℕ) ⦄ := by
  unfold inner.primes.constant_loop0_loop0
  have pl := P_lt ⟨k.val, hk⟩
  refine loop.spec_decr_nat (fun s => 8 - s.1.val) (fun s => s.1.val ≤ 8 ∧ s.2.val < 2 ^ 27 ∧ (s.2.val : ZMod (P ⟨k.val, hk⟩)) =
    256 * ∏ j ∈ range s.1.val, if h : j < 8 ∧ j ≠ k.val then (P ⟨j, h.1⟩ : ZMod (P ⟨k.val, hk⟩)) else 1) _ _ _ ?_ ⟨by simp, by simp [hb], by simp [hb]⟩
  rintro ⟨j, x⟩ ⟨hj, hx, inv⟩
  dsimp only at hj hx inv
  simp only [inner.primes.constant_loop0_loop0.body]
  split
  · rename_i c
    have c : j.val < 8 := by scalar_tac
    have : (if j != k then (do let i ← Array.index_usize inner.primes.PRIMES j; let i1 ← lift (UScalar.cast .U64 i); let i2 ← x * i1; i2 % p) else ok x) ⦃ r =>
        r.val < 2 ^ 27 ∧ (r.val : ZMod (P ⟨k.val, hk⟩)) = x.val * if h : j.val < 8 ∧ j.val ≠ k.val then (P ⟨j.val, h.1⟩ : ZMod (P ⟨k.val, hk⟩)) else 1 ⦄ := by
      split
      · rename_i ne
        have ne : j.val ≠ k.val := fun e => by simp [UScalar.eq_of_val_eq e] at ne
        refine spec_bind (prime_at j c) fun q eq => ?_
        have wq := (wide_val q).trans eq
        have := P_lt ⟨j.val, c⟩
        have : x.val * (UScalar.cast .U64 q).val < 2 ^ 54 := by rw [wq]; nlinarith
        simp only [lift, bind_tc_ok]
        step as ⟨y, ey⟩
        step as ⟨z, ez⟩
        refine ⟨by have := Nat.mod_lt y.val (show 0 < p.val by omega); omega, ?_⟩
        rw [ez, hp, ZMod.natCast_mod, ey, wq, dif_pos ⟨c, ne⟩, Nat.cast_mul]
      · rename_i e
        have e : j.val = k.val := by simpa using e
        exact (spec_ok _).2 ⟨hx, by rw [dif_neg (by simp [e]), mul_one]⟩
    refine spec_bind this fun y ⟨ly, ey⟩ => ?_
    step as ⟨j1, ej⟩
    refine ⟨by omega, ly, ?_, by omega⟩
    rw [ej, prod_range_succ, ey, inv, mul_assoc]
  · rename_i c
    have c : j.val = 8 := by scalar_tac
    refine (spec_ok _).2 ?_
    show (x.val : ZMod (P ⟨k.val, hk⟩)) = _
    rw [inv, c, others, prod_range, Nat.cast_mul, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ ⟨k.val, hk⟩), dif_neg (by simp), one_mul]
    congr 1
    exact prod_congr rfl fun i hi => dif_pos ⟨i.2, fun e => (mem_erase.1 hi).1 (Fin.ext e)⟩
theorem constant_spec (shift : U64) (scaled : Bool) :
    inner.primes.constant shift scaled ⦃ r => Upto 8 r (if scaled then scale * 2 ^ shift.val else 2 ^ shift.val) ⦄ := by
  unfold inner.primes.constant inner.primes.constant_loop0
  refine count_loop _ 8 (fun n s => Upto n s (if scaled then scale * 2 ^ shift.val else 2 ^ shift.val)) _ _ 0#usize (Nat.zero_le _)
    (fun k c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · intro s k hk inv
    simp only [inner.primes.constant_loop0.body, if_pos (show k < 8#usize by scalar_tac), lift, bind_tc_ok]
    have pl := P_lt ⟨k.val, hk⟩
    refine spec_bind (prime_at k hk) fun p ep => ?_
    have wp : (UScalar.cast .U64 p).val = P ⟨k.val, hk⟩ := (wide_val p).trans ep
    generalize UScalar.cast .U64 p = q at wp
    refine spec_bind (below_spec k hk q _ wp (by rw [UScalar.cast_val_eq, degree_val]; rfl)) fun b eb => ?_
    refine spec_bind (power_spec _ _ _ (by omega) (by omega)) fun x ⟨lx, ex⟩ => ?_
    have ex : (x.val : ZMod (P ⟨k.val, hk⟩)) = 2 ^ shift.val := by
      revert ex; generalize q.val = q at wp; subst wp; intro h; exact h.trans (by simp)
    have : (if scaled then (do let i3 ← q - 2#u64; inner.primes.power b i3 q) else ok 1#u64) ⦃ r =>
        r.val < q.val ∧ (r.val : ZMod (P ⟨k.val, hk⟩)) = if scaled then scale ⟨k.val, hk⟩ else 1 ⦄ := by
      split
      · step as ⟨e, ee⟩
        refine spec_mono (power_spec _ _ _ (by omega) (by omega)) fun r ⟨lr, er⟩ => ⟨lr, ?_⟩
        have er : (r.val : ZMod (P ⟨k.val, hk⟩)) = b.val ^ e.val := by revert er; generalize q.val = q at wp; subst wp; exact id
        rw [er, eb, scale]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_succ, ee, wp]
        exact (congrArg _ (by omega)).trans (ZMod.pow_card_sub_one_eq_one (below_ne _))
      · exact (spec_ok _).2 ⟨by simp; omega, by simp⟩
    refine spec_bind this fun y ⟨ly, ey⟩ => ?_
    have : x.val * y.val < 2 ^ 54 := by nlinarith
    step as ⟨z, ez⟩
    step as ⟨v, ev⟩
    step as ⟨t, et⟩
    step as ⟨k1, ek⟩
    refine ⟨_, _, rfl, ek, et ▸ inv.set hk (by rw [ev, wp]; exact Nat.mod_lt _ (by omega)) ?_⟩
    rw [ev, wp, ZMod.natCast_mod, ez, Nat.cast_mul, ex, ey]
    cases scaled <;> simp [mul_comm]
  · intro s k hk inv
    simp only [inner.primes.constant_loop0.body, if_neg (show ¬ k < 8#usize by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩
theorem plain_table : inner.primes.PLAIN ⦃ t => IsFactor t.val[0]! 1 ∧ IsFactor t.val[1]! (2 ^ 32) ⦄ := by
  unfold inner.primes.PLAIN
  exact spec_bind (constant_spec _ _) fun a ha => spec_bind (factor_spec a fun k => ha k k.2) fun f hf =>
    spec_bind (constant_spec _ _) fun b hb => spec_bind (factor_spec b fun k => hb k k.2) fun g hg => (spec_ok _).2 ⟨by simpa using hf, by simpa using hg⟩
theorem scaled_table : inner.primes.SCALED ⦃ t => IsFactor t.val[0]! scale ∧ IsFactor t.val[1]! (scale * 2 ^ 32) ⦄ := by
  unfold inner.primes.SCALED
  exact spec_bind (constant_spec _ _) fun a ha => spec_bind (factor_spec a fun k => ha k k.2) fun f hf =>
    spec_bind (constant_spec _ _) fun b hb => spec_bind (factor_spec b fun k => hb k k.2) fun g hg => (spec_ok _).2 ⟨by simpa using hf, by simpa using hg⟩
theorem words_table : inner.primes.WORDS ⦃ t => ∀ j < 6, Paired 1 t.val[j]! (2 ^ (32 * j)) ⦄ := by
  unfold inner.primes.WORDS inner.primes.words inner.primes.words_loop
  refine count_loop _ 6 (fun n (s : Std.Array Two 6#usize) => ∀ j < n, Paired 1 s.val[j]! (2 ^ (32 * j))) _ _ 0#usize (Nat.zero_le _)
    (fun k c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · intro s j hj inv
    simp only [inner.primes.words_loop.body, if_pos (show j < 6#usize by scalar_tac), lift, bind_tc_ok]
    have cj : (UScalar.cast .U64 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨i, ei⟩
    refine spec_bind (constant_spec _ _) fun a ha => spec_bind (factor_spec a fun k => ha k k.2) fun f hf => ?_
    step as ⟨x, ex⟩
    refine spec_bind (paired_spec x) fun y hy => ?_
    step as ⟨t, et⟩
    step as ⟨k1, ek⟩
    refine ⟨_, _, rfl, ek, fun m hm => ?_⟩
    rw [et, Array.set_val_eq, at_set]
    split
    · rename_i c
      intro k
      have e0 : x = f.val[0]! := by rw [ex, getElem!_pos _ _ (by simp)]
      rw [hy k k.2, e0, one_mul, c.1, ← cj, ← ei]
      exact ⟨(hf k).1, by simpa using (hf k).2.1⟩
    · rename_i c; exact inv m (by by_contra d; exact c ⟨by omega, by simpa using hj⟩)
  · intro s j hj inv
    simp only [inner.primes.words_loop.body, if_neg (show ¬ j < 6#usize by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩

end Refine.GlazeSamples.Inner.Own
