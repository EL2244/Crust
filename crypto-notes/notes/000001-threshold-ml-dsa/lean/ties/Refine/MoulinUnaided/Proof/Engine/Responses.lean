import Refine.MoulinUnaided.Proof.Engine.Verdict
import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinUnaided.Proof.Engine.Reply
import Refine.MoulinUnaided.Proof.Engine.Params
import Refine.MoulinUnaided.Proof.Program.Cells
/-! # src/engine/lattice.rs: responses and relations, value by value -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.lattice
variable {d n b : ℕ} {v : ℕ → O}

theorem size_coefs (hd : Stride d) (hv : ∀ k < n, In d (v k)) :
    (∀ k < n, size (v k) ≤ b) ↔ ∀ i < 16384 / d * n, |coefs d v i| ≤ b := by
  refine ⟨fun h i hi => coefs_le h hi, fun h k hk => Moulin.Engine.size_le_iff.2 fun i => ?_⟩
  by_cases big : 16384 ≤ i
  · rw [co_eq_zero _ big]; exact Nat.zero_le _
  by_cases dv : d ∣ i
  · obtain ⟨t, rfl⟩ := dv
    have ht : t < 16384 / d := by rcases hd with rfl | rfl | rfl <;> omega
    have := h (16384 / d * k + t) (by nlinarith)
    rw [coefs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht,
      Int.abs_eq_natAbs] at this
    exact_mod_cast this
  · rw [(In_iff hd.dvd).1 (hv k hk) i dv]; exact Nat.zero_le _
theorem short_elem (hd : Stride d) {l : List I64} {x} (h : Ints l (16384 / d * n) x) (small : ∀ i < 16384 / d * n, |x i| ≤ b) :
    Short l d n (elem d x) b :=
  ⟨⟨h.1, fun i hi => by rw [coefs_elem hd]; exact h.2 i hi⟩, fun k _ => in_elem hd x k,
    (size_coefs hd fun k _ => in_elem hd x k).2 fun i hi => by rw [coefs_elem hd]; exact small i hi⟩
theorem centred_eq {N : ℕ} (odd : N % 2 = 1) (x : ℤ) : (x : ZMod N).valMinAbs = Int.bmod x N := by
  have : NeZero N := ⟨by omega⟩
  rw [ZMod.valMinAbs_def_pos, Int.bmod_def, ← ZMod.val_intCast]
  split_ifs <;> omega
theorem coefs_on (hd : Stride d) (f : ℤ → ℤ) (i : ℕ) : coefs d (fun k => onCo f (v k)) i = f (coefs d v i) := by
  have : d * (i % (16384 / d)) < 16384 := by rcases hd with rfl | rfl | rfl <;> omega
  rw [coefs, co_onCo, if_pos this, coefs]
theorem wide {x : ℤ} (h : -1000000000000000000 ≤ x ∧ x ≤ 1000000000000000000) : |x| < 2 ^ 190 :=
  (abs_le.2 h).trans_lt (by norm_num)
theorem ask_ok {α ε : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) ⦃ r =>
    r = .Continue a ⦄ := spec.ret rfl
theorem ask_err {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) ⦃ r =>
    r = .Break (.Err e) ⦄ := spec.ret rfl
theorem pass_err {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame ε) (.Err e) ⦃ r => r = .Err e ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem later_get {α : Type} [Inhabited α] (l l' : List α) {j : ℕ} (h : j < l'.length) : (l ++ l')[l.length + j]! = l'[j]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos l' _ h, List.getElem_append_right (by omega)]; simp
theorem last_get {α : Type} [Inhabited α] {l : List α} {w : α} {Q : ℕ → α → Prop} {k i : ℕ} (hl : l.length = k) (hi : i < k + 1)
    (old : i < k → Q i l[i]!) (new : Q k w) : Q i (l ++ [w])[i]! := by
  by_cases e : i = k
  · subst e; rwa [show (l ++ [w])[i]! = w by rw [← hl]; simp]
  · rw [Prog.prefix_get (List.prefix_append l [w]) (by omega)]; exact old (by omega)
theorem ChIs.inside {ch γ} (h : ChIs ch γ) : In 128 γ := by
  obtain ⟨y, -, e, -⟩ := h
  rw [e]; exact In_poly (by norm_num) y
theorem took_at {D : Scene G} {l a n s} {f : Field G} (h : f.step = n) : (took D l a n s).V f = got D l a s f := if_pos h
/-- The answers in a reply: the sums less the offset. -/
def answered (T n : ℕ) (y : Bytes) (i : ℕ) : ℤ := sumsIn T 14 n y i - T * 2 ^ 13
theorem sums_range (T b n : ℕ) (y : Bytes) (i : ℕ) : 0 ≤ sumsIn T b n y i ∧ sumsIn T b n y i < 2 ^ (b + Nat.clog 2 T) := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  unfold sumsIn Wire.unpack
  by_cases hi : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]; exact_mod_cast Nat.mod_lt _ (by positivity)
  · rw [List.getD_eq_default _ _ (by simpa using hi)]; positivity
theorem clog_le {T : ℕ} (h : T ≤ 128) : Nat.clog 2 T ≤ 7 ∧ T ≤ 2 ^ Nat.clog 2 T :=
  ⟨(Nat.clog_le_iff_le_pow (by decide)).2 h, Nat.le_pow_clog (by decide) T⟩
theorem answered_le {T : ℕ} (h : T ≤ 128) (n y i) : |answered T n y i| ≤ (2 ^ (14 + Nat.clog 2 T) : ℕ) := by
  have := sums_range T 14 n y i
  have a : (T : ℤ) ≤ 2 ^ Nat.clog 2 T := by exact_mod_cast (clog_le h).2
  rw [answered, abs_le]; push_cast; rw [pow_add] at *; constructor <;> nlinarith

variable [X : Ext]
theorem check_is (a : error.Abort) (b : Bool) : error.check a b = ok (if b then .Ok () else .Err a) := by
  cases b <;> simp [error.check, ct.open]
theorem mask_bits : MASK_BITS = ok 13#u32 := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (show MASK_BITS ⦃ r => r = 13#u32 ⦄ by
    unfold MASK_BITS engine.params.RESPONSE_BITS; step as ⟨r, h⟩; scalar_tac)
  rw [e, h]
theorem shift_13 (x : I64) (h : 0 ≤ x.val ∧ x.val ≤ 128) : (x <<< 13#u32 : Result I64) ⦃ r => r.val = x.val * 2 ^ 13 ⦄ := by
  step as ⟨r, h1, _⟩
  rw [h1, Int.shiftLeft_eq]
  exact Int.bmod_eq_of_le_mul_two (by scalar_tac) (by scalar_tac)
theorem times_bound {x : ring.int192.I192} {a : ℕ} (hx : big x = a) (ha : a < 2 ^ 60) {k : Usize} (hk : k.val ≤ 128) :
    ring.int192.I192.mul_u64 x (UScalar.cast .U64 k) ⦃ r => big r = (a * k.val : ℕ) ⦄ :=
  spec_mono (mul_u64_spec x _) fun r hr => by
    rw [hr, hx, show (UScalar.cast .U64 k).val = k.val by scalar_tac, ← Nat.cast_mul, wrap_nat (by nlinarith)]
theorem relation_spec (hd : Stride d) {r r' m τ β} (h : Holds r m d n τ) (h' : Holds r' m d n β) (hn : n ≤ 64)
    (gap bound rest : ring.int192.I192) {g : ℤ} {a e N : ℕ} (hg : m = .Q2 ∧ g = Γ ∧ N = QK ∨ m = .Q3 ∧ g = Θ ∧ N = Q0) (eg : big gap = g)
    (ea : big bound = a) (ee : big rest = e) (small : a < 2 ^ 62 ∧ e < 2 ^ 62) :
    relation r r' gap bound rest ⦃ o => let x (k : ℕ) := cen N (τ k + β k)
      (o.2 = true ↔ ∀ k < n, Splits g (x k) a e) ∧ (o.2 = true → Short o.1.val d n (fun k => rounded g (x k)) a) ⦄ := by
  unfold relation
  rw [residues_clone, bind_tc_ok]
  refine spec_bind (holds_add hd h h' (within_refl m)) fun s hs => ?_
  have len : 16384 / d * n < 2 ^ 26 := by have : 16384 / d ≤ 16384 := Nat.div_le_self _ _; nlinarith
  have hN : value m = N ∧ N % 2 = 1 ∧ 0 < g := by
    rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨value_eq.2.1, by norm_num, by norm_num⟩
    · exact ⟨value_eq.2.2.1, by norm_num, by norm_num⟩
  have hg' : m = .Q2 ∧ big gap = Γ ∨ m = .Q3 ∧ big gap = Θ := by
    rcases hg with ⟨x, y, -⟩ | ⟨x, y, -⟩
    · exact .inl ⟨x, eg.trans y⟩
    · exact .inr ⟨x, eg.trans y⟩
  refine spec_mono (split_spec hs.res len gap bound rest hg'
    (by rw [ea, ee]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast small.1, Int.natCast_nonneg _, by exact_mod_cast small.2⟩)) fun o ⟨ints, iff⟩ => ?_
  have c (i) : Int.bmod (coefs d (fun k => τ k + β k) i) (value m) = coefs d (fun k => cen N (τ k + β k)) i := by
    rw [hN.1, ← centred_eq hN.2.1]; exact (coefs_on hd (fun c => (c : ZMod N).valMinAbs) i).symm
  have ix (k) (hk : k < n) : In d (cen N (τ k + β k)) := (hs.inside k hk).onCo hd.dvd (by simp)
  have ir (k) (hk : k < n) := in_rounded hd.dvd hN.2.2 (ix k hk)
  have r1 (i) : rnd (coefs d (fun k => cen N (τ k + β k)) i) g = coefs d (fun k => rounded g (cen N (τ k + β k))) i :=
    (coefs_on hd (rnd · g) i).symm
  have r2 (i) : coefs d (fun k => cen N (τ k + β k)) i - g * coefs d (fun k => rounded g (cen N (τ k + β k))) i =
      coefs d (fun k => cen N (τ k + β k) - g • rounded g (cen N (τ k + β k))) i := by simp only [coefs, co_sub, co_smul]
  simp only [c, eg, ea, ee, r1, r2, imp_and, forall_and] at ints iff
  rw [← size_coefs hd ir, ← size_coefs hd fun k hk => (ix k hk).sub hd.dvd ((ir k hk).smul hd.dvd g)] at iff
  exact ⟨by simp only [Splits, imp_and, forall_and]; exact iff, fun z => ⟨ints, ir, (iff.1 z).1⟩⟩
theorem read_response_spec (f : moulin_core.pack.Vector) (T : Usize) (hT : T.val ≤ 128) (hn : n ≤ 16384)
    (hf : formOf f = ⟨n, 14 + Nat.clog 2 T, 0⟩) (y : Slice U8) (fit : Fits [formOf f] (bytes y.val)) :
    read_response f y T ⦃ r => Ints r.1.val n (answered T n (bytes y.val)) ∧
      (r.2 = true ↔ ∀ i < n, |answered T n (bytes y.val) i| ≤ (4600 * T.val : ℕ)) ⦄ := by
  have c7 := (clog_le hT).1
  have e : f.count.val = n ∧ f.bits.val = 14 + Nat.clog 2 T := ⟨congrArg (·.count) hf, congrArg (·.bits) hf⟩
  have top := usize_big
  have hb' : (0 : ℤ) ≤ (4600 * T.val : ℕ) ∧ ((4600 * T.val : ℕ) : ℤ) < 2 ^ 190 :=
    ⟨Int.natCast_nonneg _, (le_abs_self _).trans_lt (wide (by omega))⟩
  unfold read_response read_response_loop
  refine spec_bind (Pack.read_words (by rw [hf]; exact ⟨by have := Nat.mul_le_mul hn (show 14 + Nat.clog 2 T ≤ 21 by omega); dsimp only; omega, by dsimp only; omega, by simp⟩) (by omega)
    (by simpa [Wire.len, bytes] using fit.1)) fun w hw => ?_
  have word (i) (hi : i < n) : i < w.val.length ∧ ((w.val[i]!).val : ℤ) = sumsIn T 14 n (bytes y.val) i := by
    have l : w.val.length = n := by simpa [nats, hf, Wire.Form.read, Wire.unpack] using congrArg List.length hw
    refine ⟨by omega, ?_⟩
    rw [sumsIn, show Wire.unpack (14 + Nat.clog 2 T) n (bytes y.val) = nats w.val by rw [hw, hf]; rfl,
      List.getD_eq_getElem _ _ (by simpa [nats, l] using hi), getElem!_pos _ _ (by omega)]; simp [nats]
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind bounds.2.2.2.1 fun B hB => spec_bind (times_bound (a := 4600) hB (by norm_num) hT) fun bound hb => ?_
  refine spec_bind (zeros_spec _) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun k (s : alloc.vec.Vec I64 × Bool) => s.1.val.length = n ∧
    (∀ j < k, (s.1.val[j]!).val = answered T n (bytes y.val) j) ∧
    (s.2 = true ↔ ∀ j < k, |answered T n (bytes y.val) j| ≤ (4600 * T.val : ℕ))) _ _ _ _ (by simp) ⟨hz.1.trans e.1, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, ok'⟩ hi e' ⟨len, old, iff⟩
    rw [e.1] at hi
    dsimp only at len old iff
    obtain ⟨lt, val⟩ := word i hi
    have range := sums_range T 14 n (bytes y.val) i
    have few : (w.val[i.val]!).val < 2097152 := by
      have : (2 : ℤ) ^ (14 + Nat.clog 2 T) ≤ 2 ^ 21 := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    clear range hw hz word
    simp only [read_response_loop.body, e', bind_tc_ok, mask_bits, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (Prog.vec_read w lt) ?_
    rintro _ rfl
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 _ (by scalar_tac)) fun a2 h2 => ?_
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 _ (by scalar_tac)) fun a3 h3 => ?_
    refine spec_bind (shift_13 a3 (by omega)) fun a5 h5 => ?_
    refine spec_bind (I64.sub_spec (by rw [h2, h5, h3, I64.min_eq]; omega) (by rw [h2, h5, h3, I64.max_eq]; omega)) fun x hx => ?_
    have small : |x.val| < 2 ^ 190 := wide (by rw [hx, h2, h5, h3]; omega)
    have ex : x.val = answered T n (bytes y.val) i := by rw [hx, h2, val, h5, h3, answered]
    refine put_spec s i (by omega) fun _ back _ hback => ?_
    refine spec_bind (from_i64_spec x) fun B1 h1 => ?_
    refine spec_bind (above_spec B1 bound (h1 ▸ small) (hb ▸ hb')) fun m hm => ?_
    refine spec.ret ⟨_, rfl, by simp [hback, len], fun j hj => ?_, ?_⟩
    · show ((back x).val[j]!).val = _
      rw [hback, Prog.get_set]
      split_ifs with c
      · rw [← c.1]; exact ex
      · exact old j (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, hm.eq_zero, iff, Nat.forall_lt_succ_right, h1, hb, ex, not_lt]
  · rintro it it' ⟨s, ok'⟩ e' ⟨len, old, iff⟩
    simp only [read_response_loop.body, e', bind_tc_ok]
    exact spec.ret ⟨_, rfl, ⟨len, e.1 ▸ old⟩, e.1 ▸ iff⟩
end Refine.MoulinUnaided.Engine
