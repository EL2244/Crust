import Refine.MoulinUnaided.Proof.Engine.Sample
import Refine.MoulinUnaided.Proof.Engine.Reply
import Refine.MoulinUnaided.Proof.Engine.Challenge
import Refine.MoulinUnaided.Proof.Bytes
/-! # src/engine/relations.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.relations
variable (D : Scene G) (S : Finset (Party G))
/-- rk at the signers S, empty at the others, and ck. -/
structure OpenAre (x : Values) (w : Part G → O) (b : ℕ) : Prop where
  nominal : Nominal x.bits b
  rk : List.Forall₂ (fun (v : alloc.vec.Vec I64) i => if i ∈ S then Short v.val 16 6 (nth fun e => w (.rk i e)) b
    else v.val = [] ∧ ∀ e, w (.rk i e) = 0) x.rk.val (signers D)
  ck : Short x.ck.val 1 1 (fun _ => w .ck) b
/-- sk, uk and cn. -/
structure GapAre (x : Values) (w : Part G → O) (b : ℕ) : Prop where
  nominal : Nominal x.bits b
  (sk : Short x.sk.val 1 1 (fun _ => w .sk) b) (uk : Short x.uk.val 1 1 (fun _ => w .uk) b)
  cn : Short x.cn.val 128 42 (nth fun g => w (.cn g)) b
/-- The fields of the upload but the ciphertexts, with Ua at the signers S alone. -/
structure FieldsAre (f : engine.relations.Fields) (B : Field G → O) : Prop where
  ua : List.Forall₂ (fun r i => if i ∈ S then Holds r .Q3 16 6 (nth fun e => B (.line (.ua i e))) else Residues r .Q3 0 0)
    f.ua.val (signers D)
  (ka : Holds f.ka .Q2 1 1 fun _ => B (.ka 0)) (kb : Holds f.kb .Q2 1 1 fun _ => B (.kb 0))
  (ub : Holds f.ub .Q3 16 32 (nth fun g => B (.line (.ub g)))) (ca : Holds f.ca .Q3 1 1 fun _ => B (.line .ca))
  (cb : Holds f.cb .Q3 128 42 (nth fun g => B (.line (.cb g)))) (cm : Holds f.cm .Q1 128 42 (nth fun g => B (.cm g)))
/-- The map of each field of the upload. -/
def mapOf (w : Part G → O) : Field G → O
  | .line l => D.plain w l | .ka r => D.s.ka r * w .sk | .kb r => Γ • w .sk - D.s.ka r * w .uk | .cm g => D.hide w g | _ => 0
def openPart (w : Part G → O) : Part G → O | .rk i e => w (.rk i e) | .ck => w .ck | _ => 0
def gapPart (w : Part G → O) : Part G → O | .sk => w .sk | .uk => w .uk | .cn g => w (.cn g) | _ => 0
variable {D S} [X : Ext] {P : Signer G} {c : crs.Crs} {x : Values} {w : Part G → O} {b : ℕ} {B : Field G → O}
theorem fields_times {f ch γ} (h : ChIs ch γ) (hf : FieldsAre D D.t.old f B) (few : D.T ≤ 128) :
    Fields.times f ch ⦃ r => FieldsAre D D.t.old r fun y => γ * B y ⦄ := by
  have hb : ring.BASE.val = 128 := by simp [ring.BASE]
  have he : ring.ESCROW.val = 1024 := by simp [ring.ESCROW]
  have hn := n_val
  have := usize_big
  unfold Fields.times Fields.times_loop
  obtain ⟨L, hL⟩ : ∃ L : Fin (signers D).length → Party G, signers D = List.ofFn L := ⟨_, List.ofFn_get _ |>.symm⟩
  have ua := forall₂_iff.1 (hL ▸ hf.ua)
  have old (j) : L j ∈ D.t.old := (mem_sort (· ≤ ·)).1 (show L j ∈ signers D from hL ▸ List.mem_ofFn.2 ⟨j, rfl⟩)
  have mul {n} (v : Fin n → O) (j) (hj : j < n) : γ * nth v j = nth (fun e => γ * v e) j := by simp [nth, hj]
  refine spec_bind (push_loop (fun r i => if i ∈ D.t.old then Holds r .Q3 16 6 (nth fun e => γ * B (.line (.ua i e))) else Residues r .Q3 0 0)
    (fun p : alloc.vec.Vec _ => p.val) L _ (by simpa using ua.1) rfl (fun j it it' s lt e len => ?_) fun it it' s e => ?_) fun u hu => ?_
  · simp only [Fields.times_loop.body, e, bind_tc_ok]
    refine spec_bind (ua.vec_index lt) fun v hv => ?_
    rw [if_pos (old _)] at hv
    refine spec_bind (times_residues_spec h (.inr (.inl rfl)) hv (by norm_num) _ he) fun z hz => ?_
    exact spec_bind (alloc.vec.Vec.push_spec s z (by have := f.ua.property; have := ua.1; omega)) fun s' hs' =>
      (spec_ok _).2 ⟨s', z, rfl, hs', by rw [if_pos (old _)]; exact hz.eq (.inr (.inl rfl)) (mul _)⟩
  · simp only [Fields.times_loop.body, e, bind_tc_ok]; rfl
  refine spec_bind (times_residues_spec h (.inl rfl) hf.ka (by norm_num) _ hn) fun ka hka => ?_
  refine spec_bind (times_residues_spec h (.inl rfl) hf.kb (by norm_num) _ hn) fun kb hkb => ?_
  refine spec_bind (times_residues_spec h (.inr (.inl rfl)) hf.ub (by norm_num) _ he) fun ub hub => ?_
  refine spec_bind (times_residues_spec h (.inl rfl) hf.ca (by norm_num) _ hn) fun ca hca => ?_
  refine spec_bind (times_residues_spec h (.inr (.inr rfl)) hf.cb (by norm_num) _ hb) fun cb hcb => ?_
  refine spec_bind (times_residues_spec h (.inr (.inr rfl)) hf.cm (by norm_num) _ hb) fun cm hcm => ?_
  exact (spec_ok _).2 ⟨hL ▸ forall₂_iff.2 hu, hka, hkb, hub.eq (.inr (.inl rfl)) (mul _), hca, hcb.eq (.inr (.inr rfl)) (mul _),
    hcm.eq (.inr (.inr rfl)) (mul _)⟩
/-- Rounding by a gap. -/
theorem split_spec {r m n y} (h : Residues r m n y) (hn : n < 2 ^ 26) (gap bound rest : ring.int192.I192)
    (hg : m = .Q2 ∧ big gap = Γ ∨ m = .Q3 ∧ big gap = Θ) (hb : 0 ≤ big bound ∧ big bound < 2 ^ 62 ∧ 0 ≤ big rest ∧ big rest < 2 ^ 62) :
    split r gap bound rest ⦃ o => let v (i : ℕ) := Int.bmod (y i) (value m)
      Ints o.1.val n (fun i => rnd (v i) (big gap)) ∧ (o.2 = true ↔ ∀ i < n,
        |rnd (v i) (big gap)| ≤ big bound ∧ |v i - big gap * rnd (v i) (big gap)| ≤ big rest) ⦄ := by
  obtain ⟨sh, fa, esh, efa, g0, vb⟩ : ∃ sh fa : ℕ, Nat.size (big gap).toNat = sh + 5 ∧ big gap = fa * 2 ^ sh ∧
      (sh = 54 ∧ fa = 29 ∨ sh = 36 ∧ fa = 16) ∧ ∀ a : ℤ, |Int.bmod a (value m)| ≤ big gap * 2 ^ 60 := by
    have half (a : ℤ) {M : ℕ} (h : 0 < M) : |Int.bmod a M| ≤ M := by
      have := Int.le_bmod (x := a) h; have := Int.bmod_lt (x := a) h; rw [abs_le]; omega
    rcases hg with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
    · refine ⟨54, 29, by decide, by norm_num, .inl ⟨rfl, rfl⟩, fun a => (half a (by simp [Ring.value, count, first, prime, prod_range_succ])).trans ?_⟩
      norm_num [Ring.value, count, first, prime, prod_range_succ, Γ, Θ]
    · refine ⟨36, 16, by decide, by norm_num, .inr ⟨rfl, rfl⟩, fun a => (half a (by simp [Ring.value, count, first, prime, prod_range_succ])).trans ?_⟩
      norm_num [Ring.value, count, first, prime, prod_range_succ, Γ, Θ]
  have gv : big gap = 29 * 2 ^ 54 ∨ big gap = 2 ^ 40 := by rcases hg with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e, Γ, Θ]
  let v (i : ℕ) := Int.bmod (y i) (value m)
  let bad (i : ℕ) : Prop := big bound < |rnd (v i) (big gap)| ∨ big rest < |v i - big gap * rnd (v i) (big gap)|
  unfold split split_loop
  refine spec_bind (bits_spec gap (by omega)) fun i hi => ?_
  step as ⟨shift, hshift, _⟩
  have es : shift.val = sh := by omega
  refine spec_bind (zeros_spec _) fun z hz => spec_bind (shr_spec gap shift (by omega)) fun i1 h1 => ?_
  step as ⟨i2, h2⟩
  have ef : (UScalar.cast .U128 i2).val = fa := by
    have := big_word i1
    rw [h1, efa, es, Int.mul_ediv_cancel _ (by positivity), getElem!_pos i1.val 0 (by simp), ← h2] at this
    rw [UScalar.cast_val_eq]; rcases g0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp <;> omega
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (shl_spec gap _ (by decide)) fun i3 h3 => spec_bind (shr_spec gap _ (by decide)) fun i4 h4 => ?_
  refine spec_bind (big_add i3 i4) fun off hoff => ?_
  rw [h3, h4, wrap_eq (by rcases gv with e | e <;> rw [e] <;> decide), wrap_eq (by rcases gv with e | e <;> rw [e] <;> decide)] at hoff
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec I64 × U64) => s.1.val.length = n ∧
    (∀ i < j, (s.1.val[i]!).val = rnd (v i) (big gap)) ∧ Mask s.2 (∃ i < j, bad i))
    (fun s => Ints s.1.val n (fun i => rnd (v i) (big gap)) ∧ Mask s.2 (∃ i < n, bad i)) _ _ _ (by simp)
    ⟨hz.1.trans h.len, by simp, Mask.zero.congr (by simp)⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, out⟩ lt e ⟨len, hs, ho⟩
    rw [h.len] at lt
    dsimp only at len hs ho
    simp only [split_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (centred_spec h i lt) fun c hc => spec_bind (big_add c off) fun a ha => ?_
    have vb := abs_le.1 (vb (y i))
    have q : (v i + (big gap * 2 ^ 62 + big gap / 2 ^ 1)) / 2 ^ sh / fa = rnd (v i) (big gap) + 2 ^ 62 ∧ |rnd (v i) (big gap)| ≤ 2 ^ 61 ∧
        0 ≤ (v i + (big gap * 2 ^ 62 + big gap / 2 ^ 1)) / 2 ^ sh ∧ (v i + (big gap * 2 ^ 62 + big gap / 2 ^ 1)) / 2 ^ sh < 2 ^ 70 ∧
        |v i + (big gap * 2 ^ 62 + big gap / 2 ^ 1)| < 2 ^ 191 ∧ |big gap * rnd (v i) (big gap)| < 2 ^ 125 ∧ |v i| < 2 ^ 125 := by
      simp only [rnd, v, abs_le, abs_lt] at vb ⊢
      rcases g0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [efa] at vb ⊢ <;> norm_num at vb ⊢ <;> omega
    replace ha : big a = v i + (big gap * 2 ^ 62 + big gap / 2 ^ 1) := by rw [ha, hc, hoff]; exact wrap_eq q.2.2.2.2.1
    refine spec_bind (shr_spec a shift (by omega)) fun b hb' => spec_bind (low_i128_spec b) fun d hd => ?_
    rw [hb', ha, es, Int.bmod_eq_of_le (by omega) (by omega)] at hd
    have ed : ((IScalar.hcast .U128 d).val : ℤ) = d.val := by
      rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), Int.emod_eq_of_lt (by omega) (by simp; omega)]
    have fpos : 0 < fa := by omega
    step as ⟨i6, h6⟩
    have e6 : (i6.val : ℤ) = rnd (v i) (big gap) + 2 ^ 62 := by rw [h6, ef, Int.natCast_ediv, ed, hd, q.1]
    have small := abs_le.1 q.2.1
    have e7 := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 i6 (by rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]; omega))
    generalize UScalar.hcast .I64 i6 = i7 at e7 ⊢
    step as ⟨i8, h8, _⟩
    have e8 : i8.val = 2 ^ 62 := by rw [h8, I64.size, I64.numBits]; rfl
    step as ⟨u, hu⟩
    have eu : u.val = rnd (v i) (big gap) := by omega
    refine put_spec' s i (by omega) fun _ back _ hback => ?_
    show (ring.int192.I192.from_i64 u >>= _) ⦃ _ ⦄
    refine spec_bind (from_i64_spec u) fun i9 h9 => ?_
    refine spec_bind (above_spec i9 bound (by rw [h9, eu]; exact q.2.1.trans_lt (by norm_num)) ⟨hb.1, hb.2.1.trans (by norm_num)⟩) fun m1 hm1 => spec_bind (mul_i64_spec gap u) fun i11 h11 => ?_
    rw [eu, wrap_eq (q.2.2.2.2.2.1.trans (by norm_num))] at h11
    refine spec_bind (big_sub c i11) fun i12 h12 => ?_
    have diff : |v i - big gap * rnd (v i) (big gap)| < 2 ^ 126 := (abs_sub _ _).trans_lt ((add_lt_add q.2.2.2.2.2.2 q.2.2.2.2.2.1).trans_eq (by norm_num))
    rw [hc, h11, wrap_eq (diff.trans (by norm_num))] at h12
    refine spec_bind (above_spec i12 rest (by rw [h12]; exact diff.trans (by norm_num)) ⟨hb.2.2.1, hb.2.2.2.trans (by norm_num)⟩) fun m2 hm2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, len], fun j hj => ?_, (ho.or (hm1.or hm2)).congr ?_⟩
    · dsimp only
      rw [hback, At.get_set]
      split
      · rename_i c; rw [← c.1]; exact eu
      · exact hs j (by omega)
    · rw [h9, eu, h12, Nat.exists_lt_succ_right]
  · rintro it it' ⟨s, out⟩ e ⟨len, hs, ho⟩
    simp only [split_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨len, h.len ▸ hs⟩, h.len ▸ ho⟩
  rintro ⟨s, out⟩ ⟨hs, ho⟩
  refine (spec_ok _).2 ⟨hs, ?_⟩
  rw [decide_eq_true_iff, ho.eq_zero]
  simp only [bad, v, not_exists, not_and, not_or, not_lt]
theorem packed_spec (i : Usize) (hi : i.val < 16384) : engine.relations.packed i ⦃ r => r.val = i.val % 1024 * 16 + i.val / 1024 ⦄ := by
  have hn := n_val
  have he : ring.ESCROW.val = 1024 := by simp [ring.ESCROW]
  unfold engine.relations.packed
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [hn] at h1 h2 h4; rw [he] at h3 h4
  have : i5.val = i.val % 1024 * 16 := by rw [h5, h3, h4]
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  rw [hn] at h7; rw [he] at h8
  step as ⟨i9, h9⟩
  omega
theorem unpack_spec {l : Slice I64} {k} (h : Short l.val 16 32 k b) : engine.relations.unpack l ⦃ r =>
    Short r.1.val 1 1 (fun _ => ∑ g ∈ range 16, Z ^ g * k g) b ∧ Short r.2.val 1 1 (fun _ => ∑ g ∈ range 16, Z ^ g * k (16 + g)) b ⦄ := by
  have hn := n_val
  have := usize_big
  let at' (j : ℕ) := j % 16 * 1024 + j / 16
  have fin (o : ℕ) (ho : o ≤ 16) {v : List I64} (len : v.length = 16384) (hv : ∀ j < 16384, (v[j]!).val = coefs 16 k (1024 * o + at' j)) :
      Short v 1 1 (fun _ => ∑ g ∈ range 16, Z ^ g * k (o + g)) b := by
    have c (j) (hj : j < 16384) : co (∑ g ∈ range 16, Z ^ g * k (o + g)) j = coefs 16 k (1024 * o + at' j) := by
      rw [co_sum, sum_eq_single (j % 16) (fun g hg ne => ?_) (fun h => absurd (mem_range.2 (by omega)) h),
        co_Z_pow_mul_of (d := 16) (by norm_num) ((In_iff (by norm_num)).1 (h.inside _ (by omega))) (by omega) hj, if_pos rfl, coefs]
      · congr 2 <;> simp only [at'] <;> omega
      · rw [co_Z_pow_mul_of (d := 16) (by norm_num) ((In_iff (by norm_num)).1 (h.inside _ (by have := mem_range.1 hg; omega)))
          (mem_range.1 hg) hj, if_neg ne]
    refine ⟨⟨len, fun j hj => by rw [hv j hj, coefs_one _ hj, c j hj]⟩, fun _ _ => in_any _, fun _ _ => Moulin.Engine.size_le_iff.2 fun j => ?_⟩
    by_cases hj : j < 16384
    · have := coefs_small (.inr (.inl rfl)) h (i := 1024 * o + at' j) (by simp only [at']; omega)
      rw [c j hj]; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    · rw [co_eq_zero _ (by omega)]; exact Nat.zero_le _
  unfold engine.relations.unpack unpack_loop
  refine spec_bind (zeros_spec _) fun sk hsk => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (zeros_spec _) fun uk huk => ?_
  refine index_loop _ (fun i (p : alloc.vec.Vec I64 × alloc.vec.Vec I64) => p.1.val.length = 16384 ∧ p.2.val.length = 16384 ∧
    ∀ j < 16384, at' j < i → (p.1.val[j]!).val = coefs 16 k (1024 * 0 + at' j) ∧ (p.2.val[j]!).val = coefs 16 k (1024 * 16 + at' j))
    _ _ _ _ (by simp) ⟨hsk.1.trans hn, huk.1.trans hn, by simp⟩ ?_ ?_
  · rintro i it it' ⟨p, u⟩ hi e ⟨l1, l2, hp⟩
    rw [hn] at hi
    dsimp only at l1 l2 hp
    simp only [unpack_loop.body, e, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    have len := h.ints.1
    step as ⟨a, ha⟩
    refine spec_bind (packed_spec i hi) fun j hj => put_spec' p j (by omega) fun _ back _ hback => ?_
    step as ⟨i3, h3⟩
    step as ⟨a', ha'⟩
    refine spec_bind (packed_spec i hi) fun j' hj' => put_spec' u j' (by omega) fun _ back' _ hback' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, l1], by simp [hback', l2], fun m hm lt => ?_⟩
    dsimp only
    rw [hback, hback', At.get_set, At.get_set]
    by_cases c : at' m = i.val
    · simp only [at'] at c
      rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, ha, ha', ← getElem!_pos l.val i.val (by omega),
        ← getElem!_pos l.val i3.val (by omega), h.ints.2 _ (by omega), h.ints.2 _ (by omega)]
      exact ⟨congrArg _ (by simp only [at']; omega), congrArg _ (by simp only [at']; omega)⟩
    · simp only [at'] at c
      rw [if_neg (by omega), if_neg (by omega)]; exact hp m hm (by simp only [at'] at lt ⊢; omega)
  · rintro it it' ⟨p, u⟩ e ⟨l1, l2, hp⟩
    simp only [unpack_loop.body, e, bind_tc_ok]
    have all (j) (hj : j < 16384) := hp j hj (by simp only [at']; omega)
    exact (spec_ok _).2 ⟨_, rfl, by simpa using fin 0 (by omega) l1 fun j hj => (all j hj).1, fin 16 le_rfl l2 fun j hj => (all j hj).2⟩
theorem nth_congr {n} {f g : Fin n → O} (e : ∀ i, f i = g i) : nth f = nth g := congrArg nth (funext e)
theorem FieldsAre.eq {f B'} (h : FieldsAre D S f B) (ua : ∀ i e, B (.line (.ua i e)) = B' (.line (.ua i e)))
    (ka : B (.ka 0) = B' (.ka 0)) (kb : B (.kb 0) = B' (.kb 0)) (ub : ∀ g, B (.line (.ub g)) = B' (.line (.ub g)))
    (ca : B (.line .ca) = B' (.line .ca)) (cb : ∀ g, B (.line (.cb g)) = B' (.line (.cb g))) (cm : ∀ g, B (.cm g) = B' (.cm g)) :
    FieldsAre D S f B' :=
  ⟨by simpa only [← ua] using h.ua, ka ▸ h.ka, kb ▸ h.kb, nth_congr ub ▸ h.ub, ca ▸ h.ca, nth_congr cb ▸ h.cb, nth_congr cm ▸ h.cm⟩
omit X in
theorem strand_nil (d j : ℕ) : strand d j 0 = 0 := by simp [strand, poly, co_zero]
theorem holds_zero (m) {d n} (hd : Stride d) (k : Usize) (hk : k.val = 16384 / d * n) (hn : k.val < 2 ^ 26) :
    ring.residues.Residues.zero m k ⦃ r => Holds r m d n (fun _ => 0) ∧ Holds r m d n (nth fun _ : Fin n => 0) ⦄ :=
  spec_mono (residues_zero m k hn) fun r h =>
    have z : Holds r m d n fun _ => 0 := ⟨Residues.eq (hk ▸ h) fun _ _ => (co_zero _).symm, fun _ _ => In_zero hd.dvd⟩
    ⟨z, z.eq hd fun j hj => by rw [nth, dif_pos hj]⟩
theorem zero_spec (hx : OpenAre D S x w b) : Fields.zero x ⦃ r => FieldsAre D S r 0 ⦄ := by
  have hb : ring.BASE.val = 128 := by simp [ring.BASE]
  have hn := n_val
  have := usize_big
  unfold Fields.zero Fields.zero_loop
  obtain ⟨L, hL⟩ : ∃ L : Fin (signers D).length → Party G, signers D = List.ofFn L := ⟨_, List.ofFn_get _ |>.symm⟩
  have rk := forall₂_iff.1 (hL ▸ hx.rk)
  refine spec_bind (push_loop (fun r i => if i ∈ S then Holds r .Q3 16 6 (nth fun e => (0 : Field G → O) (.line (.ua i e))) else Residues r .Q3 0 0)
    (fun p : alloc.vec.Vec _ => p.val) L _ (by simpa using rk.1) rfl (fun j it it' s lt e len => ?_) fun it it' s e => ?_) fun ua hua => ?_
  · simp only [Fields.zero_loop.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (rk.vec_index lt) fun v hv => ?_
    have room : s.val.length < Usize.max := by have := x.rk.property; have := rk.1; omega
    by_cases c : L ⟨j, lt⟩ ∈ S
    · rw [if_pos c] at hv
      refine spec_bind (holds_zero _ (.inr (.inl rfl)) _ (by simpa using hv.ints.1) (by simp [hv.ints.1]) (n := 6)) fun z hz => ?_
      exact spec_bind (alloc.vec.Vec.push_spec s z room) fun s' hs' => (spec_ok _).2 ⟨s', z, rfl, hs', by rw [if_pos c]; exact hz.2⟩
    · rw [if_neg c] at hv
      refine spec_bind (residues_zero _ _ (by simp [hv.1])) fun z hz => ?_
      exact spec_bind (alloc.vec.Vec.push_spec s z room) fun s' hs' => (spec_ok _).2 ⟨s', z, rfl, hs', by
        rw [if_neg c]; simpa [hv.1] using hz⟩
  · simp only [Fields.zero_loop.body, e, bind_tc_ok]; rfl
  simp only [counts.2.2.2.2, bind_tc_ok]
  refine spec_bind (holds_zero _ (.inl rfl) _ hn (by omega) (n := 1)) fun ka hka => ?_
  refine spec_bind (holds_zero _ (.inl rfl) _ hn (by omega) (n := 1)) fun kb hkb => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (holds_zero _ (.inr (.inl rfl)) _ (by omega) (by omega) (n := 32)) fun ub hub => ?_
  refine spec_bind (holds_zero _ (.inl rfl) _ hn (by omega) (n := 1)) fun ca hca => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (holds_zero _ (.inr (.inr rfl)) _ (by omega) (by omega) (n := 42)) fun cb hcb => ?_
  step as ⟨i5, h5⟩
  refine spec_bind (holds_zero _ (.inr (.inr rfl)) _ (by omega) (by omega) (n := 42)) fun cm hcm => ?_
  exact (spec_ok _).2 ⟨hL ▸ forall₂_iff.2 hua, hka.1, hkb.1, hub.2, hca.1, hcb.2, hcm.2⟩
theorem sub_open_spec {f} (hP : InPlace P D) (hc : CrsIs P D c) (hx : OpenAre D S x w b) (hf : FieldsAre D S f B) :
    Fields.sub_open_terms f P.s c x ⦃ r => FieldsAre D S r (B - mapOf D (openPart w)) ⦄ := by
  have he : ring.ESCROW.val = 1024 := by simp [ring.ESCROW]
  have s16 : Stride 16 := .inr (.inl rfl)
  obtain ⟨L, hL⟩ : ∃ L : Fin (signers D).length → Party G, signers D = List.ofFn L := ⟨_, List.ofFn_get _ |>.symm⟩
  have rk := forall₂_iff.1 (hL ▸ hx.rk)
  have old (j) : L j ∈ D.t.old := (mem_sort (· ≤ ·)).1 (show L j ∈ signers D from hL ▸ List.mem_ofFn.2 ⟨j, rfl⟩)
  have grid {n} (A : Fin n → Fin 6 → O) (v : Fin 6 → O) (i : Fin n) :
      ∑ e ∈ range 6, nth (nth A ((6 * i + e) / 6)) ((6 * i + e) % 6) * nth v e = ∑ e, A i e * v e := by
    rw [sum_range]
    refine sum_congr rfl fun e _ => ?_
    rw [show (6 * i.val + e.val) / 6 = i by omega, show (6 * i.val + e.val) % 6 = e by omega]; simp [nth]
  have inside {n} (A : Fin n → Fin 6 → O) (h : ∀ i e, In 16 (A i e)) (k) (hk : k < n * 6) : In 16 (nth (nth A (k / 6)) (k % 6)) := by
    rw [nth, dif_pos (by omega), nth, dif_pos (by omega)]; exact h _ _
  let term (g : Fin 32) (j : ℕ) : O := if h : j < (signers D).length then ∑ e, D.s.W (L ⟨j, h⟩) g e * w (.rk (L ⟨j, h⟩) e) else 0
  unfold Fields.sub_open_terms Fields.sub_open_terms_loop
  refine spec_bind (Pₘ := fun r => r.2 = c ∧ FieldsAre D S r.1 fun y => match y with
    | .line (.ua i e) => (B - mapOf D (openPart w)) (.line (.ua i e))
    | .line (.ub g) => (B - mapOf D (openPart w)) (.line (.ub g))
    | y => B y) ?_ ?_
  · refine index_loop _ (fun j (s : engine.relations.Fields) => s.ka = f.ka ∧ s.kb = f.kb ∧ s.ca = f.ca ∧ s.cb = f.cb ∧ s.cm = f.cm ∧
      Upto (fun r (i : Fin _) => if L i ∈ S then Holds r .Q3 16 6 (nth fun e => B (.line (.ua (L i) e)) -
        if i.val < j then ∑ k, D.s.Ae e k * w (.rk (L i) k) else 0) else Residues r .Q3 0 0) (signers D).length s.ua.val id ∧
      Holds s.ub .Q3 16 32 (nth fun g => B (.line (.ub g)) - ∑ i ∈ range j, term g i)) _ _ _ _ (by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, by simpa [Upto] using forall₂_iff.1 (hL ▸ hf.ua), by simpa using hf.ub⟩ ?_ ?_
    · rintro j it it' s lt e ⟨e1, e2, e3, e4, e5, ua, ub⟩
      replace lt : j.val < (signers D).length := by simpa [rk.1] using lt
      simp only [Fields.sub_open_terms_loop.body, e, bind_tc_ok, secret_deref]
      refine spec_bind (rk.vec_index lt) fun v hv => ?_
      have step_ua (i : Fin (signers D).length) (ne : i.val ≠ j.val) : (i.val < j.val + 1) = (i.val < j.val) := propext (by omega)
      by_cases m : L ⟨j, lt⟩ ∈ S
      · rw [if_pos m] at hv
        have full : v.val ≠ [] := fun h => by have := hv.ints.1; simp [h] at this
        rw [show alloc.vec.Vec.is_empty Global v = ok false by simp [alloc.vec.Vec.is_empty, full]]
        simp only [bind_tc_ok, Bool.false_eq_true, if_false]
        refine spec_bind (rk.vec_index lt) fun v hv => ?_
        rw [if_pos m] at hv
        refine spec_bind (factor_of (.inr ⟨rfl, rfl⟩) (l := v.deref) (by simpa using hv) _ he _ hx.nominal) fun k hk => ?_
        have at' := alloc.vec.Vec.index_mut_usize_spec s.ua j (by simpa [ua.1] using lt)
        rw [← alloc.vec.Vec.index_mut_slice_index] at at'
        refine spec_bind at' ?_
        rintro ⟨r, back⟩ ⟨hr, hback⟩
        have hr' := ua.at lt
        rw [id, if_pos m] at hr'
        refine spec_bind (holds_times (rows := 6) (.inr ⟨rfl, rfl⟩) ⟨hc.ae, inside _ hc.inside.1⟩ hk (by norm_num)) fun r1 h1 => ?_
        refine spec_bind (holds_sub s16 (r := r) (by simpa [hr] using hr') h1 (within_refl _)) fun r2 h2 => ?_
        have plen : P.s.parties.val.length = (signers D).length := by simpa [nats] using congrArg List.length hP.parties.1
        step as ⟨a, ha⟩
        have pt : a.val = G.point (L ⟨j, lt⟩) := by
          have := congrArg (·[j.val]?) hP.parties.1
          simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (plen ▸ lt), List.getElem?_eq_getElem lt, Option.map_some,
            Option.some.injEq] at this
          rw [ha, this]; congr 1; exact (List.getElem_of_eq hL _).trans (List.getElem_ofFn ..)
        refine spec_bind (hc.escrow _ (old _) a pt) fun r3 h3 => ?_
        refine spec_bind (holds_times (rows := 32) (.inr ⟨rfl, rfl⟩) ⟨h3, inside _ (hc.inside.2 _)⟩ hk (by norm_num)) fun r4 h4 => ?_
        refine spec_bind (holds_sub s16 ub h4 (within_refl _)) fun r5 h5 => (spec_ok _).2 ⟨_, rfl, e1, e2, e3, e4, e5, ?_, ?_⟩
        · refine ⟨by simp [hback, ua.1], fun i _ => ?_⟩
          rw [show (back r2).val = s.ua.val.set j r2 by simp [hback], At.get_set]
          split
          · rename_i c
            obtain rfl : i = ⟨j, lt⟩ := Fin.ext c.1.symm
            rw [id, if_pos m]
            refine h2.eq s16 fun e he => ?_
            rw [grid D.s.Ae _ ⟨e, he⟩]; simp [nth, he]
          · rename_i c
            simp only [id, step_ua i (by have := ua.1; have := i.isLt; omega)]; exact ua.2 i i.isLt
        · refine h5.eq s16 fun g hg => ?_
          rw [grid (D.s.W _) _ ⟨g, hg⟩]; simp [nth, hg, sum_range_succ, term, lt, sub_sub]
      · rw [if_neg m] at hv
        rw [show alloc.vec.Vec.is_empty Global v = ok true by simp [alloc.vec.Vec.is_empty, hv.1]]
        simp only [bind_tc_ok, if_true]
        refine (spec_ok _).2 ⟨_, rfl, e1, e2, e3, e4, e5, ⟨ua.1, fun i _ => ?_⟩, ub.eq s16 fun g hg => ?_⟩
        · by_cases c : i.val = j.val
          · obtain rfl : i = ⟨j, lt⟩ := Fin.ext c
            have := ua.2 ⟨j, lt⟩ lt
            simp only [id, if_neg m] at this ⊢; exact this
          · simp only [id, step_ua i c]; exact ua.2 i i.isLt
        · simp [nth, hg, sum_range_succ, term, lt, hv.2]
    · rintro it it' s e ⟨e1, e2, e3, e4, e5, ua, ub⟩
      simp only [Fields.sub_open_terms_loop.body, e, bind_tc_ok]
      have len : (alloc.vec.Vec.len x.rk).val = (signers D).length := by simpa using rk.1
      rw [len] at ua ub
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, e1 ▸ hf.ka, e2 ▸ hf.kb, ub.eq s16 fun g hg => ?_, e3 ▸ hf.ca, e4 ▸ hf.cb, e5 ▸ hf.cm⟩
      · rw [hL]
        exact forall₂_iff.2 ⟨ua.1, fun i hi => by simpa [mapOf, openPart, Scene.plain] using ua.2 i hi⟩
      · have all : ∑ i ∈ range (signers D).length, term ⟨g, hg⟩ i = ∑ j ∈ D.t.old, ∑ e, D.s.W j ⟨g, hg⟩ e * w (.rk j e) := by
          rw [sum_range, ← Finset.sum_map_toList D.t.old, ← (sort_perm_toList D.t.old (· ≤ ·)).map _ |>.sum_eq,
            show D.t.old.sort (· ≤ ·) = List.ofFn L from hL, List.map_ofFn, List.sum_ofFn]
          exact sum_congr rfl fun i _ => by simp [term]
        simp [nth, hg, all, mapOf, openPart, Scene.plain, strand_nil]
  rintro ⟨s, _⟩ ⟨rfl, hs⟩
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (factor_one hx.ck _ hx.nominal) fun k hk => spec_bind (times_one (.one hc.ca) hk) fun r hr => ?_
  refine spec_bind (holds_sub (.inl rfl) hs.ca hr (within_refl _)) fun ca hca => spec_bind (times_one (.one hc.cb) hk) fun r2 h2 => ?_
  refine spec_bind (low_spec h2) fun r3 h3 => spec_bind (holds_sub (.inr (.inr rfl)) hs.cb h3 (within_refl _)) fun cb hcb => ?_
  refine spec_bind (times_one (.one hc.cm) hk) fun r5 h5 => spec_bind (low_spec h5) fun r6 h6 => ?_
  refine spec_bind (holds_sub (.inr (.inr rfl)) hs.cm h6 (within_refl _)) fun cm hcm => (spec_ok _).2 ?_
  refine ⟨hs.ua, by simpa [mapOf, openPart] using hs.ka, by simpa [mapOf, openPart] using hs.kb, hs.ub, hca,
    hcb.eq (.inr (.inr rfl)) fun g hg => ?_, hcm.eq (.inr (.inr rfl)) fun g hg => ?_⟩ <;>
    simp [nth, hg, mapOf, openPart, Scene.plain, Scene.hide]
theorem sub_gap_spec {f} (hc : CrsIs P D c) (hx : GapAre x w b) (hf : FieldsAre D S f B) :
    Fields.sub_gap_terms f c x ⦃ r => FieldsAre D S r (B - mapOf D (gapPart w)) ⦄ := by
  have hn := n_val
  have := usize_big
  let pack (g : ℕ) : O := strand 16 (g % 16) (if g < 16 then w .sk else w .uk)
  have sk := hx.sk; have uk := hx.uk
  unfold Fields.sub_gap_terms Fields.sub_gap_terms_loop
  step as ⟨k, hk⟩
  refine spec_bind (zeros_spec k) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.1 = x ∧ Ints r.2.val (16384 / 16 * 32) (coefs 16 pack)) ?_ ?_
  · refine index_loop _ (fun j (p : alloc.vec.Vec I64) => p.val.length = 32768 ∧ ∀ i < j, (p.val[i]!).val = coefs 16 pack i ∧
      (p.val[16384 + i]!).val = coefs 16 pack (16384 + i)) _ _ _ _ (by simp) ⟨by rw [hz.1, hk, hn], by simp⟩ ?_ ?_
    · rintro i it it' p hi e ⟨len, h⟩
      rw [hn] at hi
      simp only [Fields.sub_gap_terms_loop.body, e, bind_tc_ok, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
      have l1 := sk.ints.1; have l2 := uk.ints.1
      refine spec_bind (packed_spec i hi) fun a ha => ?_
      step as ⟨u, hu⟩
      refine put_spec' p i (by omega) fun _ back _ hback => ?_
      show (engine.relations.packed i >>= _) ⦃ _ ⦄
      refine spec_bind (packed_spec i hi) fun a' ha' => ?_
      step as ⟨v, hv⟩
      step as ⟨j, hj⟩
      refine put_spec' (back u) j (by rw [hback]; simp; omega) fun _ back' _ hback' => (spec_ok _).2 ⟨_, rfl, by simp [hback, hback', len], fun m hm => ?_⟩
      have eu : u.val = coefs 16 pack i := by
        rw [hu, ← getElem!_pos x.sk.val a.val (by omega), sk.ints.2 _ (by omega), coefs_one _ (by omega), coefs, ha]
        simp only [pack, if_pos (show i.val / (16384 / 16) < 16 by omega)]
        rw [co_strand (by norm_num), if_pos ⟨by omega, by omega⟩]; congr 1; omega
      have ev : v.val = coefs 16 pack (16384 + i) := by
        rw [hv, ← getElem!_pos x.uk.val a'.val (by omega), uk.ints.2 _ (by omega), coefs_one _ (by omega), coefs, ha']
        simp only [pack, if_neg (show ¬ (16384 + i.val) / (16384 / 16) < 16 by omega)]
        rw [co_strand (by norm_num), if_pos ⟨by omega, by omega⟩]; congr 1; omega
      rw [hback', hback, At.get_set, At.get_set, At.get_set, At.get_set, List.length_set]
      by_cases c : m = i.val
      · subst c
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos ⟨by omega, by omega⟩]; exact ⟨eu, ev⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h m (by omega)
    · rintro it it' p e ⟨len, h⟩
      simp only [Fields.sub_gap_terms_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, rfl, len, fun i hi => ?_⟩
      by_cases c : i < 16384
      · exact (h i (by omega)).1
      · have := (h (i - 16384) (by omega)).2
        rwa [show 16384 + (i - 16384) = i by omega] at this
  rintro ⟨x', p⟩ ⟨e, hp⟩
  obtain rfl : x = x' := e.symm
  have packed : Short p.val 16 32 pack b := ⟨hp, fun _ _ => In_strand (by norm_num) .., fun g _ => Moulin.Engine.size_le_iff.2 fun i => by
    rw [co_strand (by norm_num)]
    split_ifs
    exacts [(Moulin.Engine.natAbs_le_size _ _).trans (sk.small 0 one_pos), (Moulin.Engine.natAbs_le_size _ _).trans (uk.small 0 one_pos), Nat.zero_le _]⟩
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (factor_one sk _ hx.nominal) fun f hf' => spec_bind (times_one (.one hc.ka) hf') fun r hr => ?_
  refine spec_bind (holds_sub (.inl rfl) hf.ka hr (within_refl _)) fun ka hka => spec_bind bounds.1 fun g hg => ?_
  refine spec_bind (gapped_spec (.inl rfl) _ g (l := x.sk.deref) (by simpa using sk) (by norm_num)) fun r2 h2 => ?_
  refine spec_bind (holds_sub (.inl rfl) hf.kb h2 (within_refl _)) fun r3 h3 => ?_
  refine spec_bind (factor_one uk _ hx.nominal) fun f1 hf1 => spec_bind (times_one (.one hc.ka) hf1) fun r4 h4 => ?_
  refine spec_bind (holds_add (.inl rfl) h3 h4 (within_refl _)) fun kb hkb => spec_bind bounds.2.1 fun t ht => ?_
  refine spec_bind (gapped_spec (.inr (.inl rfl)) _ t (l := p.deref) (by simpa using packed) (by norm_num)) fun r6 h6 => ?_
  refine spec_bind (holds_sub (.inr (.inl rfl)) hf.ub h6 (within_refl _)) fun ub hub => spec_bind bounds.2.1 fun t' ht' => ?_
  refine spec_bind (gapped_spec (.inr (.inr rfl)) _ t' (l := x.cn.deref) (by simpa using hx.cn) (by norm_num)) fun r8 h8 => ?_
  refine spec_bind (holds_sub (.inr (.inr rfl)) hf.cb h8 (within_refl _)) fun cb hcb => ?_
  refine spec_bind (holds_of _ (l := x.cn.deref) (by simpa using hx.cn) (by norm_num)) fun r10 h10 => ?_
  refine spec_bind (holds_sub (.inr (.inr rfl)) hf.cm h10 (within_refl _)) fun cm hcm => (spec_ok _).2 ?_
  refine ⟨by simpa [mapOf, gapPart, Scene.plain] using hf.ua, hka, hkb.eq (.inl rfl) fun _ _ => ?_, hub.eq (.inr (.inl rfl)) fun g hg => ?_,
    by simpa [mapOf, gapPart, Scene.plain] using hf.ca, hcb.eq (.inr (.inr rfl)) fun g hg => ?_, hcm.eq (.inr (.inr rfl)) fun g hg => ?_⟩
  · simp only [hg, Pi.sub_apply, mapOf, gapPart]; abel
  all_goals simp [nth, hg, ht, ht', mapOf, gapPart, Scene.plain, Scene.hide, Moulin.Engine.low, strand_nil, pack]
theorem negated_spec (hP : InPlace P D) (hc : CrsIs P D c) (hx : OpenAre D S x w b) (hx' : GapAre x w b) :
    Fields.negated_maps P.s c x ⦃ r => FieldsAre D S r (-mapOf D w) ⦄ := by
  refine spec_bind (zero_spec hx) fun z hz => spec_bind (sub_open_spec hP hc hx hz) fun a ha => spec_mono (sub_gap_spec hc hx' ha) fun r hr => ?_
  refine hr.eq (fun i e => ?_) ?_ ?_ (fun g => ?_) ?_ (fun g => ?_) fun g => ?_ <;>
    simp [mapOf, openPart, gapPart, Scene.plain, Scene.hide, Moulin.Engine.low, strand_nil] <;> abel
theorem key_terms_spec {ka kb a a'} (ha : Holds ka .Q2 1 1 fun _ => a) (hb : Holds kb .Q2 1 1 fun _ => a') (hx : GapAre x w b) :
    key_terms ka kb x ⦃ r => Holds r .Q2 1 1 fun _ => a' * w .sk + a * w .uk ⦄ := by
  unfold key_terms
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (factor_one hx.sk _ hx.nominal) fun f hf => spec_bind (times_one hb hf) fun t ht => ?_
  refine spec_bind (factor_one hx.uk _ hx.nominal) fun f' hf' => spec_bind (times_one ha hf') fun t' ht' => ?_
  exact holds_add (.inl rfl) ht ht' (within_refl _)
theorem key_step_spec {f lk fk b'} (hf : FieldsAre D S f B) (hx : GapAre x w b) (hl : Short x.lk.val 1 1 (fun _ => lk) b')
    {l : Slice I64} (hk : Short l.val 1 1 (fun _ => fk) b') :
    key_step f x l ⦃ r => Holds r .Q2 1 1 fun _ => B (.kb 0) * w .sk + B (.ka 0) * w .uk + Γ • lk + fk ⦄ := by
  unfold key_step
  refine spec_bind (key_terms_spec hf.ka hf.kb hx) fun t ht => ?_
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind bounds.1 fun g hg => spec_bind (gapped_spec (.inl rfl) _ g (l := x.lk.deref) (by simpa using hl) (by norm_num)) fun u hu => ?_
  refine spec_bind (holds_add (.inl rfl) ht hu (within_refl _)) fun v hv => ?_
  exact hg ▸ holds_integers (.inl rfl) hv hk
theorem own_terms_spec {e0 e1} (hx : GapAre x w 48) (six : x.bits.val = 6) {l0 l1 : Slice I64} (h0 : Short l0.val 1 1 (fun _ => e0) 48)
    (h1 : Short l1.val 1 1 (fun _ => e1) 48) : own_terms x l0 l1 ⦃ r =>
      Short r.1.val 1 1 (fun _ => w .sk * w .sk) (2 ^ 27) ∧ Short r.2.val 1 1 (fun _ => e1 * w .sk + e0 * w .uk) (2 ^ 27) ⦄ := by
  unfold own_terms
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (factor_one hx.sk _ hx.nominal) fun sk hsk => spec_bind (factor_one hx.uk _ hx.nominal) fun uk huk => ?_
  refine spec_bind (holds_of _ h1 (by norm_num)) fun a ha => spec_bind (times_one ha hsk) fun on hon => ?_
  refine spec_bind (holds_of _ h0 (by norm_num)) fun a' ha' => spec_bind (times_one ha' huk) fun on' hon' => ?_
  refine spec_bind (holds_add (.inl rfl) hon hon' (within_refl _)) fun t ht => ?_
  refine spec_bind (holds_of _ (l := x.sk.deref) (by simpa using hx.sk) (by norm_num)) fun c hc => spec_bind (times_one hc hsk) fun os hos => ?_
  have sk := hx.sk.small 0 one_pos
  refine spec_bind (integers_spec (b := 2 ^ 27) hos ((size_mul_small sk sk).trans (by norm_num)) (by norm_num)) fun y hy => ?_
  refine spec_bind (integers_spec (b := 2 ^ 27) ht ((Moulin.Engine.size_add_le ..).trans ((add_le_add (size_mul_small (h1.small 0 one_pos) sk)
    (size_mul_small (h0.small 0 one_pos) (hx.uk.small 0 one_pos))).trans (by norm_num))) (by norm_num)) fun z hz => ?_
  exact (spec_ok _).2 ⟨hy, hz⟩
theorem cut_form_spec (k : U32) (h : k.val ≤ 118) : cut_form k ⦃ v => formOf v = ⟨16384, 118 - k.val, 0⟩ ⦄ := by
  unfold cut_form moulin_core.pack.Vector.integers
  step as ⟨i, hi, _⟩
  simp [formOf, hi, n_val]
theorem cut_spec {r y} (h : Holds r .Q2 1 1 fun _ => y) (k : U32) (hk : k.val = 41 ∨ k.val = 47) :
    engine.relations.cut r k ⦃ o => bytes o.val = packed (118 - k.val) 16384 fun i => co (Moulin.Engine.cut k y) i / 2 ^ k.val ⦄ := by
  have hn := n_val
  have h := holds_one.1 h
  have q2 : (Ring.value .Q2 : ℤ) = QK := by rw [value_eq.2.1]
  have qk : (0 : ℤ) < QK ∧ (QK : ℤ) + 2 ^ 46 ≤ 2 ^ 118 := by rw [← q2]; simp [Ring.value, count, first, prime, prod_range_succ]
  let z (i : ℕ) : ℤ := rnd (co y i % QK) (2 ^ k.val)
  have range' (i) : 0 ≤ z i ∧ z i < 2 ^ (118 - k.val) ∧ z i = (co y i % QK + 2 ^ (k.val - 1)) / 2 ^ k.val := by
    have lo := Int.emod_nonneg (co y i) qk.1.ne'
    have hi := Int.emod_lt_of_pos (co y i) qk.1
    simp only [z, rnd]
    rcases hk with e | e <;> rw [e] <;> norm_num <;> omega
  unfold engine.relations.cut cut_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ ring.N rfl) fun v hv => ?_
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec U128) => s.val.length = 16384 ∧ ∀ i < j, ((s.val[i]!).val : ℤ) = z i)
    (fun s => s.val.length = 16384 ∧ ∀ i < 16384, ((s.val[i]!).val : ℤ) = z i) _ _ _ (by simp) ⟨by rw [hv.1, List.length_replicate, hn], by simp⟩ ?_ ?_) ?_
  · rintro i it it' s hi e ⟨len, hs⟩
    rw [hn] at hi
    simp only [cut_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (lift_spec h i hi) fun a ha => spec_bind (rounded_spec a k (by omega)) fun c hc => spec_bind (low_i128_spec c) fun d hd => ?_
    obtain ⟨z0, z1, z2⟩ := range' i
    have lo := Int.emod_nonneg (co y i) qk.1.ne'
    have top := Int.emod_lt_of_pos (co y i) qk.1
    have p : (0 : ℤ) < 2 ^ (k.val - 1) ∧ (2 : ℤ) ^ (k.val - 1) ≤ 2 ^ 46 ∧ (2 : ℤ) ^ (118 - k.val) ≤ 2 ^ 77 := by
      rcases hk with e | e <;> rw [e] <;> norm_num
    rw [ha, q2, wrap_eq (by rw [abs_lt]; omega), ← z2] at hc
    rw [hc, Int.bmod_eq_of_le (by omega) (by omega)] at hd
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, len], fun j hj => ?_⟩
    rw [hback, show (s.set i (IScalar.hcast .U128 d)).val = s.val.set i (IScalar.hcast .U128 d) by simp, At.get_set]
    split
    · rename_i c
      rw [← c.1, ← hd, IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), Int.emod_eq_of_lt (by omega) (by simp; omega)]
    · exact hs j (by omega)
  · rintro it it' s e ⟨len, hs⟩
    simp only [cut_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len, hn ▸ hs⟩
  rintro s ⟨len, hs⟩
  simp only [ct.open_slice, bind_tc_ok]
  refine spec_bind (cut_form_spec k (by omega)) fun w hw => ?_
  refine spec_mono (write_long_spec w hw (by omega) _ rfl s.deref (y := z) (by simpa using len) fun i hi =>
    ⟨by simpa using hs i hi, (range' i).2.1⟩) fun o ho => ?_
  rw [ho, Ring.packed, Ring.packed]
  refine congrArg _ (congrArg List.ofFn (funext fun i => congrArg Int.toNat ?_))
  rw [Moulin.Engine.cut, co_onCo, if_pos i.isLt, Int.mul_ediv_cancel _ (by positivity)]
theorem uncut_spec (k : U32) (hk : k.val = 41 ∨ k.val = 47) {T} (hT : T ≤ 128) (v : moulin_core.pack.Vector)
    (hv : formOf v = ⟨16384, 118 - k.val + Nat.clog 2 T, 0⟩) (y : Slice U8) (fit : Fits [formOf v] (bytes y.val)) :
    uncut k v y ⦃ r => Holds r .Q2 1 1 fun _ => elem 1 (fun i => 2 ^ k.val * sumsIn T (118 - k.val) 16384 (bytes y.val) i) 0 ⦄ := by
  have hn := n_val
  have c : Nat.clog 2 T ≤ 7 := (Nat.clog_le_iff_le_pow one_lt_two).2 hT
  let z := sumsIn T (118 - k.val) 16384 (bytes y.val)
  unfold uncut uncut_loop
  refine spec_bind (read_long_spec v hv (by omega) y (hv ▸ fit)) fun sums hs => ?_
  have len : sums.val.length = 16384 := by
    have := congrArg List.length hs
    rwa [Wire.length_unpack, nats, List.length_map] at this
  have at' (i) (hi : i < 16384) : ((sums.val[i]!).val : ℤ) = z i ∧ (sums.val[i]!).val < 2 ^ 84 := by
    have e : (sums.val[i]!).val = (Wire.unpack (118 - k.val + Nat.clog 2 T) 16384 (bytes y.val)).getD i 0 := by
      rw [← hs, getElem!_pos sums.val i (by omega), List.getD_eq_getElem _ _ (by rw [nats, List.length_map]; omega)]
      simp only [nats, List.getElem_map]
    refine ⟨by rw [e]; rfl, ?_⟩
    rw [e, List.getD_eq_getElem _ _ (by rw [Wire.length_unpack]; exact hi)]
    exact (Wire.unpack_lt (List.getElem_mem _)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  refine spec_bind (alloc.vec.from_elem_spec _ _ ring.N rfl) fun w hw => ?_
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec I128) => s.val.length = 16384 ∧ ∀ i < j, (s.val[i]!).val = z i)
    (fun s => Ints s.val 16384 z) _ _ _ (by simp) ⟨by rw [hw.1, List.length_replicate, hn], by simp⟩ ?_ ?_) ?_
  · rintro i it it' s hi e ⟨len', hs'⟩
    rw [hn] at hi
    simp only [uncut_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, len'], fun j hj => ?_⟩
    rw [hback, show (s.set i (UScalar.hcast .I128 a)).val = s.val.set i (UScalar.hcast .I128 a) by simp, At.get_set]
    split
    · rename_i c
      obtain ⟨e1, e2⟩ := at' i hi
      rw [getElem!_pos _ i.val (by omega), ← ha] at e1 e2
      rw [← c.1, ← e1]
      have := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I128 a (by scalar_tac))
      exact this
    · exact hs' j (by omega)
  · rintro it it' s e ⟨len', hs'⟩
    simp only [uncut_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len', hn ▸ hs'⟩
  intro s hs'
  refine spec_bind (residues_of_wide _ s.deref (x := z) (by simpa using hs') (by norm_num) fun i hi => ?_) fun r hr => ?_
  · obtain ⟨e1, e2⟩ := at' i hi
    rw [← e1, abs_of_nonneg (Int.natCast_nonneg _)]; omega
  refine spec_bind (pow2_spec k (by omega)) fun p hp => spec_mono (residues_scale hr p) fun o ho => ?_
  exact ⟨Residues.eq ho fun i hi => by
    rw [hp, mul_comm, ← coefs_elem (.inl rfl) (fun i => 2 ^ k.val * z i) i, coefs, coefs, Nat.div_eq_of_lt (by omega)], fun _ _ => in_any _⟩
end Refine.MoulinUnaided.Engine
