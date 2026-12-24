import Refine.GlazeKeygen.Proof.Defs
/-! # Polynomials in 23 bits a value -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)


open Refine.Pingo (run_bind run_take run_orElse run_need run_pure getBits putBits getBits_iff getBits_some branch_ok branch_err residual_err)
open Refine.Pingo.Sto (cell cell_set uget umut sget grid_spec Q_val)
open ControlFlow

theorem at_eq {T : Type} [Inhabited T] (v : List (Std.Array T 256#usize)) {j c : ℕ} (hc : c < 256) : at' v (256 * j + c) = (v[j]!).val[c]! := by
  rw [at', show (256 * j + c) / 256 = j by omega, show (256 * j + c) % 256 = c by omega]
theorem polysOf_iff {v : List Ints} {n f} : v.map ip = polysOf n f ↔ Holds v n f := by
  constructor
  · intro h
    have l : v.length = n := by simpa [polysOf] using congrArg List.length h
    refine ⟨l, fun e he => ?_⟩
    have hj : e / 256 < v.length := by omega
    have := congrArg (fun x : List Fips204.R => (x[e / 256]!)[e % 256]!) h
    simp only [polysOf] at this
    rw [getElem!_pos _ (e / 256) (by simpa using hj), getElem!_pos (List.map _ _) (e / 256) (by simp; omega), List.getElem_map, List.getElem_map,
      List.getElem_range, getElem!_pos _ (e % 256) (by omega), getElem!_pos _ (e % 256) (by omega)] at this
    simp only [ip, Vector.getElem_ofFn] at this
    rw [at', getElem!_pos v _ hj, this, Nat.div_add_mod]
  · rintro ⟨l, h⟩
    refine List.ext_getElem (by simp [polysOf, l]) fun j h1 h2 => Vector.ext fun i hi => ?_
    have hj : j < v.length := by simpa using h1
    simp only [polysOf, List.getElem_map, List.getElem_range, ip, Vector.getElem_ofFn]
    rw [← h _ (by omega), at_eq _ hi, getElem!_pos v j hj]
theorem pack_eq (n) (x : ℕ → Fq) : pack n x = le (736 * n) (Pingo.An.packed (fun c => (x c).val) (256 * n)) := by
  rw [pack, Pingo.An.putBits_packed (fun c => (x c).val) _ _ fun i hi => Pingo.range_get _ _ _ hi]
  congr 1; omega
theorem pack_length (n x) : (pack n x).length = 736 * n := by rw [pack_eq, le_length]
theorem pack_congr {n} {x y : ℕ → Fq} (h : ∀ e < 256 * n, x e = y e) : pack n x = pack n y :=
  congrArg (putBits _) (List.map_congr_left fun e he => by rw [h e (List.mem_range.1 he)])
theorem val_lt23 (x : Fq) : x.val < 2 ^ 23 := (ZMod.val_lt x).trans (show q < 2 ^ 23 by decide)
theorem pack_back (n) (x : ℕ → Fq) : getBits (.replicate (256 * n) 23) (pack n x) = some ((range (256 * n)).map fun e => (x e).val) :=
  (getBits_iff ..).2 ⟨by simp, fun i hi => by
    have hi : i < 256 * n := by simpa using hi
    rw [Pingo.range_get _ _ _ hi, Pingo.replicate_get _ _ _ hi]; exact val_lt23 _, rfl⟩
theorem unpack_run (n) (b s : Bytes) (h : b.length = 736 * n) : (unpack n (b ++ s)).run = some
    ((getBits (.replicate (256 * n) 23) b).elim (.error .Malformed) fun x =>
      if ∀ v ∈ x, v < q then .ok (fun e => ((x[e]! : ℕ) : Fq), s) else .error .Malformed) := by
  simp only [unpack, run_bind, run_take, run_orElse, List.length_append, h, Nat.le_add_right, if_true, Option.bind_eq_bind, Option.bind_some,
    List.take_left' h, List.drop_left' h]
  cases getBits (.replicate (256 * n) 23) b with
  | none => rfl
  | some x =>
    simp only [Option.elim, run_need, Option.bind_some]
    by_cases c : ∀ v ∈ x, v < q
    · rw [if_pos c, if_pos c]; rfl
    · rw [if_neg c, if_neg c]
theorem unpack_pack (n x) (s : Bytes) : ∃ y, (unpack n (pack n x ++ s)).run = some (.ok (y, s)) ∧ ∀ e < 256 * n, y e = x e := by
  rw [unpack_run n _ s (pack_length n x), pack_back, Option.elim, if_pos fun v hv => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv; exact ZMod.val_lt _]
  exact ⟨_, rfl, fun e he => by rw [Pingo.range_get _ _ _ he, ZMod.natCast_zmod_val]⟩
theorem pack_digit {n x e} (h : e < 256 * n) : number (pack n x) / 2 ^ (23 * e) % 2 ^ 23 = (x e).val := by
  have := pack_back n x
  unfold getBits at this
  split at this
  · have := congrArg (·[e]!) (Option.some.inj this)
    simp only [List.length_replicate] at this
    rw [Pingo.range_get _ _ _ h, Pingo.range_get _ _ _ h, Pingo.replicate_get _ _ _ h, List.take_replicate, min_eq_left h.le, List.sum_replicate,
      smul_eq_mul, mul_comm] at this
    exact this
  · cases this
theorem pack_row (hw : Words64) (a : Poly) (g : ℕ → Fq) (j : ℕ) (ha : ∀ i < 256, (a.val[i]!).val = (g (256 * j + i)).val) (base : Bytes)
    (lb : base.length + 736 * j < 2 ^ 50) (out : Vec U8) (p : text out = base ++ pack j g) :
    pingo.wire.pack a.to_slice 23#u32 out ⦃ o => text o = base ++ pack (j + 1) g ⦄ := by
  have ly := congrArg List.length p
  rw [text, bytes_length, List.length_append, pack_length] at ly
  refine spec_mono (Pingo.pack_spec hw 23#u32 (by simp) _ out (fun x m => ?_) (by simp; omega)) fun o ho => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := ha i (by simpa using hi)
    rw [getElem!_pos _ i (by simpa using hi)] at this
    simpa [this] using val_lt23 (g (256 * j + i))
  · rw [text, ho, ← text, p, pack_eq, pack_eq, Pingo.An.packed_step _ _ fun i _ => val_lt23 _, List.append_assoc]
    refine congrArg _ (congrArg _ ?_)
    rw [show a.to_slice.length = 256 by simp]
    refine Pingo.An.putBits_packed _ 256 _ fun i hi => ?_
    rw [← ha i hi, to_slice_val, getElem!_pos _ i (by simpa [nats] using hi), getElem!_pos _ i (by simpa using hi)]; simp [nats]
variable [pingo.Keys]
theorem pack_spec (hw : Words64) (x : Slice Poly) {n g} (h : Has x.val n g) (out : Vec U8) (ho : out.length + 736 * n < 2 ^ 50) :
    store.pack x out ⦃ r => text r = text out ++ pack n g ⦄ := by
  unfold store.pack store.pack_loop
  have l := h.1
  refine index_loop _ (fun j (y : Vec U8) => text y = text out ++ pack j g) _ _ _ _ (by simp) (by simp [pack_eq, le]) ?_ ?_
  · rintro j it it' y hj e p
    have hj : j.val < n := by simpa [l] using hj
    simp only [store.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (sget x j (by omega)) ?_
    rintro _ rfl
    refine spec_bind (pack_row hw _ g _ (fun i hi => ?_) _ (by simp [text] at ho ⊢; omega) _ p) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
    rw [← (h.at hj hi).2, ZMod.val_natCast, Nat.mod_eq_of_lt (h.at hj hi).1, cell]
  · rintro it it' y e p
    simp only [store.pack_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [l] using p⟩
omit [pingo.Keys] in
theorem reduce_spec (x : Ints) (h : ∀ i < 256, |(x.val[i]!).val| < 2 ^ 50) :
    glaze.fips.reduce x ⦃ r => ∀ i < 256, (r.val[i]!).val = (((x.val[i]!).val : ℤ) : Fq).val ⦄ := by
  unfold glaze.fips.reduce glaze.fips.reduce_loop
  refine spec_mono (fill_loop _ (fun j (v : U32) => (v.val : ℤ) = (x.val[j]!).val % q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 256 := hi
    simp only [glaze.fips.reduce_loop.body, e, bind_tc_ok]
    step with Pingo.Sto.aget x i hi as ⟨u, hu⟩
    have b := h _ hi
    rw [← hu, abs_lt] at b
    have : u.val.natAbs < 2 ^ 50 := by omega
    step with Mldsa.reduce_signed_spec as ⟨v, hv⟩
    step as ⟨w, hw⟩
    exact ⟨v, by rw [hv, hu], by rw [hw]⟩
  · intro it it' y e; simp [glaze.fips.reduce_loop.body, e]
  · rintro r ⟨h1, -⟩ j hj
    have := h1 j (by simp) hj
    rw [← ZMod.val_intCast] at this
    exact_mod_cast this
theorem pack_long_spec (hw : Words64) (x : Slice Ints) {n f} (h : Holds x.val n f) (hf : ∀ e < 256 * n, |f e| < 2 ^ 50) (out : Vec U8)
    (ho : out.length + 736 * n < 2 ^ 50) : store.pack_long x out ⦃ r => text r = text out ++ pack n (f ·) ⦄ := by
  unfold store.pack_long store.pack_long_loop
  have l := h.1
  refine index_loop _ (fun j (y : Vec U8) => text y = text out ++ pack j (f ·)) _ _ _ _ (by simp) (by simp [pack_eq, le]) ?_ ?_
  · rintro j it it' y hj e p
    have hj : j.val < n := by simpa [l] using hj
    simp only [store.pack_long_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      Pingo.Nm.full_index]
    refine spec_bind (sget x j (by omega)) ?_
    rintro _ rfl
    have v (i) (hi : i < 256) : ((x.val[j.val]!).val[i]!).val = f (256 * j.val + i) := by rw [← h.2 _ (by omega), at_eq _ hi]
    refine spec_bind (reduce_spec _ fun i hi => by rw [v i hi]; exact hf _ (by omega)) fun a ha => ?_
    exact spec_bind (pack_row hw a (f ·) _ (fun i hi => by rw [ha i hi, v i hi]) _ (by simp [text] at ho ⊢; omega) _ p)
      fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
  · rintro it it' y e p
    simp only [store.pack_long_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [l] using p⟩
theorem unpack_spec (hw : Words64) (b : Slice U8) (n : ℕ) (h : b.length = 736 * n) (hn : n ≤ 64) (s : Bytes) :
    Runs (store.unpack b) (unpack n (bytes b.val ++ s)).run (Res fun v y => Has v.val n y.1 ∧ y.2 = s) := by
  rw [unpack_run n _ s (by simpa using h)]
  refine Glaze.Runs.some ?_
  have lb : b.val.length = 736 * n := h
  unfold store.unpack store.PACKED
  step as ⟨m, em⟩
  have em : m.val = n := by rw [em]; simp [lb]
  step as ⟨c, ec⟩
  step with Pingo.unpack_spec hw 23#u32 (by decide) b c (by omega) as ⟨r, hr⟩
  rw [show c.val = 256 * n by omega] at hr
  cases e : getBits (.replicate (256 * n) 23) (bytes b.val) with
  | none =>
    rw [e] at hr
    rcases r with _ | r
    · exact hr.elim
    · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 hr
  | some t =>
    rw [e] at hr
    rcases r with v | r
    swap; · exact hr.elim
    have lt : t.length = 256 * n := (getBits_some e).2.1.trans List.length_replicate
    have hv : nats v.val = t := hr
    have lv : v.val.length = 256 * n := by rw [← lt, ← hv]; simp [nats]
    have g (c : ℕ) (hc : c < 256 * n) : (v.val[c]!).val = t[c]! := by
      rw [← hv, nats, getElem!_pos v.val c (by omega), getElem!_pos _ c (by simp; omega), List.getElem_map]
    simp only [branch_ok, bind_tc_ok, Option.elim]
    step as ⟨m', em'⟩
    have em' : m'.val = n := by rw [em']; simp [lb]
    step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 m' as ⟨o, lo, _⟩
    have : store.unpack_loop ⟨0#usize, v.len⟩ v o true ⦃ o' f => o'.val.length = n ∧ (∀ c < 256 * n, (cell o'.val (c / 256) (c % 256)).val = t[c]!) ∧
        (f = true ↔ ∀ c < 256 * n, t[c]! < q) ⦄ := by
      unfold store.unpack_loop
      refine index_loop _ (fun k (y : Vec Poly × Bool) => y.1.val.length = n ∧ (∀ c < k, (cell y.1.val (c / 256) (c % 256)).val = t[c]!) ∧
        (y.2 = true ↔ ∀ c < k, t[c]! < q)) _ _ _ _ (by simp) ⟨lo.trans em', nofun, by simp⟩ ?_ ?_
      · rintro c it it' ⟨o, f⟩ hc e ⟨h1, h2, h3⟩
        have hc' : c.val < 256 * n := by simpa [lv] using hc
        dsimp only at h1 h2 h3
        simp only [store.unpack_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
        step with uget v c (by omega) as ⟨x, ex⟩
        have vx : x.val = t[c.val]! := ex ▸ g _ hc'
        step with uget v c (by omega) as ⟨x', ex'⟩
        step as ⟨j, ej⟩
        step with umut o j (by omega) as ⟨a, back, ea, eb⟩
        step as ⟨i, ei⟩
        step as ⟨a', ea'⟩
        refine ⟨_, rfl, by dsimp only; rw [eb]; simpa using h1, fun u hu => ?_, ?_⟩
        · dsimp only
          rw [eb, ea', ea, cell_set _ _ _ (by omega) (by omega)]
          by_cases d : u = c.val
          · subst d; rw [if_pos ⟨ej.symm, ei.symm⟩, ex', ← ex]; exact vx
          · rw [if_neg (by omega)]; exact h2 u (by omega)
        · dsimp only
          rw [Bool.and_eq_true, h3, Nat.forall_lt_succ_right, ← vx, ← Q_val, decide_eq_true_iff]; rfl
      · rintro it it' ⟨o, f⟩ e p
        simp only [store.unpack_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, by simpa [lv] using p⟩
    step with this as ⟨o', f, h1, h2, h3⟩
    have all : (∀ v ∈ t, v < q) ↔ ∀ c < 256 * n, t[c]! < q := ⟨fun a c hc => a _ (Pingo.Sto.bang_mem (by omega)), fun a x hx => by
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
      rw [← getElem!_pos t]; exact a c (by omega)⟩
    split
    · next yes =>
      rw [if_pos (all.2 (h3.1 yes))]
      exact (spec_ok _).2 ⟨⟨h1, fun c hc => by rw [h2 c hc]; exact ⟨h3.1 yes c hc, rfl⟩⟩, rfl⟩
    · next no => rw [if_neg fun a => no (h3.2 (all.1 a))]; exact (spec_ok _).2 rfl
theorem word_spec (b : Slice U8) (p : Usize) (h : p.val ≤ b.length) : store.word b p ⦃ w => w.val = number (bytes b.val) / 256 ^ p.val % 2 ^ 32 ⦄ := by
  have h : p.val ≤ b.val.length := h
  unfold store.word store.word_loop
  step as ⟨d, hd⟩
  have : core.cmp.Ord.min.trait_default core.cmp.OrdUsize 4#usize d ⦃ r => r.val = min 4 d.val ⦄ := by step*
  step with this as ⟨m, hm⟩
  have hd : d.val = b.val.length - p.val := by simpa using hd
  refine index_loop _ (fun x (w : U32) => w.val = number (bytes b.val) / 256 ^ p.val % 256 ^ x) _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · rintro x it it' w hx e c
    simp only [store.word_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    step as ⟨s, hs⟩
    step as ⟨z, hz, _⟩
    have yb : y.val < 2 ^ 8 := y.hBounds
    have zv : z.val = y.val * 2 ^ (8 * x.val) := by
      rw [hz, UScalar.cast_val_eq, Nat.mod_eq_of_lt (yb.trans (by decide)), hs, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
      exact Pingo.shl_lt yb (by omega)
    refine ⟨_, rfl, ?_⟩
    rw [Scalar.or_high (k := 8 * x.val) (by rw [c, ← Pingo.pow256]; exact Nat.mod_lt _ (by positivity)) zv, c, Nat.mod_pow_succ, Nat.div_div_eq_div_mul,
      ← pow_add, ← hi, Pingo.number_digit _ _ (by simp; omega), Pingo.bytes_get _ _ (by omega), ← hy, Pingo.pow256 x.val, Nat.mul_comm y.val]
  · rintro it it' w e c
    simp only [store.word_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [c, hm]
    by_cases g : 4 ≤ d.val
    · rw [min_eq_left g]; rfl
    · have : number (bytes b.val) / 256 ^ p.val < 256 ^ d.val := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show d.val + p.val = (bytes b.val).length by simp; omega]; exact number_lt _
      rw [min_eq_right (by omega), Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (this.trans_le ((Nat.pow_le_pow_right (by norm_num) (show d.val ≤ 4 by omega)).trans (by norm_num)))]
omit [pingo.Keys] in
theorem digit_eq (N c : ℕ) : N / 256 ^ (23 * c / 8) % 2 ^ 32 / 2 ^ (23 * c % 8) % 2 ^ 23 = N / 2 ^ (23 * c) % 2 ^ 23 := by
  have r : 23 * c % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [show 2 ^ 32 = 2 ^ (23 * c % 8) * 2 ^ (32 - 23 * c % 8) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, Pingo.pow256, ← pow_add, Nat.div_add_mod]
omit [pingo.Keys] in
theorem modpm_eq (w : ℕ) : Fips204.modpm ((w % q : ℕ) : ℤ) q = (w : Fq).valMinAbs := by
  have := Nat.mod_lt w (show 0 < q by decide)
  rw [ZMod.valMinAbs_def_pos, ZMod.val_natCast, Fips204.modpm]
  simp only [q] at this ⊢
  split_ifs <;> omega
theorem unpack_long_spec (hw : Words64) (b : Slice U8) (n : ℕ) (h : b.length = 736 * n) (hn : n ≤ 64) : store.unpack_long b ⦃ v =>
    Holds v.val n fun e => ((number (bytes b.val) / 2 ^ (23 * e) % 2 ^ 23 : ℕ) : Fq).valMinAbs ⦄ := by
  have lb : b.val.length = 736 * n := h
  unfold store.unpack_long store.PACKED store.unpack_long_loop
  step as ⟨m, em⟩
  have em : m.val = n := by rw [em]; simp [lb]
  step with grid_spec (inst := core.clone.CloneI64) (fun _ => rfl) 0#i64 m as ⟨o, lo, _⟩
  step as ⟨z, ez⟩
  have ez : z.val = 256 * n := by rw [ez]; simp [lo, em]
  refine index_loop _ (fun k (y : Vec Ints) => y.val.length = n ∧ ∀ c < k, (cell y.val (c / 256) (c % 256)).val =
    ((number (bytes b.val) / 2 ^ (23 * c) % 2 ^ 23 : ℕ) : Fq).valMinAbs) _ _ _ _ (by simp) ⟨by omega, nofun⟩ ?_ ?_
  · rintro c it it' o hc e ⟨h1, h2⟩
    simp only [store.unpack_long_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨a, ea⟩
    step as ⟨p, ep⟩
    step with word_spec b p (by omega) as ⟨w, ew⟩
    step as ⟨a', ea'⟩
    step as ⟨r, er⟩
    step as ⟨s, es, _⟩
    step as ⟨u, eu, _⟩
    have eu : u.val = 2 ^ 23 := by rw [eu]; simp [U32.size, U32.numBits]
    step as ⟨k, ek⟩
    have ev : (s &&& k).val = number (bytes b.val) / 2 ^ (23 * c.val) % 2 ^ 23 := by
      rw [Scalar.and_low (k := 23) (by omega), es, Nat.shiftRight_eq_div_pow, ew, er, ep, ea, ea', digit_eq]
    have lt : (s &&& k).val < 2 ^ 23 := ev ▸ Nat.mod_lt _ (by norm_num)
    step with Mldsa.reduce_once_spec (s &&& k) (by simp only [q]; omega) as ⟨v, hv⟩
    step with Mldsa.centre_spec v (hv ▸ Nat.mod_lt _ (by decide)) as ⟨x, hx⟩
    step as ⟨j, ej⟩
    step with umut o j (by omega) as ⟨y, back, ey, eb⟩
    step as ⟨i, ei⟩
    step as ⟨y', ey'⟩
    refine ⟨_, rfl, by rw [eb]; simpa using h1, fun d hd => ?_⟩
    rw [eb, ey', ey, cell_set _ _ _ (by omega) (by omega)]
    by_cases g : d = c.val
    · subst g
      rw [if_pos ⟨ej.symm, ei.symm⟩, ← ev, ← modpm_eq, ← hv, ← hx]; scalar_tac
    · rw [if_neg (by omega)]; exact h2 d (by omega)
  · rintro it it' o e p
    simp only [store.unpack_long_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, p.1, fun c hc => p.2 c (by omega)⟩

end Refine.GlazeKeygen
