import Refine.OutsideTables.Proof.Values.Streams
import Refine.OutsideTables.Proof.Values.Weights
import Refine.OutsideTables.Statement.Hand
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Relay.Codes
/-! # Byte forms, streams on both fields, and rows that go round the slots -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open seed_engine (Abort)

theorem kBytes_len (y : K) : (kBytes y).length = 32 := le_length ..
theorem valBytes_len (l : Lens) (v : Vals) : (valBytes l v).length = valLen l := by
  simp [valBytes, valLen, Large.pBytes, List.length_flatMap, kBytes_len, mul_comm]
theorem valBytes_congr {l : Lens} {v w : Vals} (a : ∀ i < l.1, v.1 i = w.1 i) (b : ∀ i < l.2, v.2 i = w.2 i) : valBytes l v = valBytes l w := by
  unfold valBytes
  rw [List.map_congr_left fun i hi => a i (List.mem_range.1 hi), List.flatMap_congr fun i hi => by rw [b i (List.mem_range.1 hi)]]
theorem kOf_kBytes' (y : K) : kOf (kBytes y) = y := by
  have hi : Function.Injective fun n : Fin (2 ^ 256) => digits gen n.val := fun a b e => Fin.ext (digits_gen_inj a.isLt b.isLt e)
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [Rings.card_K]; positivity)
  obtain ⟨⟨n, hn⟩, rfl⟩ := (hi.bijective_of_nat_card_le (by rw [Rings.card_K, Nat.card_fin])).2 y
  rw [Rings.kBytes_digits hn, kOf, number_le, Nat.mod_eq_of_lt (by rwa [show 256 = 2 ^ 8 by norm_num, ← pow_mul])]
theorem chunk_flatMap (f : ℕ → Bytes) (w : ℕ) (hf : ∀ i, (f i).length = w) : ∀ (n i : ℕ), i < n →
    (((List.range n).flatMap f).drop (w * i)).take w = f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    have len : ((List.range n).flatMap f).length = w * n := by simp [List.length_flatMap, hf, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · have : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left _ c
      rw [List.drop_append_of_le_length (by rw [len]; linarith), List.take_append_of_le_length (by simp [len]; rw [Nat.mul_succ] at this; omega), ih i c]
    · rw [← len, List.drop_left, ← hf i, List.take_length]
theorem read_written (l : Lens) (v : Vals) : ∃ w ∈ readVals l (valBytes l v), (∀ i < l.1, w.1 i = v.1 i) ∧ ∀ i < l.2, w.2 i = v.2 i := by
  have len : (Large.pBytes ((List.range l.1).map v.1)).length = (l.1 * 49 + 7) / 8 := by simp [Large.pBytes]
  have e : Large.unpackP l.1 ((valBytes l v).take ((l.1 * 49 + 7) / 8)) = some (residues l.1 v.1) := by
    have lt : ∀ x ∈ residues l.1 v.1, x < P := fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact ZMod.val_lt _
    have := Batch.Proof.Codes.unpack_pack (w := 49) fun x hx => (lt x hx).trans (by decide)
    rw [valBytes, ← len, List.take_left, Large.pBytes, List.map_map, Large.unpackP]
    simp only [residues, List.length_map, List.length_range] at this lt ⊢
    rw [show (ZMod.val ∘ v.1) = fun i => (v.1 i).val from rfl, this]
    simpa [Option.filter] using fun i _ => ZMod.val_lt (v.1 i)
  refine ⟨_, by simp only [readVals, valBytes_len, if_true, e]; rfl, fun i hi => cast_residues _ hi, fun i hi => ?_⟩
  simp only
  rw [valBytes, ← len, ← List.drop_drop, List.drop_left, chunk_flatMap _ 32 (fun _ => kBytes_len _) _ _ hi, kOf_kBytes']

theorem div_iff {w i q : ℕ} (hw : 0 < w) : i / w = q ↔ w * q ≤ i ∧ i < w * q + w :=
  ⟨by rintro rfl; exact ⟨Nat.mul_div_le i w, by have := Nat.div_add_mod i w; have := Nat.mod_lt i hw; omega⟩,
    fun h => Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h.1) (by rw [Nat.add_mul, mul_comm]; omega)⟩
theorem div_mod_of {w q c : ℕ} (hc : c < w) : (w * q + c) / w = q ∧ (w * q + c) % w = c :=
  ⟨(div_iff (by omega)).2 (by omega), by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]⟩

variable (W : Words64)
include W
theorem bytes_at {l : Lens} (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32) (a) (ha : IsLens a l) : hand.bytes a ⦃ r => r.val = valLen l ⦄ := by
  obtain ⟨x, y, e, ex, ey⟩ := lens_eq ha
  have M := umax W
  unfold hand.bytes
  step as ⟨i, ei⟩
  simp only [e, List.getElem_cons_zero] at ei
  refine spec_bind (Wide.bytes_spec W i 49#usize (by rw [ei]; omega) (by simp)) fun n hn => ?_
  step as ⟨j, ej⟩
  simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at ej
  subst ei ej
  rw [show (49#usize : Usize).val = 49 from rfl] at hn
  step as ⟨k, ek⟩
  step as ⟨r, er⟩
  rw [er, hn, ek, ex, ey, valLen]
theorem put_at {l : Lens} (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32) {x v} (out : alloc.vec.Vec U8) (hx : Has l x v) (ho : out.val.length < 2 ^ 50) :
    hand.put x out ⦃ r => bytes r.val = bytes out.val ++ valBytes l v ⦄ := by
  have M := umax W; obtain ⟨l1, l2⟩ := Has.lens hx; have hk := (has_iff.1 hx).2
  unfold hand.put hand.put_loop
  step
  refine spec_bind (putP_spec W out _ (by omega) (by simp; omega) (by simpa using Has.red hx)) fun w hw => ?_
  rw [deref_val, pBytes_holds hx.1] at hw
  refine index_loop _ (fun i (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ valBytes (l.1, i) v) _ _ _ _ (by simp)
    (by simpa [valBytes] using hw) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < x.k.val.length := by simpa using hi
    have lo : o.val.length = out.val.length + valLen (l.1, i.val) := by simpa [valBytes_len] using congrArg List.length h
    simp only [valLen] at lo
    simp only [hand.put_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨c, ec⟩
    step as ⟨z, ez⟩
    exact ⟨_, rfl, by rw [ez, h, ec, hk.2 _ hi]; simp [valBytes, List.range_succ]⟩
  · intro it it' o e h
    simp only [hand.put_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l2] using h⟩
theorem take_at {l : Lens} (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32) (b : Slice U8) (a) (ha : IsLens a l) :
    hand.take b a ⦃ r => Matches (Has l) r (orElse .Malformed (readVals l (bytes b.val))) ⦄ := by
  obtain ⟨x, y, e, ex, ey⟩ := lens_eq ha
  have M := umax W
  unfold hand.take
  step as ⟨i, ei⟩
  simp only [e, List.getElem_cons_zero] at ei
  refine spec_bind (Wide.bytes_spec W i 49#usize (by rw [ei]; omega) (by simp)) fun n hn => ?_
  step as ⟨j, ej⟩
  refine spec_bind (bytes_at W h₁ h₂ a ha) fun t ht => ?_
  rw [ei, ex, show (49#usize : Usize).val = 49 from rfl] at hn
  split <;> rename_i c
  · exact (spec_ok _).2 (Take.refuse (if_neg (by rw [bytes_length, ← ht]; scalar_tac)))
  have len : b.val.length = n.val + 32 * l.2 := by rw [valLen, ← hn] at ht; scalar_tac
  step as ⟨k, ek⟩
  simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at ek
  unfold hand.take_loop
  refine spec_bind (index_loop _ (fun i (v : alloc.vec.Vec seed_engine.k.K) => Each IsK i v.val fun i => kOf (((bytes b.val).drop (n.val + 32 * i)).take 32))
    (fun v : alloc.vec.Vec seed_engine.k.K => Each IsK l.2 v.val fun i => kOf (((bytes b.val).drop (n.val + 32 * i)).take 32)) _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (by simp)⟩ ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e h
    have hi : i.val < l.2 := by rw [← ey, ← ek]; exact hi
    have := h.1
    simp only [hand.take_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s, es, ls⟩
    refine spec_bind (decodeK_spec s (by rw [es, List.slice]; simp; omega)) fun u eu => ?_
    step as ⟨w, ew⟩
    refine ⟨_, rfl, ew ▸ h.push ?_⟩
    rw [IsK, eu, es, List.slice, bytes_take, bytes_drop, List.take_take, e2, e1, show min 32 (i5.val - (n.val + 32 * i.val)) = 32 by omega]
  · intro it it' v e h
    simp only [hand.take_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [ek, ey] at h⟩
  step as ⟨s, es, ls⟩
  step as ⟨m, em⟩
  simp only [e, List.getElem_cons_zero] at em
  refine spec_bind (takeP_spec W s m (by rw [em]; omega)) fun r hr => ?_
  have eb : bytes s.val = (bytes b.val).take ((l.1 * 49 + 7) / 8) := by rw [es, ← hn]; simp [List.slice, bytes_take]
  rw [em, ex, eb] at hr
  simp only [readVals, bytes_length, len, hn, valLen, if_true]
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok, u]; rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, u]
    exact ⟨holds_cast hy (unpackP_length u) (unpackP_lt u), by rw [← hn]; exact holdsK.2 hv⟩
omit W in
theorem packs_all : Packs := fun W a l ha h₁ h₂ => ⟨bytes_at W h₁ h₂ a ha, fun _ _ out => put_at W h₁ h₂ out, fun b => take_at W h₁ h₂ b a ha,
  fun v => ⟨valBytes_len l v, read_written l v⟩⟩

omit W in
/-- The streams of a and j are added or taken off. -/
theorem mix_spec (key : Array U8 32#usize) (z) (v : Array U8 2#usize) (a j : Usize) (add : Bool) {l : Lens} {x u w y} (hv : nats v.val = [w.1, w.2])
    (hx : Has l x u) (e : pairOf (bytes key.val) (home z) w a.val j.val l.1 = some y) :
    hand.mix key z v (a, j) x add ⦃ r => Has l r (u + signed add y) ⦄ := by
  obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨l1, l2⟩ := Has.lens hx
  obtain ⟨v0, v1, ev, e0, e1⟩ : ∃ x y : U8, v.val = [x, y] ∧ x.val = w.1 ∧ y.val = w.2 := by
    have := v.property
    match e : v.val, this with
    | [x, y], _ => exact ⟨x, y, rfl, by simpa [e, nats] using hv⟩
  unfold hand.mix
  step as ⟨i, ei⟩
  simp only [ev, List.getElem_cons_zero] at ei
  refine spec_bind (stream_at key z i a j) fun s g => spec_bind (lend _) ?_
  rintro ⟨t, back⟩ ⟨et, eb⟩
  rw [ei, e0] at g
  refine spec_bind (mix_p_at g t add (v := u.1) (y := d) (by rw [et, l1]; exact hx.1) (by rw [et, l1]; exact e')) ?_
  rintro ⟨_, t'⟩ ⟨ht, -⟩
  rw [et, l1, ← eb] at ht
  replace ht : Holds l.1 (back t').val (u + signed add (d.1, drawK (stream (bytes key.val) (home z) w.2 a.val j.val) 0)).1 := by
    rw [Prod.fst_add, signed_fst]; exact ht
  simp only [uncurry_apply_pair]
  step as ⟨c, ec⟩
  split <;> rename_i em
  · have : l.2 = 0 := by rw [← l2]; simpa [ec] using em
    exact (spec_ok _).2 ⟨ht, holdsK.2 ⟨l2, fun i hi => absurd (l2 ▸ hi) (by omega)⟩⟩
  step as ⟨i', ei'⟩
  simp only [ev, List.getElem_cons_zero, List.getElem_cons_succ] at ei'
  refine spec_bind (stream_at key z i' a j) fun s g => spec_bind (lend _) ?_
  rintro ⟨k, back'⟩ ⟨ek, eb'⟩
  rw [ei', e1] at g
  refine spec_bind (mix_k_each g k (n := l.2) (v := u.2) (by rw [ek]; exact (has_iff.1 hx).2)) ?_
  rintro ⟨_, k'⟩ ⟨hk, -⟩
  refine (spec_ok _).2 ⟨ht, holdsK.2 ?_⟩
  rw [eb']
  exact hk.congr fun i _ => by simp [signed_snd]
omit W in
/-- Adds x times a weight to the first places. -/
theorem scaled_spec (x : Slice U32) (w : U32) (t : Slice U32) {n} {u v : ℕ → Fq} {c} (hx : Holds n x.val u) (hw : IsQ w c) (ht : Holds n t.val v) :
    hand.scaled x w t ⦃ r => Holds n r.val (v + u * fun _ => c) ⦄ := by
  have lx := Holds.length hx
  unfold hand.scaled hand.scaled_loop
  refine write_loop (ρ := IsQ) (fun z : Slice U32 => z.val) (fun _ _ => True) 0 v (v + u * fun _ => c) _ _ _ _ (by simp [lx]) (holdsQ.1 ht) trivial ?_ ?_
  · rintro k it it' z hi hb en - _ h
    simp only [Nat.zero_add] at hi h ⊢
    have hb : k.val < x.val.length := by simpa using hb
    simp only [hand.scaled_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    refine spec_bind (mulQ_spec b w (eb ▸ (holdsQ.1 hx).2 _ hb) hw) fun m hm => spec_bind (addQ_spec a m (ea ▸ h) hm) fun s hs => ?_
    step as ⟨z', ez⟩
    exact ⟨z', s, rfl, by simp [ez], hs⟩
  · rintro it it' z en - h
    simp only [hand.scaled_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holdsQ.2 (patch_all (by simpa [lx] using h))⟩

/-- Adds the weighed row of a to values of width 1 or 4. -/
theorem spread_spec {p : Profile} (h : Row p) (O : Slice Usize) (a : Usize) (rows' : Slice U64) (w : Usize) (out : Slice U64) {x v : ℕ → Fp}
    (hO : ∀ l ∈ nats O.val, l < p.m.val) (ha : a.val < p.m.val) (hw : w.val = 1 ∨ w.val = 4) (hr : Holds (w.val * rows p) rows'.val x)
    (ho : Holds (256 * w.val) out.val v) :
    hand.spread p O a rows' w out ⦃ r => Holds (256 * w.val) r.val (v + spread p (nats O.val) a.val w.val x) ⦄ := by
  have z := sizes h; have M := umax W
  generalize hκ : slots p = κ at *
  let new := v + spread p (nats O.val) a.val w.val x
  let upTo (s t : ℕ) (i : ℕ) : Fp := if i / w.val % κ < s ∨ i / w.val % κ = s ∧ i / w.val / κ < t then new i else v i
  unfold hand.spread hand.spread_loop0
  refine spec_bind (slots_spec W h) fun n hn => ?_
  refine index_loop _ (fun s (o : Slice U64) => Each IsP (256 * w.val) o.val (upTo s 0)) _ _ _ _ (by simp)
    ((holdsP.1 ho).congr fun i _ => (if_neg (by simp)).symm) ?_ ?_
  · intro s it it' o hs e hI
    simp only [hand.spread_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (set_spec W h O fun l hl => by have := hO l hl; omega) fun U hU => ?_
    refine spec_bind (weight_at W h U a s ha (by omega) hU hO) ?_
    rintro ⟨c, _⟩ ⟨hc, -⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (slots_spec W h) fun n1 e1 => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (slots_spec W h) fun n2 e5 => ?_
    step as ⟨T, eT⟩
    have eT : T.val = (255 + κ - s.val) / κ := by rw [eT, e5, hκ]; congr 1; omega
    have fits : ∀ t, t < T.val ↔ κ * t + s.val < 256 := fun t => by
      rw [eT, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, mul_comm t]; omega
    unfold hand.spread_loop0_loop0
    refine spec_bind (index_loop _ (fun t (o : Slice U64) => Each IsP (256 * w.val) o.val (upTo s.val t))
      (fun o : Slice U64 => Each IsP (256 * w.val) o.val (upTo (s.val + 1) 0)) _ _ _ (by simp) hI ?_ ?_) fun o h => (spec_ok _).2 ⟨_, rfl, h⟩
    · intro t jt jt' o ht e hJ
      have lt := (fits _).1 ht
      have row : t.val < rows p := by
        rw [rows, hκ, Frazil.ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, mul_comm t.val]; omega
      have at' : ∀ c < w.val, (w.val * (κ * t.val + s.val) + c) / w.val = κ * t.val + s.val ∧ (w.val * (κ * t.val + s.val) + c) % w.val = c :=
        fun c hc => div_mod_of hc
      have w0 : 0 < w.val := by omega
      have dm : (κ * t.val + s.val) % κ = s.val ∧ (κ * t.val + s.val) / κ = t.val :=
        (div_mod_of (by omega)).symm
      simp only [hand.spread_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, hand.spread_loop0_loop0_loop0]
      refine spec_bind (write_loop (ρ := IsP) (fun z : Slice U64 => z.val) (fun _ _ => True) (w.val * (κ * t.val + s.val)) (upTo s.val t.val) new _
        (fun o : Slice U64 => Each IsP (256 * w.val) o.val (upTo s.val (t.val + 1))) _ _ (by rcases hw with e | e <;> rw [e] <;> omega) hJ trivial
        ?_ ?_) fun o h => (spec_ok _).2 ⟨_, rfl, h⟩
      · rintro k kt kt' y hi hb en - ly hy
        have lr := Holds.length hr
        have big : w.val * t.val + k.val < rows'.val.length := by
          have := Nat.mul_le_mul_left w.val (show t.val + 1 ≤ rows p from row)
          rw [Nat.mul_succ] at this; omega
        simp only [hand.spread_loop0_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
        refine spec_bind (slots_spec W h) fun n3 e6 => ?_
        rw [hκ] at e6
        step as ⟨j1, f1⟩
        rw [e6] at f1
        step as ⟨j2, f2⟩
        rw [f1] at f2
        step as ⟨j3, f3⟩
        rw [f2] at f3
        step as ⟨j4, f4⟩
        rw [f3] at f4
        refine spec_bind (Slice.index_mut_usize_spec y j4 (by simpa [f4] using hi)) ?_
        rintro ⟨g, back⟩ ⟨eg, rfl⟩
        simp only [uncurry_apply_pair]
        step as ⟨j5, f5⟩
        step as ⟨j6, f6⟩
        step as ⟨r, er⟩
        have hr' := (holdsP.1 hr).2 j6.val (by omega)
        simp only [upTo, at' _ hb, dm, lt_irrefl, false_or, and_false, if_false] at hy
        refine spec_bind (mulP r c (er ▸ hr') hc) fun m hm => spec_bind (addP g m (by simpa only [eg, f4] using hy) hm) fun u hu => ?_
        refine (spec_ok _).2 ⟨_, u, rfl, by simp [f4], ?_⟩
        simp only [new, Pi.add_apply, spread, at' _ hb, hκ, dm]
        rwa [f6, f5] at hu
      · rintro kt kt' y en - hy
        simp only [hand.spread_loop0_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
        refine (spec_ok _).2 ⟨_, rfl, hy.congr fun i _ => ?_⟩
        have e := Nat.div_add_mod (i / w.val) κ
        unfold patch
        split <;> rename_i c
        · have : i / w.val = κ * t.val + s.val := (div_iff w0).2 c
          simp [upTo, this, dm]
        · refine if_congr (or_congr_right (and_congr_right fun d => ⟨fun f => by omega, fun f => ?_⟩)) rfl rfl
          refine lt_of_le_of_ne (by omega) fun f => c ?_
          rw [d, f] at e
          exact (div_iff w0).1 e.symm
    · intro jt jt' o e hJ
      simp only [hand.spread_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, hJ.congr fun i hi => if_congr ⟨fun c => by omega, fun c => ?_⟩ rfl rfl⟩
      have e := Nat.div_add_mod (i / w.val) κ
      have : i / w.val < 256 := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
      by_cases d : i / w.val % κ = s.val
      · exact .inr ⟨d, (fits _).2 (by omega)⟩
      · exact .inl (by rcases c with c | c; exacts [by omega, absurd c.2 (Nat.not_lt_zero _)])
  · intro it it' o e hI
    simp only [hand.spread_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holdsP.2 (hI.congr fun i _ => if_pos (.inl (by rw [hn, hκ]; exact Nat.mod_lt _ (by omega))))⟩

end Refine.OutsideTables.Proof
