import Refine.Yedoma.Proof.Script.ReadBase
import Refine.Yedoma.Proof.Script.Ball
import Refine.SeedEngine.Proof.Digits
/-! # The replies to Top and the challenges -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (Words64 bit)
open Common (Bytes Vec Fq q)
open Read
open Refine.Mldsa (Poly Red rq vi ri AllUnder)

namespace Read
theorem flat_length (l : List Poly) : (flat l).length = 256 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [flat, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; rw [ih]; simp [nats]; omega
theorem flat_get (l : List Poly) (n : ℕ) (h : n < 256 * l.length) : (flat l)[n]! = ((l[n / 256]!).val[n % 256]!).val := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    have la : (nats a.val).length = 256 := by simp [nats]
    have e : flat (a :: l) = nats a.val ++ flat l := rfl
    rw [e]
    by_cases hn : n < 256
    · rw [List.getElem!_append_left _ _ _ (by omega), Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
      simp [nats, hn]
    · rw [List.getElem!_append_right _ _ _ (by omega), la, ih _ (by simp at h; omega),
        show n / 256 = (n - 256) / 256 + 1 by omega, show n % 256 = (n - 256) % 256 by omega]
      rfl
theorem ext_get {a b : List ℕ} (h : a.length = b.length) (e : ∀ n < a.length, a[n]! = b[n]!) : a = b :=
  List.ext_getElem h fun n h1 h2 => by simpa [h1, h2] using e n h1
theorem get_set {α : Type} [Inhabited α] (l : List α) (i k : ℕ) (x : α) : (l.set i x)[k]! = if i = k ∧ k < l.length then x else l[k]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases e : i = k
  · subst e
    by_cases h : i < l.length <;> simp [h]
  · simp [e]
theorem flat_set (l : List Poly) (a : Poly) (n : ℕ) (x : U32) (h : n < 256 * l.length)
    (ha : a.val = (l[n / 256]!).val.set (n % 256) x) : flat (l.set (n / 256) a) = (flat l).set n x.val := by
  refine ext_get (by simp [flat_length]) fun k hk => ?_
  rw [flat_length, List.length_set] at hk
  rw [flat_get _ _ (by simpa using hk)]
  have hl := poly_length (l[n / 256]!)
  have := h
  rw [get_set, get_set, flat_length, flat_get _ _ hk]
  by_cases e : n / 256 = k / 256
  · rw [if_pos ⟨e, by omega⟩, ha, get_set, hl, e]
    by_cases e' : n = k
    · rw [if_pos ⟨by rw [e'], by omega⟩, if_pos ⟨e', hk⟩]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg (fun h => e h.1), if_neg (fun h => e (by rw [h.1]))]
theorem cut_step {total k c : ℕ} (h : k < c) : cut total k c ≤ cut total (k + 1) c ∧ cut total (k + 1) c ≤ total := by
  have a : total * k / c ≤ total * (k + 1) / c := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have b : total * (k + 1) / c ≤ total := Nat.div_le_of_le_mul (by rw [mul_comm c]; exact Nat.mul_le_mul_left _ h)
  unfold cut
  split_ifs <;> omega
theorem top_room {p : Profile} (h : p.Valid) {s : ℕ} (hs : s < p.slots) : 0 < (p.top s).2 ∧ (p.top s).1 + (p.top s).2 ≤ 1536 := by
  obtain ⟨h1, -, h2⟩ := h.slots
  simp only [Profile.top, upTo]
  generalize p.slots = k at *
  interval_cases k <;> interval_cases s <;> simp

theorem shift_small (b : Bool) {k : ℕ} (h : k < 4) : b.toNat <<< k < U32.size := by
  rw [show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
  cases b <;> interval_cases k <;> decide
theorem put_lanes_reads (w1 : Array Poly 6#usize) (bits : Slice U64) (lane count first n : Usize) (hb : count.val ≤ 64 * bits.val.length)
    (hn : 0 < n.val) (hf : first.val + n.val ≤ 1536) (hl : lane.val + count.val ≤ 4 * n.val) :
    sign.put_lanes w1 bits lane count first n ⦃ r => flat r.val = (List.range count.val).foldl (init := flat w1.val) fun w k =>
      w.set (first.val + (lane.val + k) % n.val)
        (w[first.val + (lane.val + k) % n.val]! ||| (bit bits.val k).toNat <<< ((lane.val + k) / n.val)) ⦄ := by
  unfold sign.put_lanes sign.put_lanes_loop
  refine index_loop _ (fun j r => flat r.val = (List.range j).foldl (init := flat w1.val) fun w k =>
      w.set (first.val + (lane.val + k) % n.val)
        (w[first.val + (lane.val + k) % n.val]! ||| (bit bits.val k).toNat <<< ((lane.val + k) / n.val))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro l it it' r hl' e h
    have l6 : r.val.length = 6 := r.property
    have hm := Nat.mod_lt (lane.val + l.val) hn
    have hd : (lane.val + l.val) / n.val < 4 := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
    rw [List.range_succ, List.foldl_append, ← h]
    simp only [sign.put_lanes_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨k, hk⟩
    have kb : k.val < 256 * r.val.length := by have := Nat.mod_lt i.val hn; rw [l6]; omega
    clear h
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5, _⟩
    step as ⟨i6, hi6, _⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10, _⟩
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    step as ⟨a, ha⟩
    step as ⟨i13, hi13⟩
    step as ⟨i14, hi14, _⟩
    step as ⟨a1, back, ha1, hback⟩
    step as ⟨a2, ha2⟩
    refine ⟨_, rfl, ?_⟩
    have ek : first.val + (lane.val + l.val) % n.val = k.val := by rw [hk, hi1, hi]
    have e9 : (lane.val + l.val) / n.val = i9.val := by rw [hi9, hi8]
    have b7 : i7.val = (bit bits.val l.val).toNat := by
      have : i6.val = (bit bits.val l.val).toNat := by
        rw [_root_.Refine.SeedEngine.Proof.bit_eq, ← hi2, ← hi4, getElem!_pos bits.val i2.val (by omega), ← hi3, hi6, UScalar.val_and, hi5,
          show (1#u64 : U64).val = 1 from rfl, Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      have lt : i6.val < 2 := by rw [this]; exact Bool.toNat_lt _
      rw [hi7, UScalar.cast_val_eq, ← this]
      exact Nat.mod_eq_of_lt (lt.trans (by norm_num))
    have b10 : i10.val = (bit bits.val l.val).toNat <<< i9.val := by
      rw [hi10, b7, Nat.mod_eq_of_lt (shift_small _ (e9 ▸ hd))]
    have ea : r.val[k.val / 256]! = a := by rw [ha, ← hi11, getElem!_pos]
    have la := poly_length a
    simp only [List.foldl_cons, List.foldl_nil, ek, e9, hback, Array.set_val_eq, hi11]
    have l12 : i12.val < a.val.length := by rw [la, hi12]; exact Nat.mod_lt _ (by norm_num)
    have s2 : a2.val = (r.val[k.val / 256]!).val.set (k.val % 256) i14 := by rw [ha2, ha1, ← ha, ea, ← hi12, Array.set_val_eq]
    rw [flat_set r.val a2 k.val i14 kb s2, flat_get _ _ kb, ea, hi14, UScalar.val_or, b10, hi13, ← hi12, getElem!_pos a.val i12.val l12]
  · intro it it' r e h
    simp only [sign.put_lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable {S : Type}
theorem read_piece_reads (h64 : Words64) (I : sign.Shown S) (p : profile.Profile) (top : Slice Public) (i : Usize) (x : S)
    (w1 : Array Poly 6#usize) (hp : (Profile.of p).Valid) (h1 : p.slots.val ≤ top.val.length) (h2 : top.val.length ≤ 32) :
    Tells (sign.read_piece I p top i x w1) (Script.readPiece (shownBy I x) (.of p) top.val (flat w1.val) i.val) (flat ·.val = ·) := by
  intro b hb
  have hs : 0 < p.slots.val := hp.slots.1
  have hq : 0 < top.val.length / p.slots.val := Nat.div_pos h1 hs
  have hq' : top.val.length / p.slots.val ≤ 32 := (Nat.div_le_self _ _).trans h2
  have hm := Nat.mod_lt i.val hs
  have hm' := Nat.mod_lt i.val hq
  obtain ⟨r1, r2⟩ := top_room hp (s := i.val % p.slots.val) hm
  obtain ⟨c1, c2⟩ := cut_step (total := 4 * ((Profile.of p).top (i.val % p.slots.val)).2) hm'
  simp only [Script.readPiece, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨u, hu, l, hl, hb⟩ := hb
  split_ifs at hb with hc
  cases hb
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  obtain ⟨s, es, rfl, -⟩ := shown_bits hl
  have ps : (Profile.of p).slots = p.slots.val := rfl
  rw [ps] at hc ⊢
  unfold sign.read_piece
  step as ⟨pieces, hpc⟩
  step as ⟨i2, hi2⟩
  step as ⟨first, n, ht⟩
  rw [hi2] at ht
  rw [← ht] at r1 r2 c1 c2 hc ⊢
  have hpc : pieces.val = top.val.length / p.slots.val := by simpa using hpc
  rw [← hpc] at hq hq' hm' c1 c2 hc ⊢
  dsimp only at r1 r2 c1 c2 hc ⊢
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with cut_spec h64 i3 i4 pieces (by simp only [lanes]; omega) (by omega) (by simp only [lanes]; omega) as ⟨a, ha⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step with cut_spec h64 i5 i7 pieces (by simp only [lanes]; omega) (by omega) (by simp only [lanes]; omega) as ⟨z, hz⟩
  rw [hi3, hi4] at ha
  rw [hi5, hi7, hi6] at hz
  rw [← ha, ← hz] at c1 hc ⊢
  rw [← hz] at c2
  step as ⟨u, hu'⟩
  rw [hu', es, bind_tc_ok]
  step as ⟨i8, hi8⟩
  have hi8 : i8.val = z.val - a.val := by omega
  rw [← hi8] at hc ⊢
  exact put_lanes_reads w1 s a i8 first n hc r1 r2 (by omega)
theorem read_top_reads (h64 : Words64) (I : sign.Shown S) (p : profile.Profile) (top : Slice Public) (x : S)
    (w1 : Array Poly 6#usize) (hp : (Profile.of p).Valid) (h1 : p.slots.val ≤ top.val.length) (h2 : top.val.length ≤ 32) :
    Tells (sign.read_top I p top x w1) ((List.range top.val.length).foldlM (Script.readPiece (shownBy I x) (.of p) top.val) (flat w1.val))
      (flat ·.val = ·) := by
  intro b hb
  unfold sign.read_top sign.read_top_loop
  refine range_follows _ _ (fun _ r y _ => flat r.val = y) _ _ _ (by simp) (lift_foldlM _ _ _ _ hb) rfl ?_ ?_
  · rintro i it it' r _ ⟨⟩ y ⟨⟩ hi e rfl hy
    obtain ⟨y', hy', e'⟩ := Option.map_eq_some_iff.1 hy
    cases e'
    simp only [sign.read_top_loop.body, e, bind_tc_ok]
    step with read_piece_reads h64 I p top i x r hp h1 h2 _ hy' as ⟨o, ho⟩
    first | exact ho | exact ⟨_, rfl, ho⟩
  · intro it it' r e h
    simp only [sign.read_top_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem encode_flat (l : List Poly) (h6 : l.length = 6) (h : ∀ x ∈ flat l, x < 16) :
    AllUnder 16 l 6 ∧ Fips204.w1Encode Fips204.ml65 (vi l 6) = Common.w1Encode (vector 16 6 (flat l)) := by
  have g (n : ℕ) (hn : n < 1536) : (flat l)[n]! < 16 := by
    have : n < (flat l).length := by rw [flat_length]; omega
    rw [getElem!_pos (flat l) n this]; exact h _ (List.getElem_mem _)
  have u (i j : ℕ) (hi : i < 6) (hj : j < 256) : ((l[i]!).val[j]!).val = (flat l)[256 * i + j]! := by
    rw [flat_get _ _ (by omega), show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
  refine ⟨⟨by omega, fun i hi j hj => by rw [u i j hi hj]; exact g _ (by omega)⟩, ?_⟩
  have f : (q - 1) / (2 * Fips204.ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, Common.w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _,
    ← Vector.ofFn_getElem (xs := vi l 6), Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have i6 : i.val < 6 := i.isLt
  have e (j : Fin 256) : (vi l 6)[i.val][j].toNat = (flat l)[256 * i.val + j.val]! := by
    simp only [vi, ri, Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]
    exact u _ _ i.isLt j.isLt
  rw [Fips204.simpleBitPack_eq _ _ fun j => by rw [e, f4]; exact g _ (by omega), f4]
  refine congrArg _ (funext fun j => (e j).trans ?_)
  have := g (256 * i.val + j.val) (by omega)
  simp only [Fips204.Ntt.elt, vector, finProdFinEquiv_apply_val, ZMod.val_natCast]
  rw [show j.val + 256 * i.val = 256 * i.val + j.val by omega, List.getD_eq_getElem?_getD]
  rw [List.getElem!_eq_getElem?_getD] at this ⊢
  exact (Nat.mod_eq_of_lt this).symm
theorem try_hash_reads (h64 : Words64) (I : sign.Shown S) (t : sign.Try) (p : profile.Profile) (mu : Array U8 64#usize) (x : S)
    (hp : (Profile.of p).Valid) (h1 : p.slots.val ≤ t.top.val.length) (h2 : t.top.val.length ≤ 32) {w : List ℕ}
    (hw : (List.range t.top.val.length).foldlM (Script.readPiece (shownBy I x) (.of p) t.top.val) (flat t.w1.val) = some w)
    (h16 : ∀ a ∈ w, a < 16) : sign.Try.hash I t p mu x ⦃ b t' => b = decide (Whole (commit (bytes mu.val) w)) ∧
      Try.of t' = { Try.of t with w1 := w, cTilde := commit (bytes mu.val) w ++ .replicate 16 0, c := ball (commit (bytes mu.val) w) } ⦄ := by
  unfold sign.Try.hash
  have dv : t.top.deref.val = t.top.val := by simp
  rw [← dv] at h1 h2 hw
  step with read_top_reads h64 I p t.top.deref x t.w1 hp h1 h2 w hw as ⟨a, ha⟩
  subst ha
  obtain ⟨u, e⟩ := encode_flat a.val a.property h16
  step as ⟨s1, hs1⟩
  have hs1 : s1.val = a.val := by simp [hs1]
  rw [← hs1] at u
  step with Mldsa.commitment_hash_spec .MlDsa65 mu s1 u as ⟨ct, hct⟩
  have hct : bytes ct.val = Fips204.real.h (bytes mu.val ++ Fips204.w1Encode Fips204.ml65 (vi s1.val 6)) 48 ++ .replicate 16 0 := hct
  have hct : bytes ct.val = commit (bytes mu.val) (flat a.val) ++ .replicate 16 0 := by
    rw [hct, commit, Fips204.take_out _ (by norm_num), ← e, hs1]
  step as ⟨s2, hs2⟩
  have hs2 : s2.val = ct.val := by simp [hs2]
  have l2 : 48 ≤ s2.val.length := by rw [hs2, show ct.val.length = 64 from ct.property]; norm_num
  step with Mldsa.try_challenge_exact .MlDsa65 s2 l2 as ⟨c, good, hr, hc, hg⟩
  have hg : good = (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used ((bytes s2.val).take 48)).isSome := hg
  have hc : rq c = Fips204.toRq (Mldsa.ballLoop Fips204.real Mldsa.used 49 ((bytes s2.val).take 48)).1 := hc
  have tk : (bytes s2.val).take 48 = commit (bytes mu.val) (flat a.val) := by
    rw [hs2, hct, List.take_left' (commit_length _ _)]
  refine ⟨?_, ?_⟩
  · rw [hg, tk]; unfold Whole; exact (Bool.decide_eq_true).symm
  · have : nats c.val = ball (commit (bytes mu.val) (flat a.val)) := by rw [← nats_of_rq hr, hc, tk, ball]
    simp only [Try.of, hct, this]
end Read

variable [X : Engine] {S : Type}
theorem hash_follows (h64 : Words64) (I : sign.Shown S) (c : sign.Script) (x : S) (hp : (Profile.of c.p).Valid) :
    Follows (sign.Script.hash I c x) (Script.hash (shownBy I x) (.of c)) Eq IsScript := by
  intro b t hb
  simp only [Script.hash, run_bind, run_get, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨_, _, ⟨rfl, rfl⟩, run⟩ := hb
  unfold sign.Script.hash
  have : sign.Script.hash_loop I ⟨0#usize, c.tries.len⟩ c.p c.mu c.tries x true ⦃ v whole =>
      Script.of { c with tries := v } = t ∧ whole = b ⦄ := by
    unfold sign.Script.hash_loop
    refine range_follows _ _ (fun _ r y s => Script.of { c with tries := r.1 } = s ∧ r.2 = y) _ _ _ (by simp [Script.of]) run ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨v, whole⟩ _ _ z u hi e ⟨rfl, rfl⟩ hz
      simp only [run_bind, run_attempt, run_need, run_reply, run_setTry, run_pure] at hz
      obtain ⟨_, _, ⟨h0, e0⟩, _, _, ⟨⟨h1, h2⟩, e1⟩, w, _, ⟨_, hw, e2⟩, _, _, ⟨h16, e3⟩, _, _, e4, e5⟩ := hz
      cases e0; cases e1; cases e2; cases e3; cases e4; cases e5
      have hv : i.val < v.val.length := by simpa [Script.of] using h0
      have et : (Script.of { c with tries := v }).tries[i.val] = Try.of v.val[i.val] := by simp [Script.of]
      rw [et] at h1 h2 hw ⊢
      simp only [sign.Script.hash_loop.body, e, bind_tc_ok]
      step as ⟨t0, back, ht0, hback⟩
      rw [← ht0] at h1 h2 hw ⊢
      step with try_hash_reads h64 I t0 c.p c.mu x hp h1 h2 hw h16 as ⟨g, t1, hg, ht1⟩
      try refine ⟨_, rfl, ?_⟩
      refine ⟨?_, by rw [hg]; rfl⟩
      simp only [Script.of, hback, alloc.vec.Vec.set_val_eq, List.map_set, ht1]
    · rintro it it' ⟨v, whole⟩ e h
      simp only [sign.Script.hash_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with this as ⟨v, whole, h1, h2⟩
  exact ⟨h2, h1⟩

end Refine.Yedoma.Sign
