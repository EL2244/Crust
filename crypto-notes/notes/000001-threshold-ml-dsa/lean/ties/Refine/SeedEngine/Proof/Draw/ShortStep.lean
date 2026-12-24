import Refine.SeedEngine.Proof.Draw.ShortSums
import Refine.SeedEngine.Proof.Draw.ShortParts
/-! # One set joins the sums of all short regions -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable [Q : PrimeSums]
/-- The sums of the regions in all, where those before number j have taken one more set. -/
def AllSummed (aes : Cipher) (P : Plan) (k : keys.Keys) (streams : List (Array U8 64#usize)) (all : List Usize) (t c t' c' j : ℕ)
    (sums : List draw.short.Sums) : Prop := sums.length = all.length ∧ ∀ i (h : i < sums.length),
  if i < j then Summed aes k streams (region P (all[i]!).val) t' c' sums[i] else Summed aes k streams (region P (all[i]!).val) t c sums[i]
variable {aes : Cipher} {P : Plan} {k : keys.Keys} {streams : List (Array U8 64#usize)} {all : List Usize} {t c t' c' j : ℕ}
  {sums : List draw.short.Sums}
theorem AllSummed.at (h : AllSummed aes P k streams all t c t' c' j sums) (hj : j < sums.length) : Summed aes k streams (region P (all[j]!).val) t c sums[j] := by
  simpa using h.2 j hj
theorem AllSummed.set (h : AllSummed aes P k streams all t c t' c' j sums) {s} (hs : Summed aes k streams (region P (all[j]!).val) t' c' s) :
    AllSummed aes P k streams all t c t' c' (j + 1) (sums.set j s) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  have := h.2 i (by simpa using hi)
  by_cases e : j = i
  · subst e; simpa using hs
  · rw [List.getElem_set_ne e]
    exact (if_congr (by omega) rfl rfl).mp this
theorem AllSummed.done (h : AllSummed aes P k streams all t c t' c' all.length sums) (t'' c'' : ℕ) : AllSummed aes P k streams all t' c' t'' c'' 0 sums :=
  ⟨h.1, fun i hi => by simpa [h.1 ▸ hi] using h.2 i hi⟩

omit Q in
theorem set_weight {α : Type} [Inhabited α] {l r : List α} {w d : ℕ} (hl : d * w + w ≤ l.length) (hr : r.length = w) (e t : ℕ) (ht : t < w) :
    (l.setSlice! (d * w) r)[e * w + t]! = if e = d then r[t]! else l[e * w + t]! := by
  split
  · subst e
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · rcases Nat.lt_or_gt_of_ne ‹_› with c | c
    · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c)
      rw [Nat.succ_mul] at this
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c)
      rw [Nat.succ_mul] at this
      rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
omit Q in
theorem sets_lt (hk : Keyed k) : k.sets.val.length ≤ 2 ^ 31 := hk.sets.1.trans (by norm_num)

theorem add_set_spec (W : Words64) [X : Ext] (A : Aes X aes) {u rid} (C : Ready P k u rid streams)
    (N : WideCalls aes P k u rid streams) (all : alloc.vec.Vec Usize) (hu : ∀ r ∈ nats all.val, (region P r).stream = u) (a : Usize) {b these}
    (hs : Spans P these (nats all.val) a.val b) (weights : draw.short.Weights) (hw : Weighs k weights) (primes : alloc.vec.Vec U64)
    (hp : ∀ r ∈ nats all.val, (region P r).unit = .Prime → primes.val.length = k.sets.val.length ∧ Q.weights primes.val)
    (t : Usize) (ht : t.val < k.sets.val.length) (key : Array U8 64#usize) (hk : bytes key.val = keyAt streams t.val) (y : U32)
    (hy : IsQ y (weightQ k 0 t.val)) (sums : alloc.vec.Vec draw.short.Sums) (x : zeroize.Zeroizing (alloc.vec.Vec U32)) (held : draw.short.Held)
    (hc : c < 2 ^ 14) (hx : x.val.val.length = 1024) (hh : HeldUp (longTape aes k.terms.long (bytes key.val)) a.val (b - a.val) (b - a.val) held)
    (h : AllSummed aes P k streams all.val t.val c (t.val + 1) (c + 1) 0 sums.val) :
    draw.short.draw_loop1_loop0 a ⟨0#usize, all.len⟩ k.terms k.me k.«name» k.pairs k.sets k.seeds k.crews k.covers k.tag k.origin k.salt k.«seal» P all weights primes sums x held t
      k.sets.val[t.val] key y ⦃ terms plan sums' x' held' => terms = k.terms ∧ plan = P ∧ x'.val.val.length = 1024 ∧
        held'.val.val.length = 2 * (b - a.val) ∧
        AllSummed aes P k streams all.val t.val c (t.val + 1) (c + 1) all.val.length sums'.val ⦄ := by
  have big := umax W
  unfold draw.short.draw_loop1_loop0
  refine index_loop _ (fun j (s : alloc.vec.Vec draw.short.Sums × zeroize.Zeroizing (alloc.vec.Vec U32) × draw.short.Held) =>
    s.2.1.val.val.length = 1024 ∧ (s.2.2.val.val.length = 2 * (b - a.val) ∧ ∀ w : ℕ, (∀ r ∈ (nats all.val).take j, (region P r).unit = .Prime →
      ¬ (2 * (region P r).start.val ≤ 2 * a.val + w ∧ 2 * a.val + w < 2 * (region P r).start.val + (region P r).len.val)) →
        s.2.2.val.val[w]! = held.val.val[w]!) ∧
    AllSummed aes P k streams all.val t.val c (t.val + 1) (c + 1) j s.1.val) _ _ _ _ (by simp) ⟨hx, ⟨hh.1, fun _ _ => rfl⟩, h⟩ ?_ ?_
  · rintro j it it' ⟨sums, x, held'⟩ hj e ⟨hx, ⟨l0, same⟩, h⟩
    have hj : j.val < all.val.length := by simpa using hj
    dsimp only at hx h l0 same
    simp only [draw.short.draw_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    obtain ⟨h1, -, h2, h3, h4, -⟩ := hs.each r.val (hr ▸ List.mem_map_of_mem (List.getElem_mem _))
    step as ⟨G, hG⟩
    rw [region_eq h1] at hG
    have rm : r.val ∈ nats all.val := hr ▸ List.mem_map_of_mem (List.getElem_mem _)
    have un := hs.units _ rm
    have gm := region_mem h1
    obtain ⟨slot, hl, fam⟩ := C.ok.regions _ gm
    have hjn : j.val < (nats all.val).length := by simpa using hj
    have nx : (nats all.val).take (j.val + 1) = (nats all.val).take j.val ++ [r.val] := by
      rw [List.take_succ_eq_append_getElem hjn, hr]; simp [nats]
    have p0 : ∀ w, 2 * (region P r.val).start.val ≤ 2 * a.val + w →
        2 * a.val + w < 2 * ((region P r.val).start.val + blocksOf (region P r.val).unit (region P r.val).len.val) →
        (held'.val.val[w]!).val = wordAt (longTape aes k.terms.long (bytes key.val)) (2 * a.val + w) := fun w w1 w2 => by
      rw [same w fun i m c d => ?_, hh.2 w (by omega)]
      have im := List.mem_of_mem_take m
      have ne : i ≠ r.val := fun e => by
        have := hs.once.sublist (List.take_sublist (j.val + 1) _)
        rw [nx, List.nodup_append] at this
        exact this.2.2 i m r.val (by simp) e
      have := C.ok.apart i (hs.each i im).1 _ h1 ne c un ((hu i im).trans (hu _ rm).symm)
      rw [blocksOf_eq (.inr (.inr c)), if_neg (by simp [c])] at this
      omega
    have same' : ∀ w : ℕ, (∀ i ∈ (nats all.val).take (j.val + 1), (region P i).unit = .Prime →
        ¬ (2 * (region P i).start.val ≤ 2 * a.val + w ∧ 2 * a.val + w < 2 * (region P i).start.val + (region P i).len.val)) →
        held'.val.val[w]! = held.val.val[w]! := fun w c => same w fun i m => c i (nx ▸ List.mem_append_left _ m)
    have ha := h.at (h.1 ▸ hj)
    rw [getElem!_pos all.val _ hj, ← hr] at ha
    rw [← hG] at h2 h3 h4 un slot hl fam ha gm p0
    obtain ⟨h5, h6, h7⟩ := hs.short
    rw [cap_eq] at hl
    step as ⟨i3, e3⟩
    step as ⟨first, e4⟩
    step with unit_bytes W _ _ un as ⟨i4, e5⟩
    step as ⟨len, e6⟩
    step with holds_spec _ _ fam as ⟨f, hf⟩
    have st : setAt k t.val = (k.sets.val[t.val]).val := by rw [setAt, Residue.nats_get, getElem!_pos]
    rw [← st] at hf
    have al : all.val[j.val]! = r := by rw [getElem!_pos all.val _ hj, hr]
    have hjs : j.val < sums.val.length := h.1 ▸ hj
    rw [blocksOf_eq un] at h4 p0
    split
    · rename_i yes
      rw [unit_eq, bind_tc_ok]
      rcases un with u' | u' | u'
      · rw [if_pos (by simp [u'])]
        rw [if_neg (by simp [u'])] at e5 h4 p0
        have e6 : len.val = G.len.val := by omega
        obtain ⟨l, -⟩ := ha.words u'
        step with (hw t.val ht).1 G.slot (C.terms ▸ slot) as ⟨w, ew⟩
        have lt := (weightE_spec C.fit (C.terms ▸ slot) ht).1
        have le := Nat.mul_le_mul_right G.len.val (Nat.succ_le_of_lt lt)
        have lm := sums.val[j.val].narrow.val.property
        rw [← ew, ← e6, Nat.succ_mul] at le
        rw [← e6] at l
        step as ⟨into, e7⟩
        step as ⟨s, back, es, eb⟩
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
          uncurry_apply_pair]
        step as ⟨i6, e8⟩
        subst es
        step as ⟨s1, back1, g1, g2, g3⟩
        step as ⟨i7, e9⟩
        step as ⟨s2, g4, g5⟩
        have g2 : s1.val.length = len.val := by have : s1.val.length = _ := g2; omega
        have g5 : s2.val.length = len.val := by have : s2.val.length = _ := g5; omega
        step with add_words_spec s1 s2 (by omega) as ⟨s3, g6, g7⟩
        have hb : (back1 s3).val = sums.val[j.val].narrow.val.val.setSlice! (w.val * len.val) s3.val := by rw [g3, e7]; exact Slice.setSlice!_val _ _ _
        refine ⟨_, rfl, hx, l0, same', ?_⟩
        rw [eb, alloc.vec.Vec.set_val_eq]
        refine h.set ?_
        rw [al, ← hG]
        refine ha.add_words u' (hf.1 yes) rfl (by simp only [hb, List.length_setSlice!]) fun d hd i hi => ?_
        rw [← e6] at hi ⊢
        simp only [hb]
        rw [set_weight (by omega) (by omega) d i hi, ← ew]
        by_cases q : d = w.val
        · subst q
          rw [if_pos rfl, if_pos rfl, g7, if_pos (by omega), UScalar.val_xor, g1, g4, List.getElem!_slice _ _ _ _ (by omega),
            List.getElem!_slice _ _ _ _ (by omega), p0 _ (by omega) (by omega), e7, hk]
          congr 2; omega
        · rw [if_neg q, if_neg (Ne.symm q)]
      · rw [if_neg (by simp [u']), unit_eq, bind_tc_ok, if_pos (by simp [u'])]
        rw [if_pos u'] at e5 h4 p0
        obtain ⟨l, p⟩ := ha.strings u'
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
          uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
        step as ⟨i5, e7⟩
        step as ⟨words, g1, g2⟩
        step as ⟨s, back, es, eb⟩
        step as ⟨i6, e8⟩
        subst es
        have g2 : words.val.length = len.val := by have : words.val.length = _ := g2; omega
        have big' := sets_lt C.fit
        have m1 := Nat.mul_le_mul_right (q * q) hc.le
        have m2 := Nat.mul_le_mul_right q (ht.le.trans big')
        refine spec_bind (add_strings_spec W A _ words x.val.slice y _ key i6 (p := 2 * G.start.val) l (by omega)
          (by have : x.val.slice.val.length = 1024 := hx; omega) (by omega) (by omega) (fun i hi => ?_) hy.1
          (fun i hi => by have := (p i hi).1.2; simp only [q] at *; omega)
          fun o i hi => by have := ((p i hi).2 o).2; simp only [q] at *; omega) ?_
        · rw [g1, List.getElem!_slice _ _ _ _ (by omega), p0 _ (by omega) (by omega)]
          congr 1; omega
        · rintro ⟨s2, s3⟩ ⟨o, -, l2, l3, p2⟩
          refine (spec_ok _).2 ⟨_, rfl, l3.trans hx, l0, same', ?_⟩
          rw [eb, alloc.vec.Vec.set_val_eq]
          refine h.set ?_
          rw [al, ← hG]
          refine ha.add_strings u' (hf.1 yes) o (l2.trans l.symm) hy fun i hi => ?_
          rw [(p2 i hi).1, (p2 i hi).2, e8, hk]
          exact ⟨rfl, fun o => by rw [if_pos o]⟩
      · rw [if_neg (by simp [u']), unit_eq, bind_tc_ok, if_neg (by simp [u'])]
        rw [if_neg (by simp [u'])] at e5 h4 p0
        obtain ⟨lp, wp⟩ := hp _ rm (hG ▸ u')
        step as ⟨s, back, es, eb⟩
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
        step as ⟨i5, e7⟩
        step as ⟨s1, back1, g1, g2, g3⟩
        have g2 : s1.val.length = G.len.val := by have : s1.val.length = _ := g2; omega
        step as ⟨i6, e8⟩
        step as ⟨i7, e9⟩
        subst es
        rw [← getElem!_pos primes.val t.val (by omega)] at e8
        subst e8
        refine spec_bind (N.add G gm u' t.val c _ s1 primes.val key i7 (ha.primes u') (hf.1 yes) hc ht wp g2 (fun i hi => ?_) hk e9) ?_
        · rw [g1, List.getElem!_slice _ _ _ _ (by omega), p0 _ (by omega) (by omega), hk]
          congr 1; omega
        · rintro ⟨s2, s3⟩ ⟨o, q, l3⟩
          have hb : (back1 s3).val = held'.val.val.setSlice! first.val s3.val := by rw [g3]; exact Slice.setSlice!_val _ _ _
          refine (spec_ok _).2 ⟨_, rfl, hx, by simp only [hb, List.length_setSlice!, l0], fun w z => ?_, ?_⟩
          · have := z r.val (by simp [nx]) (hG ▸ u')
            rw [← hG] at this
            dsimp only at l3 ⊢
            rw [hb, ← same' w z]
            by_cases d : w < first.val
            · exact List.getElem!_setSlice!_prefix _ _ _ _ d
            · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
          · rw [eb, alloc.vec.Vec.set_val_eq]
            refine h.set ?_
            rw [al, ← hG]
            exact Summed.prime u' (o ▸ ha.own) q
    · rename_i no
      refine (spec_ok _).2 ⟨_, rfl, hx, l0, same', ?_⟩
      have := h.set (s := sums.val[j.val]) (by rw [al, ← hG]; exact ha.skip (mt hf.2 no) fun q => N.skip _ _ _ _ q (mt hf.2 no))
      rwa [List.set_getElem_self] at this
  · rintro it it' ⟨sums, x, held'⟩ e ⟨hx, l0, h⟩
    simp only [draw.short.draw_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hx, l0.1, by simpa using h⟩

end Refine.SeedEngine.Batch.Proof.Draw
