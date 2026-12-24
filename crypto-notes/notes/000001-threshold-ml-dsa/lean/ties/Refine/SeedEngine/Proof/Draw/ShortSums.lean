import Refine.SeedEngine.Proof.Draw.Weights
import Refine.SeedEngine.Proof.Draw.Room
import Refine.SeedEngine.Proof.Draw.WideCalls
/-! # The sums of a short region -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The held sets of the family with a number under t. -/
def upTo (k : keys.Keys) (G : Region) (t : ℕ) : Finset ℕ := (Finset.range t).filter fun i => InFamily G.family (setAt k i)
theorem sum_upTo {R : Type} [AddCommMonoid R] (k : keys.Keys) (G : Region) (t : ℕ) (g : ℕ → R) :
    ∑ i ∈ upTo k G (t + 1), g i = ∑ i ∈ upTo k G t, g i + if InFamily G.family (setAt k t) then g t else 0 := by
  simp only [upTo, Finset.sum_filter, Finset.sum_range_succ]
variable [Q : PrimeSums]
/-- The sums of a region after t sets, with c products since the last reduction. -/
structure Summed (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (t c : ℕ) (s : draw.short.Sums) : Prop where
  own : s.own = true ↔ Owns G.family k.me.val
  words : G.unit = .Word → s.narrow.val.val.length = 2 ^ degreeOf k.terms * G.len.val ∧ ∀ a < 2 ^ degreeOf k.terms, ∀ w < G.len.val,
    bitsK (s.narrow.val.val[a * G.len.val + w]!).val = ∑ i ∈ upTo k G t, if weightE k G.slot.val i = a then
      bitsK (wordAt (longTape aes k.terms.long (keyAt streams i)) (2 * G.start.val + w)) else 0
  strings : G.unit = .String → s.narrow.val.val.length = 2 * G.len.val ∧ ∀ w < G.len.val,
    (((s.narrow.val.val[w]!).val : Fq) = ∑ i ∈ upTo k G t,
      weightQ k 0 i * residueAt aes k.terms.long (keyAt streams i) (4 * G.start.val + w) ∧ (s.narrow.val.val[w]!).val ≤ q + c * (q * q)) ∧
    (s.own = true → ((s.narrow.val.val[G.len.val + w]!).val : Fq) = ∑ i ∈ upTo k G t,
      (residueAt aes k.terms.long (keyAt streams i) (4 * G.start.val + w) : Fq) ∧ (s.narrow.val.val[G.len.val + w]!).val ≤ t * q)
  primes : G.unit = .Prime → Q.sums G t c s

variable {aes : Cipher} {k : keys.Keys} {streams : List (Array U8 64#usize)} {G : Region} {t c : ℕ} {s s' : draw.short.Sums}

theorem Summed.skip (h : Summed aes k streams G t c s) (hn : ¬ InFamily G.family (setAt k t))
    (hq : Q.sums G t c s → Q.sums G (t + 1) (c + 1) s) : Summed aes k streams G (t + 1) (c + 1) s := by
  refine ⟨h.own, fun u => ⟨(h.words u).1, fun a ha w hw => ?_⟩, fun u => ⟨(h.strings u).1, fun w hw => ?_⟩, fun u => hq (h.primes u)⟩
  · rw [sum_upTo, if_neg hn, add_zero]; exact (h.words u).2 a ha w hw
  · obtain ⟨⟨h1, h2⟩, h3⟩ := (h.strings u).2 w hw
    refine ⟨⟨by rw [sum_upTo, if_neg hn, add_zero]; exact h1, h2.trans (by rw [Nat.add_mul]; omega)⟩, fun o => ?_⟩
    exact ⟨by rw [sum_upTo, if_neg hn, add_zero]; exact (h3 o).1, (h3 o).2.trans (by rw [Nat.add_mul]; omega)⟩
omit Q in
theorem zero_get (n i : ℕ) : ((List.replicate n 0#u64)[i]!).val = 0 := Residue.replicate_zero rfl n i
theorem Summed.start (ho : s.own = true ↔ Owns G.family k.me.val) (hw : G.unit = .Word → s.narrow.val.val = .replicate (2 ^ degreeOf k.terms * G.len.val) 0#u64)
    (hs : G.unit = .String → s.narrow.val.val = .replicate (2 * G.len.val) 0#u64) (hq : G.unit ≠ .Prime) : Summed aes k streams G 0 0 s := by
  refine ⟨ho, fun u => ⟨by simp [hw u], fun a ha w _ => ?_⟩, fun u => ⟨by simp [hs u], fun w _ => ?_⟩, fun u => absurd u hq⟩
  · rw [hw u, zero_get]; simp [upTo]
  · rw [hs u, zero_get, zero_get]; simp [upTo]
/-- The words of set t join the sums of its weight. -/
theorem Summed.add_words (h : Summed aes k streams G t c s) (u : G.unit = .Word) (hf : InFamily G.family (setAt k t)) (ho : s'.own = s.own)
    (hl : s'.narrow.val.val.length = s.narrow.val.val.length)
    (he : ∀ a < 2 ^ degreeOf k.terms, ∀ w < G.len.val, (s'.narrow.val.val[a * G.len.val + w]!).val = if weightE k G.slot.val t = a then
      (s.narrow.val.val[a * G.len.val + w]!).val ^^^ wordAt (longTape aes k.terms.long (keyAt streams t)) (2 * G.start.val + w)
      else (s.narrow.val.val[a * G.len.val + w]!).val) : Summed aes k streams G (t + 1) (c + 1) s' := by
  refine ⟨ho ▸ h.own, fun _ => ⟨hl.trans (h.words u).1, fun a ha w hw => ?_⟩, fun u' => absurd (u.symm.trans u') nofun,
    fun u' => absurd (u.symm.trans u') nofun⟩
  rw [sum_upTo, if_pos hf, he a ha w hw, ← (h.words u).2 a ha w hw]
  split_ifs
  · exact bitsK_xor _ _
  · exact (add_zero _).symm
/-- The residues of set t join the sums. -/
theorem Summed.add_strings (h : Summed aes k streams G t c s) (u : G.unit = .String) (hf : InFamily G.family (setAt k t)) (ho : s'.own = s.own)
    (hl : s'.narrow.val.val.length = s.narrow.val.val.length) {y : U32} (hy : IsQ y (weightQ k 0 t))
    (he : ∀ w < G.len.val, (s'.narrow.val.val[w]!).val =
        (s.narrow.val.val[w]!).val + residueAt aes k.terms.long (keyAt streams t) (4 * G.start.val + w) * y.val ∧
      (s.own = true → (s'.narrow.val.val[G.len.val + w]!).val =
        (s.narrow.val.val[G.len.val + w]!).val + residueAt aes k.terms.long (keyAt streams t) (4 * G.start.val + w))) :
    Summed aes k streams G (t + 1) (c + 1) s' := by
  refine ⟨ho ▸ h.own, fun u' => absurd (u.symm.trans u') nofun, fun _ => ⟨hl.trans (h.strings u).1, fun w hw => ?_⟩,
    fun u' => absurd (u.symm.trans u') nofun⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (h.strings u).2 w hw
  have hx := residueAt_lt aes k.terms.long (keyAt streams t) (4 * G.start.val + w)
  have hm := Nat.mul_le_mul hx.le hy.1.le
  refine ⟨⟨?_, by rw [(he w hw).1, Nat.add_mul]; omega⟩, fun o => ?_⟩
  · rw [sum_upTo, if_pos hf, (he w hw).1, ← h1, ← hy.2, res]; push_cast; ring
  · rw [ho] at o
    refine ⟨?_, by have := (h3 o).2; rw [(he w hw).2 o, Nat.add_mul]; omega⟩
    rw [sum_upTo, if_pos hf, (he w hw).2 o, ← (h3 o).1]; push_cast; ring
/-- A reduction keeps the sums modulo q. -/
theorem Summed.lower (h : Summed aes k streams G t c s) (u : G.unit = .String) (ho : s'.own = s.own)
    (hl : s'.narrow.val.val.length = s.narrow.val.val.length)
    (he : ∀ w < G.len.val, (s'.narrow.val.val[w]!).val = (s.narrow.val.val[w]!).val % q ∧
      (s'.narrow.val.val[G.len.val + w]!).val = (s.narrow.val.val[G.len.val + w]!).val) : Summed aes k streams G t 0 s' := by
  refine ⟨ho ▸ h.own, fun u' => absurd (u.symm.trans u') nofun, fun _ => ⟨hl.trans (h.strings u).1, fun w hw => ?_⟩,
    fun u' => absurd (u.symm.trans u') nofun⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (h.strings u).2 w hw
  refine ⟨⟨by rw [(he w hw).1, ZMod.natCast_mod, h1], ?_⟩, fun o => by rw [(he w hw).2]; exact h3 (ho ▸ o)⟩
  have := Nat.mod_lt (s.narrow.val.val[w]!).val (show 0 < q by decide)
  rw [(he w hw).1]; omega
theorem Summed.word (h : Summed aes k streams G t c s) (u : G.unit = .Word) : Summed aes k streams G t 0 s :=
  ⟨h.own, h.words, fun u' => absurd (u.symm.trans u') nofun, fun u' => absurd (u.symm.trans u') nofun⟩
theorem Summed.prime (u : G.unit = .Prime) (ho : s.own = true ↔ Owns G.family k.me.val) (h : Q.sums G t c s) : Summed aes k streams G t c s :=
  ⟨ho, fun u' => absurd (u.symm.trans u') nofun, fun u' => absurd (u.symm.trans u') nofun, fun _ => h⟩

theorem room_spec (W : Words64) (hk : Keyed k) (G : Region) (hu : G.unit = .Word ∨ G.unit = .String) (hl : G.len.val < cap) :
    draw.short.room k G ⦃ Summed aes k streams G 0 0 ⦄ := by
  have hm := (degree_of hk.valid).1.bounds
  have big := umax W
  have hme : k.me.val < 32 := by have := hk.me; have := hk.valid.2.2.1; omega
  rw [cap_eq] at hl
  unfold draw.short.room
  rcases hu with u | u
  · simp only [u, bind_assoc, bind_tc_ok]
    step with small_spec _ hk.valid as ⟨e, he⟩
    have em : e.m.val < System.Platform.numBits := by rw [he.2.1, W]; omega
    step as ⟨i, hi⟩
    have hi : i.val = 2 ^ degreeOf k.terms * G.len.val := by
      have : 2 ^ degreeOf k.terms ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm.2.1
      have := Nat.mul_le_mul_right G.len.val this
      rw [hi, he.2.1, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt]
      simp only [Usize.size, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]; omega
    step with fromElem_spec as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step with fromElem_spec as ⟨v1, hv1⟩
    step as ⟨z1, hz1⟩
    step with knows_spec k _ hme as ⟨b, hb⟩
    exact Summed.start hb (fun _ => by rw [hz, hv, hi]) (fun u' => absurd (u.symm.trans u') nofun) (by simp [u])
  · simp only [u, bind_assoc, bind_tc_ok]
    step as ⟨i, hi⟩
    step with fromElem_spec as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step with fromElem_spec as ⟨v1, hv1⟩
    step as ⟨z1, hz1⟩
    step with knows_spec k _ hme as ⟨b, hb⟩
    exact Summed.start hb (fun u' => absurd (u.symm.trans u') nofun) (fun _ => by rw [hz, hv, hi]) (by simp [u])
theorem primes_spec [X : Ext] {P : Plan} {u rid} (N : WideCalls aes P k u rid streams) (all : Slice Usize)
    (h : ∀ r ∈ nats all.val, r < P.regions.val.length) : draw.short.primes k P all ⦃ v =>
      ∀ r ∈ nats all.val, (region P r).unit = .Prime → v.val.length = k.sets.val.length ∧ Q.weights v.val ⦄ := by
  unfold draw.short.primes draw.short.primes_loop
  refine spec_bind (index_loop _ (fun j b => b = true ↔ ∃ r ∈ nats (all.val.take j), (region P r).unit = .Prime)
    (fun b => b = true ↔ ∃ r ∈ nats all.val, (region P r).unit = .Prime) _ _ _ (by simp) (by simp [nats]) ?_ ?_) ?_
  · rintro i it it' b hi e I
    have hi : i.val < all.val.length := by simpa using hi
    simp only [draw.short.primes_loop.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    have : r.val < P.regions.val.length := h _ (hr ▸ List.mem_map_of_mem (List.getElem_mem _))
    step as ⟨G, hG⟩
    rw [unit_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, nats_append, ← hr, Bool.or_eq_true, I, hG, region_eq this]
    simp [nats, or_and_right, exists_or]
  · rintro it it' b e I
    simp only [draw.short.primes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  · intro b I
    split
    · obtain ⟨r, m, c⟩ := I.1 ‹_›
      exact spec_mono (N.weights _ (region_mem (h r m)) c) fun v hv _ _ _ => hv
    · exact (spec_ok _).2 fun r m c => absurd (I.2 ⟨r, m, c⟩) ‹_›

end Refine.SeedEngine.Batch.Proof.Draw
