import Refine.Seed.Statement.Hash
import Refine.Mldsa.Proof.Keccak
import Rust.Std.Spec
set_option linter.unusedSimpArgs false

/-! # The bodies of hash.rs are cSHAKE256, SHAKE128 and SHA3-256 under their labels -/

namespace Refine.Seed.Hash
open Aeneas Aeneas.Std Aeneas.Std.WP varve_hash
open Common (Bytes)
open Rust (bytes byte le nats)
open Fips204.Keccak (cshake256 spongeP shake128 sha3 encodeString)
open Refine.Mldsa

@[step] theorem start_spec (l x : Slice U8) (h : l.val ≠ []) (h2 : l.val.length < 2 ^ 61) :
    hash.start l x ⦃ h => Took h 136 24 0x04 (cshakeHead [] (bytes l.val) ++ bytes x.val) ⦄ := by
  unfold hash.start
  step*
@[step] theorem bytes_spec (N : Usize) (h : mldsa.keccak.Xof) {r n d M} (ht : Took h r n d M) :
    hash.bytes N h ⦃ y => bytes y.val = first N.val (spongeP r n d M) ⦄ := by
  unfold hash.bytes
  step*
  simp_all [first, Refine.Mldsa.read]
@[step] theorem start_spec' (l x : Slice U8) (h : l.val ≠ []) (h2 : l.val.length < 2 ^ 61) :
    varve_keys_hash.varve.hash.start l x ⦃ h => Took h 136 24 0x04 (cshakeHead [] (bytes l.val) ++ bytes x.val) ⦄ := start_spec l x h h2
@[step] theorem bytes_spec' (N : Usize) (h : mldsa.keccak.Xof) {r n d M} (ht : Took h r n d M) :
    varve_keys_hash.varve.hash.bytes N h ⦃ y => bytes y.val = first N.val (spongeP r n d M) ⦄ := bytes_spec N h ht
theorem fc {N : ℕ} (L X M : Bytes) (hs : L ≠ []) (h : M = cshakeHead [] L ++ X) :
    first N (spongeP 136 24 0x04 M) = first N (cshake256 L X) := by subst h; rw [labelled_eq _ _ hs]
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [Rust.le_succ, Rust.le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1; ext; simp [Nat.mod_mul_right_mod]
theorem cast8 (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← Rust.le_one, ← le_mod 1 x.val]; congr 1; simp
theorem cast32 (x : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val = le 4 x.val := by
  rw [Rust.u32_to_le, ← le_mod 4 x.val]; congr 1; simp
theorem heads : (labels.map (cshakeHead [])).Nodup ∧ (∀ l ∈ labels, (cshakeHead [] l).length = 136) := by
  show (labels.map fun l => cshakeHead [] l).Nodup ∧ _
  simp only [labels, cshakeHead, Fips204.Keccak.bytepad, encodeString, Fips204.Keccak.leftEncode]
  decide +kernel
theorem sampler : Sampler := by
  intro f n c l h
  simp only [sample] at h
  split at h <;> [skip; simp at h]
  obtain rfl := Option.some.inj h
  refine ⟨by simp [*], fun x hx => by simpa using (List.mem_filter.1 (List.mem_of_mem_take hx)).2, fun c' hc => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  simp only [sample, List.range_add, List.map_append, List.filter_append, List.length_append]
  rw [if_pos (by omega), List.take_append_of_le_length ‹_›]

def kept (f : ℕ → Fin 256) (c : ℕ) : List ℕ := ((List.range c).map (cand f)).filter (· < 3329)
theorem sample_kept (f n c) : sample f n c = if n ≤ (kept f c).length then some ((kept f c).take n) else none := rfl
theorem low_cand (x y a b r : U16) (hx : x.val < 256) (ha : a.val = y.val &&& 15) (hb : b.val = (a.val <<< 8) % U16.size)
    (hr : r.val = x.val ||| b.val) : r.val = x.val + y.val % 16 * 256 := by
  have : a.val = y.val % 16 := by rw [ha]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have hb' : b.val = (y.val % 16) <<< 8 := by
    rw [hb, this, Nat.mod_eq_of_lt]; simp [Nat.shiftLeft_eq, U16.size, U16.numBits]; omega
  rw [hr, hb', Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
theorem high_cand (y z a b r : U16) (hy : y.val < 256) (hz : z.val < 256) (ha : a.val = y.val >>> 4)
    (hb : b.val = (z.val <<< 4) % U16.size) (hr : r.val = a.val ||| b.val) : r.val = y.val / 16 + z.val * 16 := by
  have : a.val = y.val / 16 := by rw [ha, Nat.shiftRight_eq_div_pow]
  have hb' : b.val = z.val <<< 4 := by
    rw [hb, Nat.mod_eq_of_lt]; simp [Nat.shiftLeft_eq, U16.size, U16.numBits]; omega
  rw [hr, hb', this, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
theorem push_kept (f : ℕ → Fin 256) (c : ℕ) (n : Usize) (o : alloc.vec.Vec U16) (x : U16)
    (ho : nats o.val = (kept f c).take n.val) (hx : x.val = cand f c) :
    (if decide (x.val < 3329) = true then (if o.len < n then o.push x else .ok o) else .ok o)
      ⦃ v => nats v.val = (kept f (c + 1)).take n.val ⦄ := by
  have hl : o.val.length = min n.val (kept f c).length := by simpa [nats] using congrArg List.length ho
  have e : kept f (c + 1) = kept f c ++ if x.val < 3329 then [x.val] else [] := by
    simp only [kept, List.range_succ, List.map_append, List.filter_append, hx]; split <;> simp [*]
  rw [e]
  by_cases h : x.val < 3329
  · simp only [h, decide_true, if_true]
    split
    · have : (kept f c).length < n.val := by scalar_tac
      step as ⟨v, hv⟩
      rw [List.take_of_length_le (by omega)] at ho
      rw [List.take_of_length_le (by simp; omega), hv, ← ho]; simp [nats]
    · have : n.val ≤ (kept f c).length := by scalar_tac
      simp [List.take_append_of_le_length this, ho]
  · simp [h, ho]
theorem loop_dspec {α β : Type} (body : α → Result (ControlFlow α β)) (I : α → Prop) (post : β → Prop)
    (hb : ∀ x, I x → body x ⦃ r => match r with | .done y => post y | .cont x' => I x' ⦄) :
    ∀ x, I x → loop body x ⦃ y => post y ⦄div := by
  refine loop.fixpoint_induct body (fun g => ∀ x, I x → dspec (g x) post) ?_ ?_
  · exact Lean.Order.admissible_pi_apply _ fun x => Lean.Order.admissible_pi _ fun _ => dspec_admissible post
  · intro g hg x hx
    obtain ⟨r, er, hr⟩ := spec_imp_exists (hb x hx)
    simp only [er, bind_tc_ok]
    cases r with
    | cont x' => simpa using hg x' hr
    | done y => simpa using hr
theorem loop_count {α β : Type} (body : α → Result (ControlFlow α β)) (I : α → ℕ → Prop) (c : ℕ) (post : β → Prop)
    (hb : ∀ x t, I x t → body x ⦃ r => match r with | .done y => post y | .cont x' => t < c ∧ I x' (t + 1) ⦄) :
    ∀ x, I x 0 → loop body x ⦃ y => post y ⦄ := by
  suffices h : ∀ m t x, c - t = m → I x t → loop body x ⦃ y => post y ⦄ from fun x => h _ 0 x rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t x hm hx
    obtain ⟨r, er, hr⟩ := spec_imp_exists (hb x t hx)
    rw [loop]
    simp only [er, bind_tc_ok]
    cases r with
    | cont x' => simpa using ih _ (by have := hr.1; omega) (t + 1) x' rfl hr.2
    | done y => simpa using hr
theorem read_getD (f : ℕ → Fin 256) (i n k : ℕ) (h : k < n) : (read f i n).getD k 0 = f (i + k) := by
  simp [Refine.Mldsa.read, h, List.getD_eq_getElem?_getD]

theorem keep_spec (f : ℕ → Fin 256) (t : ℕ) (b : Array U8 24#usize) (n : Usize) (out : alloc.vec.Vec U16)
    (hb : bytes b.val = read f (24 * t) 24) (ho : nats out.val = (kept f (16 * t)).take n.val) :
    hash.keep b n out ⦃ v => nats v.val = (kept f (16 * (t + 1))).take n.val ⦄ := by
  unfold hash.keep hash.keep_loop
  refine Rust.index_loop _ (fun k (v : alloc.vec.Vec U16) => nats v.val = (kept f (16 * t + 2 * k)).take n.val) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' s hi e hI
    have hi8 : i.val < 8 := by simpa using hi
    have hx : ∀ k (hk : k < 24), (b.val[k]'(by simpa using hk)).val = (f (24 * t + k)).val := by
      intro k hk
      have := congrArg (fun l : Bytes => (l.getD k 0).val) hb
      simp only [Rust.bytes_getD (show k < b.val.length by simpa using hk)] at this
      rwa [read_getD _ _ _ _ hk] at this
    unfold hash.keep_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨x, hx1⟩
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨y, hy1⟩
    step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨z, hz1⟩
    step as ⟨i9, h9⟩; step as ⟨i10, h10⟩; step as ⟨fst, hf⟩
    step as ⟨i11, h11⟩; step as ⟨i12, h12⟩; step as ⟨snd, hs⟩
    have ex : x.val = (f (24 * t + 3 * i.val)).val := by rw [← hx (3 * i.val) (by omega)]; simp [hx1, h2, h1]
    have ey : y.val = (f (24 * t + (3 * i.val + 1))).val := by rw [← hx (3 * i.val + 1) (by omega)]; simp [hy1, h5, h4, h3]
    have ez : z.val = (f (24 * t + (3 * i.val + 2))).val := by rw [← hx (3 * i.val + 2) (by omega)]; simp [hz1, h8, h7, h6]
    have c1 : fst.val = cand f (16 * t + 2 * i.val) := by
      have : 3 * ((16 * t + 2 * i.val) / 2) = 24 * t + 3 * i.val := by omega
      rw [cand, if_pos (by omega), this, ← ex, Nat.add_assoc, ← ey]
      exact low_cand x y i9 i10 fst (by omega) (by simpa using h9) (by simpa using h10) (by simpa using hf)
    have c2 : snd.val = cand f (16 * t + 2 * i.val + 1) := by
      have : 3 * ((16 * t + 2 * i.val + 1) / 2) = 24 * t + 3 * i.val := by omega
      rw [cand, if_neg (by omega), this, Nat.add_assoc, Nat.add_assoc, ← ey, ← ez]
      exact high_cand y z i11 i12 snd (by omega) (by omega) (by simpa using h11) (by simpa using h12) (by simpa using hs)
    step as ⟨a, ha⟩; step as ⟨b1, hb1⟩
    have hP : (field.P).val = 3329 := by simp [field.P]
    have e1 : b1 = decide (fst.val < 3329) := by rw [hb1, ha]; simp [hP]
    have k1 := push_kept f (16 * t + 2 * i.val) n s fst hI c1
    rw [← e1] at k1
    refine WP.spec_bind (Pₘ := fun r => r.2 = it' ∧ nats r.1.val = (kept f (16 * t + 2 * i.val + 1)).take n.val) ?_ ?_
    · cases b1
      · simpa using k1
      · simp only [if_true] at k1 ⊢
        step with k1 as ⟨v, hv⟩
        exact hv
    · rintro ⟨o1, it2⟩ ⟨rfl, hI1⟩
      step as ⟨a2, ha2⟩; step as ⟨b2, hb2⟩
      have e2 : b2 = decide (snd.val < 3329) := by rw [hb2, ha2]; simp [hP]
      have k2 := push_kept f (16 * t + 2 * i.val + 1) n o1 snd hI1 c2
      rw [← e2] at k2
      rw [show 16 * t + 2 * (i.val + 1) = 16 * t + 2 * i.val + 1 + 1 by omega]
      cases b2
      · simpa using k2
      · simp only [if_true] at k2 ⊢
        split
        · rw [if_pos ‹_›] at k2
          step with k2 as ⟨v, hv⟩
          exact ⟨_, rfl, hv⟩
        · rw [if_neg ‹_›] at k2
          simpa using k2
  · intro it it' s e hI
    unfold hash.keep_loop.body
    simp only [e, bind_tc_ok]
    simpa [Nat.mul_add] using hI

theorem body_spec (f : ℕ → Fin 256) (n : Usize) (t : ℕ) (out : alloc.vec.Vec U16) (s : mldsa.keccak.Stream)
    (hg : Gives s f (24 * t)) (ho : nats out.val = (kept f (16 * t)).take n.val) :
    hash.values_loop.body n out s ⦃ r => match r with
      | .done v => sample f n.val (16 * t) = some (nats v.val)
      | .cont x => (kept f (16 * t)).length < n.val ∧ Gives x.2 f (24 * (t + 1)) ∧ nats x.1.val = (kept f (16 * (t + 1))).take n.val ⦄ := by
  have hl : out.val.length = min n.val (kept f (16 * t)).length := by simpa [nats] using congrArg List.length ho
  unfold hash.values_loop.body
  dsimp only
  split
  · step as ⟨sl, back, h1, h2⟩
    step as ⟨s1, y, hy1, hy2, hy3⟩
    have hlen : sl.val.length = 24 := by simp [h1]
    step with keep_spec f t (back y) n out (by simp_all) ho as ⟨v, hv⟩
    refine ⟨by scalar_tac, ?_, hv⟩
    rwa [hlen, ← Nat.mul_succ] at hy3
  · have : n.val ≤ (kept f (16 * t)).length := by scalar_tac
    simp [sample_kept, this, ho]

theorem values_spec (h : mldsa.keccak.Xof) (k : Usize) {r n d M} (ht : Took h r n d M) :
    GivesValues (hash.values h k) (spongeP r n d M) k.val := by
  obtain ⟨s, es, hs⟩ := spec_imp_exists (finish_spec h ht)
  have e : hash.values h k = hash.values_loop k (alloc.vec.Vec.with_capacity U16 k) s := by simp [hash.values, es]
  rw [e]
  unfold hash.values_loop
  set f := spongeP r n d M
  let I : alloc.vec.Vec U16 × mldsa.keccak.Stream → ℕ → Prop :=
    fun x t => Gives x.2 f (24 * t) ∧ nats x.1.val = (kept f (16 * t)).take k.val
  have h0 : I (alloc.vec.Vec.with_capacity U16 k, s) 0 := ⟨hs, by simp [kept, nats, alloc.vec.Vec.with_capacity]⟩
  constructor
  · refine loop_dspec _ (fun x => ∃ t, I x t) _ ?_ _ ⟨0, h0⟩
    rintro ⟨o, s⟩ ⟨t, h1, h2⟩
    refine spec_mono (body_spec f k t o s h1 h2) ?_
    rintro (x | v) hr
    · exact ⟨t + 1, hr.2⟩
    · exact ⟨_, hr⟩
  · intro c l hc
    refine loop_count _ I c _ ?_ _ h0
    rintro ⟨o, s⟩ t ⟨h1, h2⟩
    refine spec_mono (body_spec f k t o s h1 h2) ?_
    rintro (x | v) hr
    · refine ⟨?_, hr.2⟩
      by_contra hn
      have := (sampler f _ _ _ hc).2.2 (16 * t) (by omega)
      rw [sample_kept, if_neg (by omega)] at this; cases this
    · have a := (sampler f _ _ _ hc).2.2 (max c (16 * t)) (le_max_left _ _)
      have b := (sampler f _ _ _ hr).2.2 (max c (16 * t)) (le_max_right _ _)
      exact (Option.some.inj (a.symm.trans b)).symm

theorem keep_spec' (f : ℕ → Fin 256) (t : ℕ) (b : Array U8 24#usize) (n : Usize) (out : alloc.vec.Vec U16)
    (hb : bytes b.val = read f (24 * t) 24) (ho : nats out.val = (kept f (16 * t)).take n.val) :
    varve_keys_hash.varve.hash.keep b n out ⦃ v => nats v.val = (kept f (16 * (t + 1))).take n.val ⦄ := by
  unfold varve_keys_hash.varve.hash.keep varve_keys_hash.varve.hash.keep_loop
  refine Rust.index_loop _ (fun k (v : alloc.vec.Vec U16) => nats v.val = (kept f (16 * t + 2 * k)).take n.val) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' s hi e hI
    have hi8 : i.val < 8 := by simpa using hi
    have hx : ∀ k (hk : k < 24), (b.val[k]'(by simpa using hk)).val = (f (24 * t + k)).val := by
      intro k hk
      have := congrArg (fun l : Bytes => (l.getD k 0).val) hb
      simp only [Rust.bytes_getD (show k < b.val.length by simpa using hk)] at this
      rwa [read_getD _ _ _ _ hk] at this
    unfold varve_keys_hash.varve.hash.keep_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨x, hx1⟩
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨y, hy1⟩
    step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨z, hz1⟩
    step as ⟨i9, h9⟩; step as ⟨i10, h10⟩; step as ⟨fst, hf⟩
    step as ⟨i11, h11⟩; step as ⟨i12, h12⟩; step as ⟨snd, hs⟩
    have ex : x.val = (f (24 * t + 3 * i.val)).val := by rw [← hx (3 * i.val) (by omega)]; simp [hx1, h2, h1]
    have ey : y.val = (f (24 * t + (3 * i.val + 1))).val := by rw [← hx (3 * i.val + 1) (by omega)]; simp [hy1, h5, h4, h3]
    have ez : z.val = (f (24 * t + (3 * i.val + 2))).val := by rw [← hx (3 * i.val + 2) (by omega)]; simp [hz1, h8, h7, h6]
    have c1 : fst.val = cand f (16 * t + 2 * i.val) := by
      have : 3 * ((16 * t + 2 * i.val) / 2) = 24 * t + 3 * i.val := by omega
      rw [cand, if_pos (by omega), this, ← ex, Nat.add_assoc, ← ey]
      exact low_cand x y i9 i10 fst (by omega) (by simpa using h9) (by simpa using h10) (by simpa using hf)
    have c2 : snd.val = cand f (16 * t + 2 * i.val + 1) := by
      have : 3 * ((16 * t + 2 * i.val + 1) / 2) = 24 * t + 3 * i.val := by omega
      rw [cand, if_neg (by omega), this, Nat.add_assoc, Nat.add_assoc, ← ey, ← ez]
      exact high_cand y z i11 i12 snd (by omega) (by omega) (by simpa using h11) (by simpa using h12) (by simpa using hs)
    step as ⟨a, ha⟩; step as ⟨b1, hb1⟩
    have hP : (varve.field.P).val = 3329 := by simp [varve.field.P]
    have e1 : b1 = decide (fst.val < 3329) := by rw [hb1, ha]; simp [hP]
    have k1 := push_kept f (16 * t + 2 * i.val) n s fst hI c1
    rw [← e1] at k1
    refine WP.spec_bind (Pₘ := fun r => r.2 = it' ∧ nats r.1.val = (kept f (16 * t + 2 * i.val + 1)).take n.val) ?_ ?_
    · cases b1
      · simpa using k1
      · simp only [if_true] at k1 ⊢
        step with k1 as ⟨v, hv⟩
        exact hv
    · rintro ⟨o1, it2⟩ ⟨rfl, hI1⟩
      step as ⟨a2, ha2⟩; step as ⟨b2, hb2⟩
      have e2 : b2 = decide (snd.val < 3329) := by rw [hb2, ha2]; simp [hP]
      have k2 := push_kept f (16 * t + 2 * i.val + 1) n o1 snd hI1 c2
      rw [← e2] at k2
      rw [show 16 * t + 2 * (i.val + 1) = 16 * t + 2 * i.val + 1 + 1 by omega]
      cases b2
      · simpa using k2
      · simp only [if_true] at k2 ⊢
        split
        · rw [if_pos ‹_›] at k2
          step with k2 as ⟨v, hv⟩
          exact ⟨_, rfl, hv⟩
        · rw [if_neg ‹_›] at k2
          simpa using k2
  · intro it it' s e hI
    unfold varve_keys_hash.varve.hash.keep_loop.body
    simp only [e, bind_tc_ok]
    simpa [Nat.mul_add] using hI

theorem body_spec' (f : ℕ → Fin 256) (n : Usize) (t : ℕ) (out : alloc.vec.Vec U16) (s : mldsa.keccak.Stream)
    (hg : Gives s f (24 * t)) (ho : nats out.val = (kept f (16 * t)).take n.val) :
    varve_keys_hash.varve.hash.values_loop.body n out s ⦃ r => match r with
      | .done v => sample f n.val (16 * t) = some (nats v.val)
      | .cont x => (kept f (16 * t)).length < n.val ∧ Gives x.2 f (24 * (t + 1)) ∧ nats x.1.val = (kept f (16 * (t + 1))).take n.val ⦄ := by
  have hl : out.val.length = min n.val (kept f (16 * t)).length := by simpa [nats] using congrArg List.length ho
  unfold varve_keys_hash.varve.hash.values_loop.body
  dsimp only
  split
  · step as ⟨sl, back, h1, h2⟩
    step as ⟨s1, y, hy1, hy2, hy3⟩
    have hlen : sl.val.length = 24 := by simp [h1]
    step with keep_spec' f t (back y) n out (by simp_all) ho as ⟨v, hv⟩
    refine ⟨by scalar_tac, ?_, hv⟩
    rwa [hlen, ← Nat.mul_succ] at hy3
  · have : n.val ≤ (kept f (16 * t)).length := by scalar_tac
    simp [sample_kept, this, ho]

theorem values_spec' (h : mldsa.keccak.Xof) (k : Usize) {r n d M} (ht : Took h r n d M) :
    GivesValues (varve_keys_hash.varve.hash.values h k) (spongeP r n d M) k.val := by
  obtain ⟨s, es, hs⟩ := spec_imp_exists (finish_spec h ht)
  have e : varve_keys_hash.varve.hash.values h k = varve_keys_hash.varve.hash.values_loop k (alloc.vec.Vec.with_capacity U16 k) s := by simp [varve_keys_hash.varve.hash.values, es]
  rw [e]
  unfold varve_keys_hash.varve.hash.values_loop
  set f := spongeP r n d M
  let I : alloc.vec.Vec U16 × mldsa.keccak.Stream → ℕ → Prop :=
    fun x t => Gives x.2 f (24 * t) ∧ nats x.1.val = (kept f (16 * t)).take k.val
  have h0 : I (alloc.vec.Vec.with_capacity U16 k, s) 0 := ⟨hs, by simp [kept, nats, alloc.vec.Vec.with_capacity]⟩
  constructor
  · refine loop_dspec _ (fun x => ∃ t, I x t) _ ?_ _ ⟨0, h0⟩
    rintro ⟨o, s⟩ ⟨t, h1, h2⟩
    refine spec_mono (body_spec' f k t o s h1 h2) ?_
    rintro (x | v) hr
    · exact ⟨t + 1, hr.2⟩
    · exact ⟨_, hr⟩
  · intro c l hc
    refine loop_count _ I c _ ?_ _ h0
    rintro ⟨o, s⟩ t ⟨h1, h2⟩
    refine spec_mono (body_spec' f k t o s h1 h2) ?_
    rintro (x | v) hr
    · refine ⟨?_, hr.2⟩
      by_contra hn
      have := (sampler f _ _ _ hc).2.2 (16 * t) (by omega)
      rw [sample_kept, if_neg (by omega)] at this; cases this
    · have a := (sampler f _ _ _ hc).2.2 (max c (16 * t)) (le_max_left _ _)
      have b := (sampler f _ _ _ hr).2.2 (max c (16 * t)) (le_max_right _ _)
      exact (Option.some.inj (a.symm.trans b)).symm
theorem weigh_loop_spec (p : Slice B48) (h : mldsa.keccak.Xof) (M) (ht : Took h 136 24 4 M) :
    hash.weigh_loop ⟨0#usize, p.len⟩ p h ⦃ y => Took y 136 24 4 (M ++ p.val.flatMap fun q => bytes q.val) ⦄ := by
  unfold hash.weigh_loop
  refine Rust.index_loop _ (fun k y => Took y 136 24 4 (M ++ (p.val.take k).flatMap fun q => bytes q.val)) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' s hi e hI
    unfold hash.weigh_loop.body
    simp only [e, bind_tc_ok]
    have : i.val < p.val.length := by simpa using hi
    step*
    refine ⟨_, rfl, ?_⟩
    subst_vars
    rw [List.take_add_one, List.flatMap_append, ← List.append_assoc]
    simp_all
  · intro it it' s e hI
    unfold hash.weigh_loop.body
    simp only [e, bind_tc_ok]
    simpa using hI

theorem le2 (x : U16) (y : U16) (hy : y.val = x.val >>> 8) :
    [byte (UScalar.cast .U8 x), byte (UScalar.cast .U8 y)] = le 2 x.val := by
  rw [Rust.le_succ, Rust.le_succ]
  simp only [le, List.range_zero, List.map_nil, List.cons.injEq, and_true]
  constructor <;> (ext; simp [byte, hy, Nat.shiftRight_eq_div_pow])
@[step] theorem draw_spec (a b c d e) : hash.draw a b c d e
    ⦃ h => Took h 136 24 0x04 (cshakeHead [] (label "draw") ++ drawIn a b c d e) ⦄ := by
  unfold hash.draw
  step*
  subst_vars
  convert ‹Took _ _ _ _ (_ ++ _ ++ _ ++ _)› using 1
  simp only [List.append_assoc, drawIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← le2 e _ (by assumption), bytes]
theorem t_dk (a b c d e) : GivesBytes (hash.draw_key a b c d e) (H "draw" (drawIn a b c d e)) := by
  unfold GivesBytes hash.draw_key
  step*
  exact (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) rfl)
theorem t_dw (a b c d e) : GivesBytes (hash.draw_wide a b c d e) (H "draw" (drawIn a b c d e)) := by
  unfold GivesBytes hash.draw_wide
  step*
  exact (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) rfl)

theorem took_eq {x r n d M M'} (h : Took x r n d M) (e : M = M') : Took x r n d M' := e ▸ h
theorem gvH (x : mldsa.keccak.Xof) (k : Usize) {M} (s : String) (X : Bytes) (ht : Took x 136 24 4 M) (hl : label s ≠ [])
    (hM : M = cshakeHead [] (label s) ++ X) : GivesValues (hash.values x k) (H s X) k.val := by
  subst hM; have := values_spec x k ht; rwa [labelled_eq _ _ hl] at this
theorem t_pad (a b c d e n) : GivesValues (hash.pad a b c d e n) (H "pad" (addressIn a b c d e)) n.val := by
  refine ⟨?_, fun k l hs => ?_⟩ <;> unfold hash.pad hash.address <;> step*
  all_goals first | refine (gvH _ _ _ _ (by assumption) (by decide) ?_).1 | refine (gvH _ _ _ _ (by assumption) (by decide) ?_).2 _ _ hs
  all_goals
    subst_vars
    simp only [List.append_assoc, addressIn]
    refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
    simp [← Rust.u32_to_le, bytes, core.num.U32.to_le_bytes, *]
theorem t_stream (a b c d e n) : GivesValues (hash.stream a b c d e n) (H "stream" (streamIn a b c d e)) n.val := by
  refine ⟨?_, fun k l hs => ?_⟩ <;> unfold hash.stream <;> step*
  all_goals first | refine (gvH _ _ _ _ (by assumption) (by decide) ?_).1 | refine (gvH _ _ _ _ (by assumption) (by decide) ?_).2 _ _ hs
  all_goals
    subst_vars
    simp only [List.append_assoc, streamIn]
    refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
    simp [bytes]
theorem t_dv (a b c d e n) : GivesValues (hash.draw_values a b c d e n) (H "draw" (drawIn a b c d e)) n.val := by
  refine ⟨?_, fun k l hs => ?_⟩ <;> unfold hash.draw_values <;> step*
  · exact (gvH _ _ _ _ (by assumption) (by decide) rfl).1
  · exact (gvH _ _ _ _ (by assumption) (by decide) rfl).2 _ _ hs
attribute [step] weigh_loop_spec
theorem t_weigh (a b c p n) : GivesValues (hash.weigh a b c p n) (H "weigh" (weighIn a b c p)) n.val := by
  refine ⟨?_, fun k l hs => ?_⟩ <;> unfold hash.weigh <;> step*
  all_goals first | refine (gvH _ _ _ _ (by assumption) (by decide) ?_).1 | refine (gvH _ _ _ _ (by assumption) (by decide) ?_).2 _ _ hs
  all_goals
    subst_vars
    simp only [List.append_assoc, weighIn]
    refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
    simp [bytes]
theorem gvM (x : mldsa.keccak.Xof) {M} (X : Bytes) (ht : Took x 168 24 0x1F M) (hM : M = X) :
    GivesValues (varve_keys_hash.varve.hash.values x 256#usize) (shake128 X) 256 := by
  subst hM; have := values_spec' x 256#usize ht; rwa [shake128, Fips204.Keccak.sponge_eq_spongeP]
theorem t_mat (rho : Slice U8) (i j : Usize) : GivesValues (varve_keys_hash.hash.matrix_entry rho i j)
    (shake128 (bytes rho.val ++ le 1 j.val ++ le 1 i.val)) 256 := by
  refine ⟨?_, fun k l hs => ?_⟩ <;> unfold varve_keys_hash.hash.matrix_entry <;> step*
  all_goals first | refine (gvM _ _ (by assumption) ?_).1 | refine (gvM _ _ (by assumption) ?_).2 _ _ hs
  all_goals (subst_vars; simp [← cast8, bytes])

theorem t_own : ∀ a, GivesBytes (hash.own a) (H "own" (bytes a.val)) := by
  intro a
  unfold GivesBytes hash.own
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_process : ∀ a b c d, GivesBytes (hash.process a b c d) (H "process" (processIn a b c d)) := by
  intro a b c d
  unfold GivesBytes hash.process
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_key : ∀ a b c d e, GivesBytes (hash.key a b c d e) (H "key" (addressIn a b c d e)) := by
  intro a b c d e
  unfold GivesBytes hash.key hash.address
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_seed : ∀ a b c, GivesBytes (hash.seed a b c) (H "seed" (seedIn a b c)) := by
  intro a b c
  unfold GivesBytes hash.seed
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_leaf : ∀ a b c, GivesBytes (hash.leaf a b c) (H "leaf" (leafIn a b c)) := by
  intro a b c
  unfold GivesBytes hash.leaf
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_sid : ∀ a b, GivesBytes (hash.sid a b) (H "session" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes hash.sid
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_kem : ∀ a, GivesBytes (hash.kem_seed a) (H "kem" (bytes a.val)) := by
  intro a
  unfold GivesBytes hash.kem_seed
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_run : ∀ a b, GivesBytes (hash.run a b) (H "run" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes hash.run
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_part : ∀ a, GivesBytes (hash.part a) (H "part" (bytes a.val)) := by
  intro a
  unfold GivesBytes hash.part
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_post : ∀ a b c, GivesBytes (hash.post a b c) (H "post" (postIn a b c)) := by
  intro a b c
  unfold GivesBytes hash.post
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_counted : ∀ a b, GivesBytes (hash.counted a b) (H "counted" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes hash.counted
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_listed : ∀ a b, GivesBytes (hash.listed a b) (H "listed" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes hash.listed
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_caps : ∀ a, GivesBytes (hash.capsules a) (H "capsules" (bytes a.val)) := by
  intro a
  unfold GivesBytes hash.capsules
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_node : ∀ a b, GivesBytes (hash.node a b) (H "node" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes hash.node
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_root : ∀ a b, GivesBytes (hash.root a b) (H "table" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes hash.root
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_batch : ∀ a b c, GivesBytes (varve_keys_hash.hash.batch a b c) (HK "batch" (batchIn a b c)) := by
  intro a b c
  unfold GivesBytes varve_keys_hash.hash.batch
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_go : ∀ a b, GivesBytes (varve_keys_hash.hash.go a b) (HK "go" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes varve_keys_hash.hash.go
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_read : ∀ a, GivesBytes (varve_keys_hash.hash.read a) (HK "read" (bytes a.val)) := by
  intro a
  unfold GivesBytes varve_keys_hash.hash.read
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_kleaf : ∀ a b c, GivesBytes (varve_keys_hash.hash.key_leaf a b c) (HK "leaf" (viewIn a b (bytes c.val))) := by
  intro a b c
  unfold GivesBytes varve_keys_hash.hash.key_leaf varve_keys_hash.hash.at_view
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_kroot : ∀ a b c, GivesBytes (varve_keys_hash.hash.keys_root a b c) (HK "root" (bytes a.val ++ bytes b.val ++ bytes c.val)) := by
  intro a b c
  unfold GivesBytes varve_keys_hash.hash.keys_root
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_shown : ∀ a b, GivesBytes (varve_keys_hash.hash.shown a b) (HK "shown" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes varve_keys_hash.hash.shown
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_mask : ∀ a b, GivesBytes (varve_keys_hash.hash.mask a b) (HK "mask" (bytes a.val ++ bytes b.val)) := by
  intro a b
  unfold GivesBytes varve_keys_hash.hash.mask
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_reject : ∀ a b c, GivesBytes (varve_keys_hash.hash.reject a b c) (HK "reject" (viewIn a b (bytes c.val))) := by
  intro a b c
  unfold GivesBytes varve_keys_hash.hash.reject varve_keys_hash.hash.at_view
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]

theorem t_tag : ∀ a b c (l : Slice U8) d e, l.val.length < 2 ^ 61 → GivesBytes (varve_keys_hash.hash.tag a b c l d e) (HK "tag" (tagIn a b c l d e)) := by
  intro a b c l d e hl
  unfold GivesBytes varve_keys_hash.hash.tag varve_keys_hash.hash.at_view
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  try simp only [List.append_assoc, leafIn, seedIn, addressIn, postIn, processIn, drawIn, batchIn, viewIn, tagIn]
  refine congrArg₂ (· ++ ·) (congrArg _ (by decide)) ?_
  simp [← cast8, ← cast32, ← Rust.u32_to_le, ← Rust.u64_to_le, bytes, core.num.U32.to_le_bytes, core.num.U64.to_le_bytes, *]
theorem t_hash (ek) : varve_keys_hash.hash.key_hash ek ⦃ y => bytes y.val = sha3 32 (bytes ek.val) ⦄ := by
  unfold varve_keys_hash.hash.key_hash
  step*
  simp_all [sha3, Refine.Mldsa.read, Fips204.Keccak.sponge_eq_spongeP]
theorem t_src (base : varve_keys.Ext) (s : varve.source.Source) (p : U8) (i : U16) :
    @varve.source.Source.key (withBodies base).toExt s p i ⦃ y => bytes y.val.val = first 32 (drawn s p i) ⦄ := by
  unfold varve.source.Source.key
  step as ⟨a, ha⟩
  step as ⟨o, ho⟩
  have := t_dk a o s.context p i
  unfold GivesBytes at this
  show (do let a1 ← hash.draw_key a o s.context p i; _) ⦃ _ ⦄
  step with this as ⟨y, hy⟩
  step as ⟨z, hz⟩
  simp_all [drawn]
theorem t_srcw (base : varve_keys.Ext) (s : varve.source.Source) (p : U8) (i : U16) :
    @varve.source.Source.wide (withBodies base).toExt s p i ⦃ y => bytes y.val.val = first 64 (drawn s p i) ⦄ := by
  unfold varve.source.Source.wide
  step as ⟨a, ha⟩
  step as ⟨o, ho⟩
  have := t_dw a o s.context p i
  unfold GivesBytes at this
  show (do let a1 ← hash.draw_wide a o s.context p i; _) ⦃ _ ⦄
  step with this as ⟨y, hy⟩
  step as ⟨z, hz⟩
  simp_all [drawn]
theorem t_srcv (base : varve_keys.Ext) (s : varve.source.Source) (p : U8) (i : U16) (n : Usize) :
    GivesValues (do let y ← @varve.source.Source.values (withBodies base).toExt s p i n; .ok y.val) (drawn s p i) n.val := by
  have e : (do let y ← @varve.source.Source.values (withBodies base).toExt s p i n; .ok y.val) =
      hash.draw_values s.seed.val (UScalar.cast .U8 s.owner) s.context p i n := by
    unfold varve.source.Source.values
    simp [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, varve.hash.draw_values]
    exact bind_pure (m := Result) (hash.draw_values _ _ _ _ _ _)
  rw [e]; exact t_dv ..
theorem enc_inj (a b : Bytes) (x y : Bytes) (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61)
    (h : encodeString a ++ x = encodeString b ++ y) : a = b ∧ x = y := by
  have dl : ∀ n : ℕ, n < 2 ^ 64 → (if n = 0 then [0] else (Nat.digits 256 n).reverse).length < 256 := by
    intro n hn; split
    · simp
    · have := (Nat.digits_length_le_iff (b := 256) (k := 8) (by norm_num) n).2 (by omega); simp; omega
  have val : ∀ n : ℕ, Nat.ofDigits 256 (((if n = 0 then [0] else (Nat.digits 256 n).reverse).map (Fin.ofNat 256)).map Fin.val).reverse = n := by
    intro n; split
    · simp [*]
    · rw [List.map_map, List.map_congr_left (g := id), List.map_id, List.reverse_reverse, Nat.ofDigits_digits]
      intro x hx; simpa using Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) (List.mem_reverse.1 hx))
  simp only [encodeString, Fips204.Keccak.leftEncode, List.map_cons, List.cons_append, List.cons.injEq, List.append_assoc] at h
  have h1 := congrArg Fin.val h.1
  simp only [Fin.val_ofNat] at h1
  rw [Nat.mod_eq_of_lt (dl _ (by omega)), Nat.mod_eq_of_lt (dl _ (by omega))] at h1
  obtain ⟨h2, h3⟩ := List.append_inj h.2 (by simpa using h1)
  have := val (8 * a.length); rw [h2, val] at this
  exact List.append_inj h3 (by omega)

theorem arr_inj {N : Usize} {a b : Array U8 N} (h : bytes a.val = bytes b.val) : a = b :=
  Aeneas.Std.Array.ext _ _ (Rust.bytes_injective h)
theorem sl_inj {a b : Slice U8} (h : bytes a.val = bytes b.val) : a = b := Slice.ext _ _ (Rust.bytes_injective h)
theorem arr_app {N : Usize} (a b : Array U8 N) (x y : Bytes) : bytes a.val ++ x = bytes b.val ++ y ↔ a = b ∧ x = y :=
  ⟨fun h => let ⟨h1, h2⟩ := List.append_inj h (by simp); ⟨arr_inj h1, h2⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
theorem app_arr {N : Usize} (a b : Array U8 N) (x y : Bytes) : x ++ bytes a.val = y ++ bytes b.val ↔ x = y ∧ a = b :=
  ⟨fun h => let ⟨h1, h2⟩ := List.append_inj' h (by simp); ⟨h1, arr_inj h2⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
theorem le_app {n k k' : ℕ} {x y : Bytes} (hk : k < 256 ^ n) (hk' : k' < 256 ^ n) (h : le n k ++ x = le n k' ++ y) : k = k' ∧ x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  have := congrArg Rust.number h1
  rw [Rust.number_le, Rust.number_le, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
  exact ⟨this, h2⟩
theorem flat_inj : ∀ a b : List B48, (a.flatMap fun p => bytes p.val) = (b.flatMap fun p => bytes p.val) → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by have := congrArg List.length h; simp at this
  | x :: a, [], h => by have := congrArg List.length h; simp at this
  | x :: a, y :: b, h => by
    simp only [List.flatMap_cons, arr_app] at h; rw [h.1, flat_inj a b h.2]
theorem separate : Separate := by
  refine ⟨heads.1, heads.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
    simp only [drawIn, List.append_assoc, arr_app, List.cons_append, List.nil_append, List.cons.injEq, Rust.byte_injective.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := le_app (by scalar_tac) (by scalar_tac) h
    rw [arr_inj h2, UScalar.eq_of_val_eq h1]
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [processIn, List.append_assoc, arr_app, List.cons_append, List.nil_append, List.cons.injEq, Rust.byte_injective.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h; rw [arr_inj h]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [postIn, List.append_assoc, arr_app, List.cons_append, List.nil_append, List.cons.injEq, Rust.byte_injective.eq_iff] at h
    obtain ⟨rfl, rfl, h⟩ := h; rw [sl_inj h]
  · rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
    simp only [streamIn, List.append_assoc, arr_app, List.cons_append, List.nil_append, List.cons.injEq, Rust.byte_injective.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h; rw [arr_inj h]
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [weighIn, List.append_assoc, arr_app, List.cons_append, List.nil_append, List.cons.injEq, Rust.byte_injective.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h; rw [Slice.ext _ _ (flat_inj _ _ h)]
  · rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
    simp only [addressIn, List.append_assoc, arr_app] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := le_app (by scalar_tac) (by scalar_tac) h
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Rust.byte_injective.eq_iff] at h2
    obtain ⟨rfl, rfl, h2⟩ := h2
    rw [arr_inj h2, UScalar.eq_of_val_eq h1]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [seedIn, List.append_assoc, arr_app] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := le_app (by scalar_tac) (by scalar_tac) h
    rw [sl_inj h2, UScalar.eq_of_val_eq h1]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [leafIn, List.append_assoc, arr_app] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := le_app (by scalar_tac) (by scalar_tac) h
    rw [sl_inj h2, UScalar.eq_of_val_eq h1]
  · rintro ⟨a, b, c⟩ hb ⟨a', b', c'⟩ hb' h
    simp only [batchIn, List.append_assoc, arr_app] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := le_app (by simpa using hb) (by simpa using hb') h
    rw [arr_inj h2, UScalar.eq_of_val_eq h1]
  · rintro ⟨a, b, c⟩ hb ⟨a', b', c'⟩ hb' h
    simp only [viewIn, List.append_assoc, arr_app] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := le_app (by simpa using hb) (by simpa using hb') h
    rw [h2, UScalar.eq_of_val_eq h1]
  · rintro ⟨a, b, c, d, e, g⟩ ⟨hb, hd⟩ ⟨a', b', c', d', e', g'⟩ ⟨hb', hd'⟩ h
    simp only [tagIn, viewIn, List.append_assoc, arr_app] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := le_app (by simpa using hb) (by simpa using hb') h
    obtain ⟨rfl, h6⟩ := (arr_app ..).1 h2
    obtain ⟨h3, h4⟩ := enc_inj (bytes d.val) (bytes d'.val) _ _ (by simpa using hd) (by simpa using hd') h6
    obtain ⟨h5, rfl⟩ := (app_arr ..).1 h4
    rw [sl_inj h3, sl_inj h5, UScalar.eq_of_val_eq h1]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [List.append_assoc, arr_app] at h
    obtain ⟨rfl, rfl, h⟩ := h; rw [arr_inj h]
  · rintro N ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h⟩ := (arr_app ..).1 h; exact Prod.ext h1 (Rust.bytes_injective h)
  · rintro N ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h, h1⟩ := (app_arr ..).1 h; exact Prod.ext (Rust.bytes_injective h) h1
theorem claim : Claim :=
  ⟨⟨start_spec, fun N h _ _ _ _ ht => bytes_spec N h ht, fun k h _ _ _ _ ht => values_spec h k ht⟩,
   ⟨t_dk, t_dw, t_dv, t_sid, t_kem, t_own, t_process⟩,
   ⟨t_run, t_part, t_post, t_stream, t_weigh, t_counted, t_listed⟩,
   ⟨t_key, t_pad, t_seed, t_caps, t_leaf, t_node, t_root⟩,
   ⟨t_batch, t_go, t_read, t_kleaf, t_kroot, t_shown⟩,
   ⟨t_tag, t_mask, t_reject, t_hash, t_mat⟩,
   fun b s p i => ⟨t_src b s p i, t_srcw b s p i, t_srcv b s p i⟩, sampler, separate⟩
end Refine.Seed.Hash
