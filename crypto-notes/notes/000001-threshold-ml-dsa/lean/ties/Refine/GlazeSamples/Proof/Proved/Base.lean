import Refine.GlazeSamples.Statement.Proved
import Refine.GlazeSamples.Proof.Extension
import Refine.GlazeSamples.Proof.Bytes
import Refine.GlazeLasting.Proof.Setup.Transfers.Base
import Refine.GlazeJoined.Proof.Base.Hash
import Refine.GlazeProof.Proof.HashSponge
import Refine.GlazeProof.Proof.Runs
import Refine.GlazeJoined.Proof.Prove.Trials
import Refine.GlazeSamples.Proof.Params
/-! # Constants, hashes, samples and draws of the proof of a score -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Flow Runs Words64 cshake digest draws eight sq stream text Named strings)
open Glaze.Argument (sample After labelled_after after_string after_finish)
open GlazeLasting (DrawsIs Spells IsChain Draws.chain Draws.key Draws.stream)
open GlazeLasting.Setup.Turns
open MoulinUnaided.Ring (big)
open MoulinUnaided.Wire (Holding)
open moulin_mpc.ring.int192 (I192)
open Score
attribute [local irreducible] Glaze.Runs

theorem named (l : String) (h : l ∈ ["glaze-samples/split", "glaze-samples/block-draws", "glaze-samples/call-draws", "glaze-samples/trial",
    "glaze-samples/proof-string", "salt", "leaf", "first", "second", "mask", "masks", "dither"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem y_val : relation.values.at.Y.val = 400 := by simp [relation.values.at.Y]
theorem sign_val : relation.values.at.SIGN.val = 459 := by simp [relation.values.at.SIGN]
theorem top_val : relation.values.at.TOP.val = 466 := by simp [relation.values.at.TOP]
theorem rows_val : relation.values.ROWS.val = 59 := by simp [relation.values.ROWS]
theorem dim_val : relation.values.DIM.val = 257 := by simp [relation.values.DIM]
theorem masks_val : relation.MASKS.val = 20 := by simp [relation.MASKS]
theorem salt_val : relation.SALT.val = 32 := by simp [relation.SALT]
theorem short_val : relation.SHORT.val = 48 := by simp [relation.SHORT]
theorem hashed_val : params.HASHED.val = 5 := by simp [params.HASHED]
theorem slices_eq : relation.SLICES = ok 557#usize := by
  have : relation.values.at.LIMBS = 472#usize := by simp [relation.values.at.LIMBS]
  obtain ⟨r, e, h⟩ := spec_imp_exists (show relation.SLICES ⦃ r => r.val = 557 ⦄ by have big := usize_big; unfold relation.SLICES; rw [this]; step*)
  rw [e, show r = 557#usize from UScalar.eq_of_val_eq h]
theorem test_bits : ∃ t, relation.signed.TEST = ok t ∧ t.z_bits = 25#u32 := by
  unfold relation.signed.TEST
  obtain ⟨x, e, -⟩ := spec_imp_exists (show 1#i128 <<< relation.signed.EXPONENT ⦃ _ => True ⦄ by
    have : relation.signed.EXPONENT.val = 100 := by simp [relation.signed.EXPONENT]
    step*)
  exact ⟨_, by rw [e, bind_tc_ok], rfl⟩
theorem z_bytes_val : relation.Z_BYTES ⦃ r => r.val = 185 ⦄ := by
  obtain ⟨t, e, b⟩ := test_bits; have := rows_val
  unfold relation.Z_BYTES; simp only [e, b, Std.lift, bind_tc_ok]
  have : (UScalar.cast .Usize 25#u32).val = 25 := by simp
  have := usize_big
  step as ⟨a, ea⟩; step as ⟨c, ec⟩
  have : a.val = 1475 := by rw [ea, rows_val, ‹(UScalar.cast .Usize 25#u32).val = 25›]
  omega
theorem z_form_eq : relation.z_form = ok ⟨relation.values.ROWS, 25#u32, 0#u64⟩ := by
  obtain ⟨t, e, b⟩ := test_bits
  unfold relation.z_form; rw [e, bind_tc_ok, b]; rfl
theorem error_spec : params.ERROR ⦃ c => IsChain c 6 70400 ⦄ :=
  spec_mono Params.claim.1.2.2.2.2.2.2.2.2.2.1 fun _ h => ⟨h.1, h.2, by decide, by decide⟩
theorem push_spec {T} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 31) :
    moulin_core.secret.SecretVec.push z v x ⦃ r => alloc.vec.Vec.val r = v.val ++ [x] ⦄ := by
  have := usize_big
  simp only [moulin_core.secret.SecretVec.push, moulin_core.secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e
theorem append_spec {T} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length < 2 ^ 32) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  have := usize_big
  exact Rust.extend_spec' c hc v s (by omega)
theorem grow_spec {T} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length < 2 ^ 32) : moulin_core.secret.SecretVec.extend_from_slice z v s ⦃ r => alloc.vec.Vec.val r = v.val ++ s.val ⦄ := by
  simp only [moulin_core.secret.SecretVec.extend_from_slice, moulin_core.secret.SecretVec.room, bind_tc_ok]
  exact spec_bind (append_spec _ hc v s h) fun r e => (spec_ok _).2 e
theorem holding_iff {x : List U64} {v : List F} : Holding x v ↔ List.Forall₂ IsP x v := by
  rw [Holding, nats, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; rfl
theorem Holding.length {x : List U64} {v : List F} (h : Holding x v) : x.length = v.length := (holding_iff.1 h).length_eq

theorem holds_of {x : List U64} {v : List F} {n} (h : Holding x v) (l : v.length = n) : Tags.Holds IsP x n (v[·]!) :=
  ⟨(Holding.length h).trans l, fun i hi => by
    have := (holding_iff.1 h).get hi (by rw [← Holding.length h]; exact hi); dsimp only; rw [getElem!_pos v i (by rw [← Holding.length h]; exact hi)]; exact this⟩
theorem bigs_of {x : List I192} {v : List ℤ} {n} (h : Bigs x v) (l : v.length = n) : Tags.Bigs x n (v[·]!) := by
  subst h; rw [List.length_map] at l
  exact ⟨l, fun i hi => by dsimp only; rw [getElem!_pos _ i (by simpa using hi), List.getElem_map]⟩
theorem vec_clone {T} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) : (core.clone.CloneallocvecVec c).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun x _ => hc x)
  show alloc.vec.CloneVec.clone c v = _; simp [alloc.vec.CloneVec.clone, e, ← h]
theorem to_vec_spec {T} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (s : Slice T) : alloc.slice.Slice.to_vec c s ⦃ v => v.val = s.val ⦄ :=
  GlazeJoined.Prover.to_vec_any c hc s

theorem mapped {α β γ} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Runs x s fun a y => R a (g y)) : Runs x (s.map g) R := by
  cases s <;> unfold Runs at * <;> exact h
theorem after {α β γ} {x : Result α} {f : α → Result γ} {s : Option β} {Q : α → β → Prop} {R : γ → β → Prop} (h : Runs x s Q)
    (h' : ∀ a y, Q a y → f a ⦃ r => R r y ⦄) : Runs (x >>= f) s R := by simpa using Runs.map (g := id) h fun a y _ q => h' a y q
theorem at_bang {α} [Inhabited α] {N} (a : Std.Array α N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, e⟩; rw [e, getElem!_pos]
theorem set_rel {α β} {R : α → β → Prop} {x y} (h : List.Forall₂ R x y) (i : ℕ) {a b} (e : R a b) : List.Forall₂ R (x.set i a) (y.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons r t ih => cases i with
    | zero => exact .cons e t
    | succ i => exact .cons r (ih i)

theorem dv {T} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp

/-- Samples in their 59 bits. -/
def Fit (x : List ℤ) : Prop := ∀ y ∈ x, 0 ≤ y ∧ y < 2 ^ 59
theorem Fit.cast {x : List ℤ} (h : Fit x) : (x.map Int.toNat).map Nat.cast = x := by
  rw [List.map_map]; exact (List.map_congr_left fun y hy => Int.toNat_of_nonneg (h y hy).1).trans (List.map_id' x)
theorem packed_length (x : List ℤ) : (packed x).length = (59 * x.length + 7) / 8 := by simp [packed, Packed.samples]
variable [Ext] [W : Wide.Laws] [B : Packed.Laws]
theorem pack_spec (x : Slice I192) (out : alloc.vec.Vec U8) {v} (h : Bigs x.val v) (f : Fit v) (l : x.length < 2 ^ 20) (o : out.length < 2 ^ 30) :
    samples.pack modP x out ⦃ r => bytes r.val = bytes out.val ++ packed v ⦄ :=
  have := W.onP
  B.pack modP onP IsP x out _ (by rw [Packed.Hold, f.cast]; exact h) (fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; have := f a ha; show a.toNat < 2 ^ 59; omega) (by omega) (by omega)
theorem size_spec (n : Usize) (h : n.val < 2 ^ 20) : samples.bytes modP n ⦃ r => r.val = (59 * n.val + 7) / 8 ⦄ := have := W.onP; B.size modP onP IsP n (by omega)
theorem packed_spec (x : Slice I192) {v} (h : Bigs x.val v) (f : Fit v) (l : x.length < 2 ^ 20) :
    relation.packed x ⦃ r => bytes r.val.val = packed v ∧ r.val.val.length < 2 ^ 24 ⦄ := by
  unfold relation.packed
  refine spec_bind (size_spec _ (by simpa using l)) fun n _ => ?_
  simp only [zn, zm, bind_tc_ok]
  refine spec_bind (pack_spec x _ h f l (by simp)) fun r e => (spec_ok _).2 ?_
  have e' : bytes r.val = packed v := by simpa using e
  have : r.val.length = (59 * v.length + 7) / 8 := by rw [← packed_length, ← e', bytes, List.length_map]
  have : v.length = x.length := by rw [← h, List.length_map]
  exact ⟨e', by dsimp only; omega⟩

/-- The value holds these samples and rests. -/
def SentIs (s : samples.Sent) (c : List (ℤ × ℤ)) : Prop := Bigs s.samples.val (c.map (·.1)) ∧ Bigs s.rests.val (c.map (·.2))
omit W B in
theorem commit_length (V os key title k first w) : (commit V os key title k first w).length = w.length := by simp [commit]
omit W B in
theorem commit_fit (V os key title k first w) : Fit ((commit V os key title k first w).map (·.1)) ∧ ∀ y ∈ (commit V os key title k first w).map (·.2), |y| < 2 ^ 150 := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> simp only [commit, List.map_map, List.mem_map, Function.comp_def] at hy <;> obtain ⟨i, -, rfl⟩ := hy
  · exact ⟨(Packed.claim.2.2 onP (.inl rfl) ..).1, (Packed.claim.2.2 onP (.inl rfl) ..).2.1⟩
  · obtain ⟨-, -, a, b⟩ := Packed.claim.2.2 onP (.inl rfl) (Inner.value V 39 (os[·]!) (first + i)) w[i]! (Draws.chain key title k 6 70400 w.length)[i]!
    have : (2 : ℤ) ^ (onP.cut - 1) < 2 ^ 150 := by decide
    rw [abs_lt]; omega
omit W B in
theorem value_lt (V rank x p) : |Inner.value V rank x p| < 2 ^ 188 := by
  have q : (0 : ℤ) < Q2 ∧ (Q2 : ℤ) < 2 ^ 188 := by decide +kernel
  unfold Inner.value; dsimp only; rw [abs_of_nonneg (Int.emod_nonneg _ q.1.ne')]; exact (Int.emod_lt_of_pos _ q.1).trans q.2
variable [S : GlazeLasting.Streams.Wide]
omit W B in
theorem chain_spec {d key s l c} (k n : Usize) (hd : DrawsIs d key) (hs : Named s l) (hc : IsChain c 6 70400) (hn : n.val ≤ 2 ^ 20) :
    d.chain s k c n ⦃ r => Bigs r.val (Draws.chain key l k.val 6 70400 n.val) ∧ ∀ y ∈ Draws.chain key l k.val 6 70400 n.val, |y| < 2 ^ 188 ⦄ :=
  spec_mono (S.chain k n hd hs hc (by omega)) fun r ⟨a, b⟩ => ⟨a, fun y hy => by
    rw [← a] at hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (b x hx).trans_lt (by decide +kernel)⟩
omit S in
theorem commit_spec {V os key title k first w} (own noise : Slice I192) (x : Slice U64) (ho : Bigs own.val ((List.range w.length).map fun i => Inner.value V 39 (os[·]!) (first + i)))
    (hx : Holding x.val w) (hn : Bigs noise.val (Draws.chain key title k 6 70400 w.length) ∧ ∀ y ∈ Draws.chain key title k 6 70400 w.length, |y| < 2 ^ 188) :
    samples.commit modP own x noise ⦃ r => SentIs r (commit V os key title k first w) ⦄ := by
  have := W.onP
  refine spec_mono (B.commit modP onP IsP own noise x _ _ w ho hn.1 (holding_iff.1 hx) (by simp) (by simp [Draws.chain]) fun y hy => ?_) fun r e => ?_
  · rcases List.mem_append.1 hy with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact value_lt ..
    · exact hn.2 y h
  · have : (List.range w.length).map (fun i => Packed.committed onP ((List.range w.length).map fun i => Inner.value V 39 (os[·]!) (first + i))[i]! w[i]!
        (Draws.chain key title k 6 70400 w.length)[i]!) = commit V os key title k first w :=
      List.map_congr_left fun i hi => by rw [getElem!_pos _ i (by simpa using hi)]; simp
    rw [SentIs, ← this]; exact e

omit W B S
attribute [local irreducible] Glaze.digest GlazeLasting.Draws.key in
theorem draws_spec [L : GlazeLasting.Streams.Laws] {s l p P} (h : Named s l) (ctx : Std.Array U8 70#usize) (seed : Slice U8) (hs : seed.length < 2 ^ 32) (hp : PlacesIs p P) :
    relation.draws s ctx seed p.run ⦃ d => DrawsIs d (keyOf l (bytes ctx.val) (bytes seed.val) P) ⦄ := by
  unfold relation.draws
  simp only [Std.lift, bind_tc_ok, zn, zd]
  refine spec_bind (GlazeJoined.wire_digest_spec h _ (by simp; scalar_tac)) fun a e => ?_
  refine spec_mono (L.draws_new a p.run) fun d hd => ?_
  have : P.run = bytes p.run.val := by rw [hp.1]
  have q : Rust.parts (Array.make 2#usize [ctx.to_slice, seed]).to_slice.val = [bytes ctx.val, bytes seed.val] := by simp [Rust.parts, Array.make]
  rw [keyOf, this, ← q, ← e]; exact hd
theorem vectors_runs [I : Inner.Laws] {p P} (hp : PlacesIs p P) (stop : Usize) (h : stop.val ≤ 2 ^ 20) :
    Runs (p.vectors stop) (vectors P stop.val) fun v V => Inner.IsPublic v 39 [(0, stop.val)] V := by
  have := I.new ⟨p.setup, p.prover, p.run, .Block p.block⟩ p.rank 0#usize stop (by rw [hp.2]; decide) hp.2.le ⟨by simp, by simpa [Inner.places], by simp; omega⟩
  rw [hp.2] at this; rw [hp.1]; exact this
theorem own_short {own os} (h : Own own os) : Inner.Short own.val 39 1 (os[·]!) := by
  have l : own.val.length = 9984 := by rw [← h.2.1, ← h.1, List.length_map]
  refine ⟨⟨l, fun i hi => by dsimp only; rw [← h.1, getElem!_pos _ i (by simpa using hi), List.getElem_map]⟩, by decide, fun i hi => ?_⟩
  have := h.2.2 os[i]! (by rw [getElem!_pos _ i (by rw [h.2.1]; omega)]; exact List.getElem_mem _)
  dsimp only; rw [abs_le]; omega
theorem within {stop first count : ℕ} (h : first + count ≤ stop) (s : stop ≤ 2 ^ 20) (v) (hv : v ∈ List.range' first count) : Inner.Serves [(0, stop)] (v / 256) := by
  rw [List.mem_range'_1] at hv; exact ⟨_, List.mem_singleton_self _, by simp, by dsimp only; omega⟩
theorem at_spec {v V stop own os} (hv : Inner.IsPublic v 39 [(0, stop)] V) (ho : Own own os) (first count : Usize) (h : first.val + count.val ≤ stop) (s : stop ≤ 2 ^ 20) :
    relation.at_places v first count own ⦃ r => Bigs r.val ((List.range count.val).map fun i => Inner.value V 39 (os[·]!) (first.val + i)) ⦄ := by
  unfold relation.at_places
  simp only [Std.lift, bind_tc_ok]
  have pl : Inner.places (Inner.spans [⟨first, count⟩]) = List.range' first.val count.val := by simp [Inner.places, Inner.spans]
  refine spec_mono (hv.2 _ own 1 _ ⟨⟨by simp [Inner.spans], by simp [Inner.places, Inner.spans]; omega, by simp [Inner.spans]; omega⟩,
    fun x hx => within h s x (pl ▸ hx)⟩ (own_short ho)) fun r ⟨l, e⟩ => ?_
  change r.val.length = 1 * (Inner.places (Inner.spans [⟨first, count⟩])).length at l
  change ∀ i (h : i < r.val.length), big r.val[i] = Inner.table V 39 (Inner.spans [⟨first, count⟩]) _ i at e
  rw [pl, List.length_range', one_mul] at l
  refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
  have hi : i < count.val := by simpa using h2
  rw [List.getElem_map, e i (by omega), List.getElem_map, List.getElem_range, Inner.table]
  simp only [pl, List.length_range', Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, mul_zero, zero_add]
  rw [getElem!_pos _ i (by simpa using hi), List.getElem_range', one_mul]

theorem leaf_digest_spec (ctx : Std.Array U8 70#usize) (a : U64) (salt x : Slice U8) (h1 : salt.length < 2 ^ 32) (h2 : x.length < 2 ^ 32) :
    relation.leaf_digest ctx a salt x ⦃ r => GlazeLasting.Relation.Short r (leafDigest (bytes ctx.val) a.val (bytes salt.val) (bytes x.val)) ⦄ := by
  have := short_val
  unfold relation.leaf_digest
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (labelled_after _ "glaze-samples/leaf" (by decide) (by decide) (by decide)) fun x0 e0 => ?_
  refine spec_bind (after_string _ _ e0 (by simp)) fun x1 e1 => spec_bind (after_string _ _ e1 (by simp)) fun x2 e2 => ?_
  refine spec_bind (after_string _ _ e2 h1) fun x3 e3 => spec_bind (after_string _ _ e3 h2) fun x4 e4 => spec_bind (after_finish _ e4) fun s g => ?_
  step as ⟨t, back, a1, a2, a3⟩
  step as ⟨s', y, b1, b2, _⟩
  have l : t.val.length = 48 := a2.trans this
  rw [l] at b1 b2
  have d : leafDigest (bytes ctx.val) a.val (bytes salt.val) (bytes x.val) = bytes y.val := by
    rw [b2]; simp [leafDigest, stream, strings, eight, u64_to_le]
  refine ⟨?_, by simp [leafDigest, Mldsa.read]⟩
  rw [GlazeJoined.Padded, d, a3]
  simp [List.setSlice!, b1, bytes, GlazeJoined.zeros, -List.reduceReplicate]
  rw [List.take_of_length_le (by simp [b1])]; rfl
theorem opening_spec (s : Slice U8) (l : String) (hs : bytes s.val = Glaze.label l) (h0 : Glaze.label l ≠ []) (hl : s.length < 2 ^ 30) (st : relation.Statement)
    (leaf : Slice U8) (h : leaf.length < 2 ^ 32) : relation.opening s st leaf ⦃ x => After x l (strings [(input st).binding, bytes leaf.val]) ⦄ := by
  unfold relation.opening
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (labelled_after s l hs h0 hl) fun x0 e0 => spec_bind (after_string _ _ e0 (by simp)) fun x1 e1 => spec_mono (after_string _ _ e1 h) fun x e => ?_
  simpa [strings, input] using e
theorem stream_spec {x l a b} (h : After x l (strings [a, b])) (first : Slice U8) (hf : first.length < 2 ^ 32) :
    relation.matrix_stream x first ⦃ s => Gives s (stream cshake l [a, b, bytes first.val]) 0 ⦄ := by
  unfold relation.matrix_stream
  refine spec_bind (Mldsa.xof_clone_spec x) fun y e => ?_
  subst e
  refine spec_bind (after_string _ _ h hf) fun x1 e1 => spec_mono (after_finish _ e1) fun s g => ?_
  simpa [stream, strings] using g

end Refine.GlazeSamples.Prover.Own
