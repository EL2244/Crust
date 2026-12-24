import Refine.Pingo.Proof.Store.Record
import Refine.Pingo.Proof.Ramp
import Refine.Pingo.Proof.Rests
import Refine.Pingo.Proof.Steps.Roots.Open
import Refine.Pingo.Proof.Steps.Answer.Read
/-! # Hashes and short calls of key generation -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace Kg
open Refine.Mldsa (Took)

/-- x has taken M under the label l. -/
def Hx (x : mldsa.keccak.Xof) (l : String) (M : Bytes) : Prop := label l ≠ [] ∧ Took x 136 24 0x04 (Mldsa.cshakeHead [] (label l) ++ M)
theorem keys_eq : keygen.KEYS = ok 4160#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show keygen.KEYS ⦃ r => r.val = 4160 ⦄ by unfold keygen.KEYS ext.IDENTITY ext.KEM; step*)
  rw [e]; congr 1; scalar_tac
theorem head_eq : keygen.HEAD = ok 161#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show keygen.HEAD ⦃ r => r.val = 161 ⦄ by unfold keygen.HEAD; step*)
  rw [e]; congr 1; scalar_tac
theorem k_eq : params.K = ok 6#usize := by simp [params.K, params.FORMAT, glaze.params.Format.k, glaze.params.Format.set, mldsa.params.Set.params]
theorem l_eq : params.L = ok 5#usize := by simp [params.L, params.FORMAT, glaze.params.Format.l, glaze.params.Format.set, mldsa.params.Set.params]
theorem size_eq : ramp.SIZE = ok 2816#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show ramp.SIZE ⦃ r => r.val = 2816 ⦄ by unfold ramp.SIZE; simp only [k_eq, l_eq, bind_tc_ok]; step*)
  rw [e]; congr 1; scalar_tac
theorem fraction_eq : key.FRACTION = ok 3520#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show key.FRACTION ⦃ r => r.val = 3520 ⦄ by
    unfold key.FRACTION ramp.GRID; simp only [size_eq, bind_tc_ok]; step*)
  rw [e]; congr 1; scalar_tac
theorem image_eq : key.IMAGE = ok 4416#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show key.IMAGE ⦃ r => r.val = 4416 ⦄ by unfold key.IMAGE; simp only [k_eq, bind_tc_ok]; step*)
  rw [e]; congr 1; scalar_tac
theorem part_eq : keygen.PART = ok 7936#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show keygen.PART ⦃ r => r.val = 7936 ⦄ by
    unfold keygen.PART; simp only [fraction_eq, image_eq, bind_tc_ok]; step*)
  rw [e]; congr 1; scalar_tac
theorem entry_eq : keygen.ENTRY = ok 8000#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show keygen.ENTRY ⦃ r => r.val = 8000 ⦄ by unfold keygen.ENTRY; simp only [part_eq, bind_tc_ok]; step*)
  rw [e]; congr 1; scalar_tac
theorem record_eq : keygen.RECORD = ok 8224#usize := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show keygen.RECORD ⦃ r => r.val = 8224 ⦄ by
    unfold keygen.RECORD; simp only [fraction_eq, image_eq, bind_tc_ok]; step*)
  rw [e]; congr 1; scalar_tac

theorem absorb_spec {l} (x : Slice (Slice U8)) (n : ℕ) : ∀ (y) (i : Usize) (M), i.val + n = x.val.length → Hx y l M →
    keygen.absorb y x i ⦃ z => Hx z l (M ++ ((x.val.map (bytes ·.val)).drop i.val).flatten) ⦄ := by
  induction n with
  | zero =>
    intro y i ps hi h
    rw [keygen.absorb, if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp; omega)]
    simpa using h
  | succ n ih =>
    intro y i ps hi h
    have hlt : i.val < x.val.length := by omega
    rw [keygen.absorb, if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    step with Mldsa.absorb_spec y s h.2 as ⟨y1, h1⟩
    step as ⟨j, hj⟩
    refine spec_mono (ih y1 j _ (by omega) ⟨h.1, by rw [List.append_assoc] at h1; exact h1⟩) fun z hz => ?_
    rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    simpa [hs, hj] using hz
theorem hash_spec (l : String) (s : Slice U8) (hs : bytes s.val = label l) (h1 : label l ≠ []) (h2 : (label l).length < 32) (x : Slice (Slice U8)) :
    keygen.hash s x ⦃ z => Hx z l (x.val.map (bytes ·.val)).flatten ⦄ := by
  unfold keygen.hash
  have : s.val.length = (label l).length := by rw [← hs, bytes_length]
  step with Mldsa.labelled_spec s (fun e => h1 (by rw [← hs, e]; rfl)) (by omega) as ⟨y, hy⟩
  simpa using absorb_spec (l := l) x x.val.length y 0#usize [] (by simp) ⟨h1, by simpa [hs] using hy⟩
theorem Hx.flow {x l M} (h : Hx x l M) : Fips204.Keccak.spongeP 136 24 0x04 (Mldsa.cshakeHead [] (label l) ++ M) = cshake l M :=
  Mldsa.labelled_eq _ _ h.1
theorem finish_spec {x l M} (h : Hx x l M) : mldsa.keccak.Xof.finish x ⦃ s => Gives s (cshake l M) 0 ⦄ := h.flow ▸ Mldsa.finish_spec x h.2
theorem with_spec {x l M} (h : Hx x l M) (s : Slice U8) : mldsa.keccak.Xof.with x s ⦃ y => Hx y l (M ++ bytes s.val) ⦄ :=
  spec_mono (Mldsa.with_spec x s h.2) fun _ e => ⟨h.1, by rwa [List.append_assoc] at e⟩
theorem digest32_spec {x l M} (h : Hx x l M) : mldsa.keccak.Xof.digest32 x ⦃ y => bytes y.val = hashed l M 32 ⦄ :=
  spec_mono (Mldsa.digest32_spec x h.2) fun _ e => by rw [e, h.flow, hashed]
theorem digest64_spec {x l M} (h : Hx x l M) : mldsa.keccak.Xof.digest64 x ⦃ y => bytes y.val = hashed l M 64 ⦄ :=
  spec_mono (Mldsa.digest64_spec x h.2) fun _ e => by rw [e, h.flow, hashed]
theorem secret_spec {x l M} (h : Hx x l M) (N : Usize) : keygen.secret N x ⦃ y => bytes y.val.val = hashed l M N.val ⦄ := by
  unfold keygen.secret
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step with finish_spec h as ⟨s, hs⟩
  have fm : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) (Array.repeat N 0#u8) () =
      ok ((Array.repeat N 0#u8).to_slice, (Array.repeat N 0#u8).from_slice) := by
    unfold core.array.Array.index_mut
    show (do let x ← ok ((Array.repeat N 0#u8).to_slice, fun s => s); ok (x.1, fun o => (Array.repeat N 0#u8).from_slice (x.2 o))) = _
    simp
  rw [fm]
  simp only [bind_tc_ok, uncurry_apply_pair]
  step as ⟨t, y, h1, h2, _⟩
  rw [back_val _ _ (by simpa using h1), h2, hashed]; simp
theorem hashed_length (l M n) : (hashed l M n).length = n := by simp [hashed, Mldsa.read]

theorem number_spec (x : Usize) : keygen.number x ⦃ r => bytes r.val = two x.val ⦄ := Pingo.number_spec x
theorem certifies_spec (kid : Digest) (j : Usize) : keygen.certifies kid j ⦃ r => bytes r.val = bytes kid.val ++ two j.val ⦄ := by
  unfold keygen.certifies
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  step with number_spec j as ⟨a, ha⟩
  step as ⟨w, hw⟩
  rw [hw, hv, bytes_append]; simp [ha]
theorem same_spec (a b : Slice U8) (h : a.length = b.length) : keygen.same a b ⦃ r => (r = true ↔ bytes a.val = bytes b.val) ⦄ := by
  unfold keygen.same keygen.same_loop
  have : loop (fun (x : Span × U8) => keygen.same_loop.body a b x.1 x.2) (⟨0#usize, a.len⟩, 0#u8) ⦃ d => (d = 0#u8 ↔ a.val = b.val) ⦄ := by
    refine index_loop _ (fun k d => (d = 0#u8 ↔ ∀ i < k, a.val[i]? = b.val[i]?)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' d hi e q
      simp only [keygen.same_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      have hi' : i.val < a.val.length := by simpa using hi
      have hb : i.val < b.val.length := by simp at h; omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right, ← q, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hb, ← hx, ← hy, Option.some_inj]
      have u (p q : U8) : p = q ↔ p.bv = q.bv := ⟨congrArg _, fun e => by cases p; cases q; cases e; rfl⟩
      rw [u, u d, u x]
      exact BitVec.or_eq_zero_iff.trans (and_congr_right' BitVec.xor_eq_zero_iff)
    · rintro it it' d e q
      simp only [keygen.same_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, q.trans ⟨fun c => List.ext_getElem? fun i => ?_, fun c i _ => by rw [c]⟩⟩
      by_cases g : i < a.val.length
      · exact c i (by simpa using g)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp at h; omega)]
  step with this as ⟨d, hd⟩
  step as ⟨e, he⟩
  simp [ct.open, he, hd, bytes_inj]
theorem tag_spec (kid : Digest) (i : Usize) (s : Slice U8) : keygen.tag kid i s ⦃ r => bytes r.val.val = tagOf (bytes kid.val) i.val (bytes s.val) ⦄ := by
  unfold keygen.tag
  simp only [lift, bind_tc_ok]
  step with number_spec i as ⟨a, ha⟩
  refine spec_bind (hash_spec "pingo/key-store" _ (by decide +kernel) (by decide) (by decide) _) fun x hx => ?_
  refine spec_mono (secret_spec hx _) fun r hr => ?_
  simpa [tagOf, ha] using hr
theorem keyed_spec (l : String) (s : Slice U8) (hs : bytes s.val = label l) (h1 : label l ≠ []) (h2 : (label l).length < 32)
    (nm : Digest) (a b : Usize) (more ct : Slice U8) (ss : Std.Array U8 32#usize) : keygen.KeyGen.keyed s nm a b more ct ss ⦃ x =>
      Hx x l (Run.keyed (bytes nm.val) a.val b.val (bytes more.val) (bytes ct.val, bytes ss.val)) ⦄ := by
  unfold keygen.KeyGen.keyed
  simp only [lift, bind_tc_ok]
  step with number_spec a as ⟨u, hu⟩
  step with number_spec b as ⟨v, hv⟩
  refine spec_mono (hash_spec l s hs h1 h2 _) fun r hr => ?_
  simpa [Run.keyed, hu, hv] using hr
theorem draw_spec (N : Usize) (k : keygen.KeyGen) (w : U8) (x : Usize) : keygen.KeyGen.draw N k w x ⦃ r =>
    bytes r.val.val = hashed "pingo/key-draw" (bytes k.run.val.val ++ [byte w] ++ le 4 x.val) N.val ⦄ := by
  unfold keygen.KeyGen.draw
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
  refine spec_bind (hash_spec "pingo/key-draw" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  refine spec_mono (secret_spec hy _) fun r hr => ?_
  rw [hr]; congr 1
  have e : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val = le 4 x.val := by
    rw [u32_to_le, UScalar.cast_val_eq, ← Nm.le_mod 4 x.val]; rfl
  simp [e]
theorem draw_on_spec (N : Usize) (k : keygen.KeyGen) (w : U8) (x : Digest) : keygen.KeyGen.draw_on N k w x ⦃ r =>
    bytes r.val.val = hashed "pingo/key-draw" (bytes k.run.val.val ++ [byte w] ++ bytes x.val) N.val ⦄ := by
  unfold keygen.KeyGen.draw_on
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
  refine spec_bind (hash_spec "pingo/key-draw" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  refine spec_mono (secret_spec hy _) fun r hr => ?_
  rw [hr]; congr 1; simp
theorem sealing_spec (sid : Digest) (j : Usize) (sd : Slice U8) :
    keygen.sealing sid j sd ⦃ p => Gives p (cshake "pingo/key-commit" (bytes sid.val ++ two j.val ++ bytes sd.val)) 0 ⦄ := by
  unfold keygen.sealing
  simp only [lift, bind_tc_ok]
  step with number_spec j as ⟨a, ha⟩
  refine spec_bind (hash_spec "pingo/key-commit" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  simpa [ha] using finish_spec hy
theorem cover_spec (p f i) (hp : Gives p f i) (x : Slice U8) :
    keygen.cover p x ⦃ _ y => bytes y.val = xor (bytes x.val) (read f i x.val.length) ⦄ := by
  unfold keygen.cover keygen.cover_loop
  refine index_loop _ (fun n (z : mldsa.keccak.Stream × Slice U8) => Gives z.1 f (i + n) ∧ z.2.val.length = x.val.length ∧
    ∀ b < x.val.length, byte z.2.val[b]! = if b < n then byte x.val[b]! ^^^ f (i + b) else byte x.val[b]!) _ _ _ _ (by simp) ⟨hp, rfl, by simp⟩ ?_ ?_
  · rintro b it it' ⟨q, y⟩ hb e ⟨q1, q2, q3⟩
    have hb : b.val < x.val.length := by simpa using hb
    simp only [keygen.cover_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with Mldsa.byte_spec q q1 as ⟨c, q', ec, g⟩
    step with Sto.sget y b (by rw [q2]; exact hb) as ⟨u, eu⟩
    step as ⟨w, ew⟩
    refine ⟨_, rfl, g, by simpa [ew] using q2, fun d hd => ?_⟩
    have := q3 d hd
    rw [ew, Slice.set_val_eq, Sto.bang_set _ _ _ _ (by rw [q2]; exact hb)]
    split
    · rename_i h
      subst h
      rw [if_neg (lt_irrefl _)] at this
      rw [if_pos (Nat.lt_succ_self _), ← this, ← eu, ← ec]
      apply Fin.ext
      rw [Fin.xor_val_of_two_pow (w := 8)]; simp [byte]
    · rw [this]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨q, y⟩ e ⟨-, q2, q3⟩
    simp only [keygen.cover_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [Pingo.xor, Mldsa.read, q2]) fun d d1 _ => ?_⟩
    have hd : d < x.val.length := by simpa [q2] using d1
    have := q3 d hd
    rw [if_pos (by simpa using hd), getElem!_pos _ d (by rw [q2]; exact hd), getElem!_pos _ d hd] at this
    simpa [Pingo.xor, Mldsa.read, bytes] using this
theorem others_spec (k : keygen.KeyGen) : keygen.KeyGen.others k ⦃ v => nats v.val = (range k.s.row.n.val).filter (· ≠ k.i.val) ⦄ := by
  unfold keygen.KeyGen.others keygen.KeyGen.others_loop
  refine index_loop _ (fun n (v : alloc.vec.Vec Usize) => nats v.val = (range n).filter (· ≠ k.i.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' v hi e q
    simp only [keygen.KeyGen.others_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have l : v.val.length ≤ i.val := by
      have := congrArg List.length q; simp only [nats, List.length_map] at this
      rw [this]; exact (List.length_filter_le ..).trans (by simp)
    split
    · rename_i c
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      have : i.val ≠ k.i.val := by simpa [UScalar.eq_equiv] using c
      rw [List.range_succ, List.filter_append, ← q]; simp [hw, nats, this]
    · rename_i c
      have : i.val = k.i.val := by simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, ← q]; simp [this]
  · rintro it it' v e q
    simpa only [keygen.KeyGen.others_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left'] using q

end Kg

end Refine.Pingo
