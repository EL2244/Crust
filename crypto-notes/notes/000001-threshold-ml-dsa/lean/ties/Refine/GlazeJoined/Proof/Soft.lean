import Refine.GlazeJoined.Proof.Defs
/-! # The reader that goes on after a bad read -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (bits element octet reads_bind reads_map)
open glaze_proof (pack.Reader)

theorem softs_zero {α : Type} (p : Soft α) (s) : softs 0 p s = ([], s) := rfl
theorem softs_succ {α : Type} (n : ℕ) (p : Soft α) (s) :
    softs (n + 1) p s = ((softs n p s).1 ++ [(p (softs n p s).2).1], (p (softs n p s).2).2) := by
  rw [softs, List.replicate_succ', List.mapM_append]; rfl
theorem softs_length {α : Type} (n : ℕ) (p : Soft α) (s) : (softs n p s).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [softs_succ]; simp [ih]
theorem softs_all {α : Type} {Q : α → Prop} (n : ℕ) (p : Soft α) (h : ∀ s, Q (p s).1) (s) : ∀ x ∈ (softs n p s).1, Q x := by
  induction n with
  | zero => nofun
  | succ n ih =>
    rw [softs_succ]; intro x m
    rcases List.mem_append.1 m with m | m
    · exact ih x m
    · rw [List.mem_singleton.1 m]; exact h _
/-- A loop that reads n values, each by the reader p. -/
theorem soft_loop {α σ : Type} {B : Bytes} (body : Span × pack.Reader × σ → Result (ControlFlow (Span × pack.Reader × σ) (Slice U8 × Usize × Bool × σ)))
    (p : Soft α) (R : σ → List α → Prop) (n : Usize) (r : pack.Reader) (v : σ) (s : Option ℕ) (h : At B r s) (h0 : R v [])
    (hs : ∀ (k : Usize) it it' r v s xs, k.val < n.val → nextOf it = ok (some k, it') → At B r s → xs.length = k.val → R v xs →
      body (it, r, v) ⦃ x => ∃ r' v', x = .cont (it', r', v') ∧ At B r' (p s).2 ∧ R v' (xs ++ [(p s).1]) ⦄)
    (hd : ∀ it it' r v, nextOf it = ok (none, it') → body (it, r, v) = ok (.done (r.b, r.at, r.ok, v))) :
    loop body (⟨0#usize, n⟩, r, v) ⦃ y => R y.2.2.2 (softs n.val p s).1 ∧ At B ⟨y.1, y.2.1, y.2.2.1⟩ (softs n.val p s).2 ⦄ := by
  refine index_loop body (fun k x => R x.2 (softs k p s).1 ∧ At B x.1 (softs k p s).2) _ _ _ _ (by simp) ⟨h0, h⟩ ?_ ?_
  · rintro k it it' ⟨r, v⟩ hk e ⟨g1, g2⟩
    refine spec_mono (hs k it it' r v _ _ hk e g2 (softs_length ..) g1) ?_
    rintro _ ⟨r', v', rfl, a, b⟩
    exact ⟨(r', v'), rfl, by rw [softs_succ]; exact ⟨b, a⟩⟩
  · rintro it it' ⟨r, v⟩ e g
    rw [hd it it' r v e]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

variable (w64 : Words64) {B : Bytes} (hB : B.length < 2 ^ 32) {s : Option ℕ} (r : glaze_proof.pack.Reader) (h : At B r s)
include w64 hB h
theorem soft_bits (n : U32) (hn : n.val ≤ 64) : r.bits n ⦃ x r' => x.val = (readN B n.val s).1 ∧ x.val < 2 ^ n.val ∧ At B r' (readN B n.val s).2 ⦄ := by
  have g := Glaze.Argument.bits_spec w64 hB r h n hn
  cases t : s.bind (bits B n.val) with
  | some q =>
    refine spec_mono g ?_
    rintro ⟨x, r'⟩ ⟨g1, g2⟩
    simp only [readN, soft, t] at g1 g2 ⊢
    refine ⟨g2 q rfl, ?_, g1⟩
    obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 t
    rw [g2 q rfl]; unfold bits at e
    split at e <;> cases e
    exact Nat.mod_lt _ (by positivity)
  | none =>
    obtain ⟨⟨x, r'⟩, e, g1, -⟩ := spec_imp_exists g
    have z : x = 0#u64 := by
      have big : 2 ^ 40 ≤ Usize.max := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from w64]
      have l : r.b.val.length = B.length := by rw [← h.1, bytes_length]
      have k : r.bits n ⦃ x _ => x = 0#u64 ⦄ := by
        unfold pack.Reader.bits
        step as ⟨n1, h1⟩
        have v1 : n1.val = n.val := by rw [h1]; simp
        cases s with
        | none => rw [if_neg (by simp [show r.ok = false from h.2])]; simp
        | some a =>
          obtain ⟨k, rfl, le⟩ := h.2
          rw [if_pos k]
          step as ⟨i, hi⟩
          step as ⟨i2, h2⟩
          have h2 : i2.val = 8 * B.length := by rw [h2, ← l]; simp
          have c : ¬ r.at.val + n.val ≤ 8 * B.length := fun c => by simp [bits, c] at t
          rw [if_pos (by scalar_tac)]; simp
      rw [e] at k; simpa using k
    rw [e]
    simp only [readN, soft, t] at g1 ⊢
    exact (spec_ok _).2 ⟨by rw [z]; rfl, by rw [z]; exact Nat.pos_of_ne_zero (by positivity), g1⟩
theorem soft_fp : r.fp ⦃ x r' => Canon x ∧ fp x = (soft (element B) 0 s).1 ∧ At B r' (soft (element B) 0 s).2 ⦄ := by
  unfold pack.Reader.fp
  have k : glaze_proof.field.BITS.val = 44 := by simp [glaze_proof.field.BITS]
  step with soft_bits w64 hB r h glaze_proof.field.BITS (by omega) as ⟨v, r1, g1, g0, g2⟩
  rw [k] at g1 g2
  have e : s.bind (element B) = (s.bind (bits B 44)).bind fun q => if q.1 < Moulin.P then some ((q.1 : F), q.2) else none := by
    cases s with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, element, reads_bind]
      congr 1; funext q; split <;> rfl
  step as ⟨o, o1, o2⟩
  simp only [soft, readN, e] at g1 g2 ⊢
  cases o with
  | none =>
    have : ¬ v.val < Moulin.P := by simpa using o1
    refine (spec_ok _).2 ?_
    cases t : s.bind (bits B 44) with
    | none => exact ⟨Glaze.zero_canon, Glaze.zero_fp, g2.1, rfl⟩
    | some q =>
      rw [t] at g1 g2
      rw [Option.bind_some, if_neg (g1 ▸ this)]
      exact ⟨Glaze.zero_canon, Glaze.zero_fp, g2.1, rfl⟩
  | some x =>
    have : v.val < Moulin.P := by simpa using o1
    refine (spec_ok _).2 ?_
    cases t : s.bind (bits B 44) with
    | none => rw [t] at g1 g2; exact ⟨(o2 x rfl).1, by rw [(o2 x rfl).2, g1]; rfl, g2⟩
    | some q =>
      rw [t] at g1 g2
      rw [Option.bind_some, if_pos (g1 ▸ this)]
      exact ⟨(o2 x rfl).1, by rw [(o2 x rfl).2, g1], g2⟩
theorem soft_octet : r.bits 8#u32 ⦃ x r' => byte (UScalar.cast .U8 x) = (soft (octet B) 0 s).1 ∧ At B r' (soft (octet B) 0 s).2 ⦄ := by
  refine spec_mono (soft_bits w64 hB r h 8#u32 (by simp)) ?_
  rintro ⟨x, r'⟩ ⟨g1, -, g2⟩
  have e : s.bind (octet B) = (s.bind (bits B 8)).map fun q => (Fin.ofNat 256 q.1, q.2) := by
    cases s with
    | none => rfl
    | some a => exact reads_map ..
  change x.val = (readN B 8 s).1 at g1
  change At B r' (readN B 8 s).2 at g2
  simp only [soft, readN, e] at g1 g2 ⊢
  cases t : s.bind (bits B 8) <;> rw [t] at g1 g2 <;>
    exact ⟨Fin.ext (by rw [byte_val, UScalar.cast_val_eq, g1]; rfl), g2⟩
theorem soft_fps (n : Usize) : r.fps n ⦃ x r' => Holds x.val (readF B n.val s).1 ∧ x.length = n.val ∧ At B r' (readF B n.val s).2 ⦄ := by
  unfold pack.Reader.fps pack.Reader.fps_loop
  have w : System.Platform.numBits = 64 := w64
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := soft_loop (fun x => pack.Reader.fps_loop.body x.1 x.2.1 x.2.2) (soft (element B) 0)
    (fun x v => Holds x.val v) n r (alloc.vec.Vec.with_capacity Fp i1) s h Holds.nil ?_ ?_
  · step with key as ⟨a, b, c, d, g1, g2⟩
    exact ⟨g1, g1.length.trans (softs_length ..), g2⟩
  · intro k it it' r v s xs hk e h hl hv
    simp only [pack.Reader.fps_loop.body, e, bind_tc_ok]
    have : v.val.length < Usize.max := by have := hv.length; scalar_tac
    step with soft_fp w64 hB r h as ⟨x, r1, g1, g2, g3⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, g3, h1 ▸ hv.push g1 g2⟩
  · intro it it' r v e
    simp only [pack.Reader.fps_loop.body, e, bind_tc_ok]; rfl
theorem soft_rows (m n : Usize) : r.rows m n ⦃ x r' => Rows x.val (softs m.val (readF B n.val) s).1 ∧
    Glaze.Argument.Sized (softs m.val (readF B n.val) s).1 m.val n.val ∧ At B r' (softs m.val (readF B n.val) s).2 ⦄ := by
  unfold pack.Reader.rows pack.Reader.rows_loop
  have w : System.Platform.numBits = 64 := w64
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := soft_loop (fun x => pack.Reader.rows_loop.body n x.1 x.2.1 x.2.2) (readF B n.val)
    (fun x v => Rows x.val v) m r (alloc.vec.Vec.with_capacity Fps i1) s h .nil ?_ ?_
  · step with key as ⟨a, b, c, d, g1, g2⟩
    exact ⟨g1, ⟨softs_length .., softs_all (Q := fun x : List _ => x.length = n.val) _ _ (fun _ => softs_length ..) _⟩, g2⟩
  · intro k it it' r v s xs hk e h hl hv
    simp only [pack.Reader.rows_loop.body, e, bind_tc_ok]
    have : v.val.length < Usize.max := by have := hv.length_eq; scalar_tac
    step with soft_fps w64 hB r h n as ⟨x, r1, g1, g0, g3⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, g3, h1 ▸ hv.push g1⟩
  · intro it it' r v e
    simp only [pack.Reader.rows_loop.body, e, bind_tc_ok]; rfl
theorem soft_bytes (n : Usize) : r.bytes n ⦃ x r' => text x = (readB B n.val s).1 ∧ x.length = n.val ∧ At B r' (readB B n.val s).2 ⦄ := by
  unfold pack.Reader.bytes pack.Reader.bytes_loop
  have w : System.Platform.numBits = 64 := w64
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := soft_loop (fun x => pack.Reader.bytes_loop.body x.1 x.2.1 x.2.2) (soft (octet B) 0)
    (fun x v => bytes x.val = v) n r (alloc.vec.Vec.with_capacity U8 i1) s h rfl ?_ ?_
  · step with key as ⟨a, b, c, d, g1, g2⟩
    exact ⟨g1, (bytes_length _).symm.trans (g1 ▸ softs_length ..), g2⟩
  · intro k it it' r v s xs hk e h hl hv
    simp only [pack.Reader.bytes_loop.body, e, bind_tc_ok]
    have : v.val.length < Usize.max := by have : v.val.length = k.val := (by rw [← hl, ← hv, bytes_length]); scalar_tac
    step with soft_octet w64 hB r h as ⟨x, r1, g1, g2⟩
    step as ⟨y, hy⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, g2, by rw [h1, bytes_append, hv, hy, ← g1]; rfl⟩
  · intro it it' r v e
    simp only [pack.Reader.bytes_loop.body, e, bind_tc_ok]; rfl
theorem soft_digest (n : Usize) (hn : n.val ≤ 64) : r.digest n ⦃ x r' => Padded x (readB B n.val s).1 ∧ (readB B n.val s).1.length = n.val ∧
    At B r' (readB B n.val s).2 ⦄ := by
  unfold pack.Reader.digest pack.Reader.digest_loop
  have key := soft_loop (fun x => pack.Reader.digest_loop.body x.1 x.2.1 x.2.2) (soft (octet B) 0)
    Padded n r (Array.repeat 64#usize 0#u8) s h (Glaze.Argument.zeros_drop 64#usize 0) ?_ ?_
  · step with key as ⟨a, b, c, d, g1, g2⟩
    exact ⟨g1, softs_length .., g2⟩
  · intro k it it' r v s xs hk e h hl hv
    simp only [pack.Reader.digest_loop.body, e, bind_tc_ok]
    step with soft_octet w64 hB r h as ⟨x, r1, g1, g2⟩
    step as ⟨y, hy⟩
    step as ⟨v1, h1⟩
    refine ⟨r1, v1, rfl, g2, ?_⟩
    rw [Padded, h1, Array.set_val_eq, bytes, List.map_set, ← bytes, hv, hy, g1, ← hl, List.set_append_right _ _ le_rfl, Nat.sub_self,
      List.length_append, List.length_singleton, show 64 - xs.length = 64 - (xs.length + 1) + 1 by omega, List.append_assoc]
    rfl
  · intro it it' r v e
    simp only [pack.Reader.digest_loop.body, e, bind_tc_ok]; rfl
theorem soft_digests (m n : Usize) (hn : n.val ≤ 64) : r.digests m n ⦃ x r' => List.Forall₂ Padded x.val (softs m.val (readB B n.val) s).1 ∧
    x.length = m.val ∧ (∀ y ∈ (softs m.val (readB B n.val) s).1, y.length = n.val) ∧ At B r' (softs m.val (readB B n.val) s).2 ⦄ := by
  unfold pack.Reader.digests pack.Reader.digests_loop
  have w : System.Platform.numBits = 64 := w64
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := soft_loop (fun x => pack.Reader.digests_loop.body n x.1 x.2.1 x.2.2) (readB B n.val)
    (fun x v => List.Forall₂ Padded x.val v) m r (alloc.vec.Vec.with_capacity Digest i1) s h .nil ?_ ?_
  · step with key as ⟨a, b, c, d, g1, g2⟩
    exact ⟨g1, g1.length_eq.trans (softs_length ..), softs_all (Q := fun x : List _ => x.length = n.val) _ _ (fun _ => softs_length ..) _, g2⟩
  · intro k it it' r v s xs hk e h hl hv
    simp only [pack.Reader.digests_loop.body, e, bind_tc_ok]
    have : v.val.length < Usize.max := by have := hv.length_eq; scalar_tac
    step with soft_digest w64 hB r h n hn as ⟨x, r1, g1, g0, g3⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, g3, h1 ▸ List.rel_append hv (.cons g1 .nil)⟩
  · intro it it' r v e
    simp only [pack.Reader.digests_loop.body, e, bind_tc_ok]; rfl
theorem soft_end : r.end ⦃ b _ => b = true ↔ Ended B s ⦄ := Glaze.Argument.end_spec' w64 hB r h

end Refine.GlazeJoined
