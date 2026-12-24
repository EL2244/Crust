import Refine.Chain.Proof.Bytes
import Consensus.Main
/-! # What a vote key signs -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

theorem be_length (k n : ℕ) : (be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem prefix_bytes : Rust.bytes vote.PREFIX.val = ascii "simplex-lists" := by
  unfold vote.PREFIX
  rfl

theorem prefix_length : vote.PREFIX.val.length = 13 := by
  rw [← Rust.bytes_length, prefix_bytes]; rfl

@[step] theorem vote_start_spec (kind : Std.U8) (number : Std.U64) :
    vote.start kind number ⦃ y => Rust.bytes y.val = Rust.byte kind :: be 8 number.val ⦄ := by
  unfold vote.start
  step*
  rw [y_post, out_post]; simp

theorem bytes_length_eq {l : List Std.U8} {b : Common.Bytes} (h : Rust.bytes l = b) : l.length = b.length := by
  rw [← h, Rust.bytes_length]

@[step] theorem on_proposal_spec (kind : Std.U8) (p : vote.Proposal) (h : p.payload.val.length + 25 ≤ Usize.max) :
    vote.on_proposal kind p ⦃ y => Rust.bytes y.val =
      Rust.byte kind :: be 8 p.epoch.val ++ be 8 p.view.val ++ be 8 p.parent.val ++ Rust.bytes p.payload.val ⦄ := by
  unfold vote.on_proposal
  step as ⟨out, h1⟩
  have l1 := bytes_length_eq h1
  simp only [List.length_cons, be_length] at l1
  step as ⟨out1, h2⟩
  have l2 := bytes_length_eq h2
  simp only [List.length_append, be_length, l1, Rust.bytes_length] at l2
  step as ⟨out2, h3⟩
  have l3 := bytes_length_eq h3
  simp only [List.length_append, be_length, Rust.bytes_length] at l3
  apply spec_mono (Rust.extend_spec out2 _ (by simp; omega))
  intro r hr
  rw [hr, Rust.bytes_append, h3, h2, h1]
  simp

theorem kind_bytes : Rust.byte vote.NOTARIZE = 0 ∧ Rust.byte vote.NULLIFY = 1 ∧ Rust.byte vote.FINALIZE = 2 ∧
    Rust.byte vote.ATTEST = 3 ∧ Rust.byte vote.ITEM = 4 ∧ Rust.byte vote.POST = 5 ∧ Rust.byte vote.CHANGE = 6 ∧
    Rust.byte vote.READY = 7 := by
  unfold vote.NOTARIZE vote.NULLIFY vote.FINALIZE vote.ATTEST vote.ITEM vote.POST vote.CHANGE vote.READY
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[step] theorem body_spec (s : vote.Subject)
    (h : payloadLength s + 25 ≤ Usize.max) :
    vote.body s ⦃ y => Rust.bytes y.val = (toSubject s).body ⦄ := by
  unfold vote.body
  cases s with
  | Notarize p =>
    simp only [payloadLength] at h
    apply spec_mono (on_proposal_spec _ p h)
    intro y hy
    rw [hy, kind_bytes.1]
    rfl
  | Nullify e v =>
    step as ⟨out, h1⟩
    have l1 := bytes_length_eq h1
    simp only [List.length_cons, be_length] at l1
    apply spec_mono (put_u64_spec out v (by have := Rust.usize_big; omega))
    intro y hy
    rw [hy, h1, kind_bytes.2.1]
    rfl
  | Finalize p =>
    simp only [payloadLength] at h
    apply spec_mono (on_proposal_spec _ p h)
    intro y hy
    rw [hy, kind_bytes.2.2.1]
    rfl

@[step] theorem attestation_spec (h : Std.U64) (d : Slice Std.U8) (hd : d.val.length + 9 ≤ Usize.max) :
    vote.attestation h d ⦃ y => Rust.bytes y.val = (Subject.attest (num h) (Rust.bytes d.val)).body ⦄ := by
  unfold vote.attestation
  step as ⟨out, h1⟩
  have l1 := bytes_length_eq h1
  simp only [List.length_cons, be_length] at l1
  apply spec_mono (Rust.extend_spec out d (by omega))
  intro y hy
  rw [hy, Rust.bytes_append, h1, kind_bytes.2.2.2.1]
  rfl

@[step] theorem item_spec (h : Std.U64) (d : Slice Std.U8) (hd : d.val.length + 9 ≤ Usize.max) :
    vote.item h d ⦃ y => Rust.bytes y.val = 4 :: be 8 h.val ++ Rust.bytes d.val ⦄ := by
  unfold vote.item
  step as ⟨out, h1⟩
  have l1 := bytes_length_eq h1
  simp only [List.length_cons, be_length] at l1
  apply spec_mono (Rust.extend_spec out d (by omega))
  intro y hy
  rw [hy, Rust.bytes_append, h1, kind_bytes.2.2.2.2.1]

@[step] theorem post_spec (k : Slice Std.U8) (hk : k.val.length + 1 ≤ Usize.max) :
    vote.post k ⦃ y => Rust.bytes y.val = 5 :: Rust.bytes k.val ⦄ := by
  unfold vote.post
  step as ⟨out, h1⟩
  apply spec_mono (Rust.extend_spec out k (by simp [h1]; omega))
  intro y hy
  rw [hy, Rust.bytes_append, h1]
  simp [kind_bytes.2.2.2.2.2.1]

@[step] theorem change_spec (c : Array Std.U8 48#usize) : vote.change c ⦃ y => Rust.bytes y.val = 6 :: (dig c).1 ⦄ := by
  unfold vote.change
  step as ⟨out, h1⟩
  step as ⟨s, hs⟩
  apply spec_mono (Rust.extend_spec out s (by simp [h1, hs]; have := Rust.usize_big; omega))
  intro y hy
  rw [hy, Rust.bytes_append, h1, hs, Rust.to_slice_val]
  simp [kind_bytes.2.2.2.2.2.2.1, dig]

@[step] theorem ready_spec (c : Array Std.U8 48#usize) : vote.ready c ⦃ y => Rust.bytes y.val = 7 :: (dig c).1 ⦄ := by
  unfold vote.ready
  step as ⟨out, h1⟩
  step as ⟨s, hs⟩
  apply spec_mono (Rust.extend_spec out s (by simp [h1, hs]; have := Rust.usize_big; omega))
  intro y hy
  rw [hy, Rust.bytes_append, h1, hs, Rust.to_slice_val]
  simp [kind_bytes.2.2.2.2.2.2.2, dig]

theorem be_four (n : ℕ) : be 4 n =
    [Fin.ofNat 256 (n / 2 ^ 24), Fin.ofNat 256 (n / 2 ^ 16), Fin.ofNat 256 (n / 256), Fin.ofNat 256 n] := by
  simp [be, Nat.div_div_eq_div_mul]

theorem message_spec' (d : Array Std.U8 48#usize) (index : Std.Usize) (body : Slice Std.U8)
    (h : body.val.length + 65 ≤ Usize.max) :
    vote.message d index body ⦃ y => Rust.bytes y.val = ascii "simplex-lists" ++ (dig d).1 ++ be 4 index.val ++ Rust.bytes body.val ⦄ := by
  unfold vote.message
  step*
  all_goals try (simp_all [prefix_length]; omega)
  rw [y_post, out5_post, out4_post, out3_post, out2_post, out1_post, out_post, s_post]
  have hnew : (alloc.vec.Vec.new Std.U8).val = [] := by simp
  simp only [hnew, Rust.bytes_append, Rust.to_slice_val, prefix_bytes, dig, List.append_assoc, List.nil_append,
    Rust.bytes_cons, List.cons_append, be_four]
  have hi : i.val = index.val % 2 ^ 32 := by rw [i_post, UScalar.cast_val_eq]; rfl
  congr 2
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fin.ext; simp [Rust.byte, i2_post, UScalar.cast_val_eq, i1_post, Nat.shiftRight_eq_div_pow, hi]; omega
  · apply Fin.ext; simp [Rust.byte, i4_post, UScalar.cast_val_eq, i3_post, Nat.shiftRight_eq_div_pow, hi]; omega
  · apply Fin.ext; simp [Rust.byte, i6_post, UScalar.cast_val_eq, i5_post, Nat.shiftRight_eq_div_pow, hi]; omega
  · apply Fin.ext; simp [Rust.byte, i7_post, UScalar.cast_val_eq, hi]

@[step] theorem message_spec (d : Array Std.U8 48#usize) (i : Std.Usize) (body : Slice Std.U8)
    (h : body.val.length + 65 ≤ Usize.max) :
    vote.message d i body ⦃ y => Rust.bytes y.val = ascii "simplex-lists" ++ (dig d).1 ++ be 4 i.val ++ Rust.bytes body.val ⦄ :=
  message_spec' d i body h

theorem message_model_spec (S : Suite) (d : Array Std.U8 48#usize) (i : Std.Usize) (body : Slice Std.U8) (T : Term)
    (s : Subject) (hd : dig d = T.domain S) (hs : Rust.bytes body.val = s.body) (h : body.val.length + 65 ≤ Usize.max) :
    vote.message d i body ⦃ y => 0 :: 0 :: Rust.bytes y.val = message S T i.val s ⦄ := by
  apply spec_mono (message_spec d i body h)
  intro y hy
  rw [hy, hd, hs]
  rfl

theorem kinds_not_votes (d : _root_.Consensus.Digest) (i : ℕ) (k : Fin 256) (rest : Common.Bytes) (h3 : 3 < k) :
    ¬ _root_.Consensus.VoteShaped (0 :: 0 :: (ascii "simplex-lists" ++ d.1 ++ be 4 i ++ k :: rest)) := by
  rintro ⟨_, k', hk, hle⟩
  have hp : (ascii "simplex-lists").length = 13 := rfl
  have hd : d.1.length = 48 := d.2
  have hb : (be 4 i).length = 4 := _root_.Consensus.length_be 4 i
  have e : (0 :: 0 :: (ascii "simplex-lists" ++ d.1 ++ be 4 i ++ k :: rest) : Common.Bytes)[67]? = some k := by
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hp, hd, hb]
  rw [e] at hk
  cases hk
  exact absurd h3 (by simp only [Fin.lt_def, not_lt]; omega)

theorem messages (S : Suite) : Messages S := ⟨message_model_spec S, kinds_not_votes⟩

theorem votes : Votes :=
  ⟨body_spec, attestation_spec, item_spec, post_spec, change_spec, ready_spec, message_spec,
    by unfold vote.VOUCH; rfl, by unfold vote.ENDORSE; rfl, by unfold vote.ENROL; rfl⟩

end Refine.Chain
