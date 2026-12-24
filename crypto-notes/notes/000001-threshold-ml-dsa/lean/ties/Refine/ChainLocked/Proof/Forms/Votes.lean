import Refine.ChainLocked.Proof.Base
import Refine.RangeKeys.Proof.Reads
import Refine.Freshet.Proof.Table.Terms
import Refine.Freshet.Proof.Parts
import Refine.Chain.Proof.List
/-! # Last zeros, votes and certificates as bytes -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.RangeKeys (Wide sto sfrom srange sidx vext dext vpush bytes_get)
open Refine.RangeKeys.Spec (cut zeros)

theorem lastZeros_le (x : Bytes) : lastZeros x ≤ x.length := by
  simpa [lastZeros] using (List.takeWhile_prefix (l := x.reverse) fun b => decide (b = 0)).length_le
/-- The last c bytes are zero exactly if c is at most the count of last zeros. -/
theorem le_lastZeros (x : Bytes) (c : ℕ) (h : c ≤ x.length) : c ≤ lastZeros x ↔ ∀ b ∈ x.drop (x.length - c), b = 0 := by
  have : ∀ (l : Bytes) (c : ℕ), c ≤ l.length → (c ≤ (l.takeWhile fun b => decide (b = 0)).length ↔ ∀ b ∈ l.take c, b = 0) := by
    intro l
    induction l with
    | nil => intro c hc; simp at hc; simp [hc]
    | cons a l ih =>
      rintro (_ | c) hc
      · simp
      · by_cases e : a = 0
        · simpa [e] using ih c (by simpa using hc)
        · simp [e]
  rw [lastZeros, this _ c (by simpa using h), List.take_reverse]
  simp
theorem lastZeros_step (x : Bytes) (c : ℕ) (h : c < x.length) (hc : c ≤ lastZeros x) :
    c + 1 ≤ lastZeros x ↔ x[x.length - 1 - c]! = 0 := by
  rw [le_lastZeros x _ h, List.drop_eq_getElem_cons (by omega), show x.length - (c + 1) + 1 = x.length - c by omega,
    List.forall_mem_cons, getElem!_pos x _ (by omega)]
  have := (le_lastZeros x c h.le).1 hc
  simp only [show x.length - 1 - c = x.length - (c + 1) by omega]
  exact ⟨fun y => y.1, fun y => ⟨y, this⟩⟩
/-- The string is its trimmed form, then its last zeros. -/
theorem take_zeros (x : Bytes) (c : ℕ) (h : c ≤ lastZeros x) : x.take (x.length - c) ++ zeros c = x := by
  have hc := h.trans (lastZeros_le x)
  have : x.drop (x.length - c) = zeros c := List.eq_replicate_iff.2 ⟨by simp; omega, (le_lastZeros x c hc).1 h⟩
  rw [← this, List.take_append_drop]

@[step] theorem zeros_spec (x : Slice U8) (most : Usize) :
    forms.zeros x most ⦃ r => r.val = min most.val (lastZeros (bytesOf x)) ⦄ := by
  unfold forms.zeros forms.zeros_loop
  have hl := lastZeros_le (bytesOf x)
  rw [bytes_length] at hl
  refine loop.spec_decr_nat (fun c : Usize => most.val - c.val)
    (fun c => c.val ≤ most.val ∧ c.val ≤ lastZeros (bytesOf x)) _ _ _ ?_ (by simp)
  rintro c ⟨h1, h2⟩
  unfold forms.zeros_loop.body
  dsimp only
  split
  · split
    · have hc : c.val < x.val.length := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with sidx x b (by scalar_tac) as ⟨y, hy⟩
      have e := lastZeros_step (bytesOf x) c.val (by simpa using hc) h2
      rw [bytes_length, bytes_get, show x.val.length - 1 - c.val = b.val by scalar_tac, ← hy] at e
      split
      · step as ⟨d, hd⟩
        have : c.val + 1 ≤ lastZeros (bytesOf x) := e.2 (by rw [‹y = 0#u8›]; rfl)
        exact ⟨by scalar_tac, by omega, by scalar_tac⟩
      · have : ¬ c.val + 1 ≤ lastZeros (bytesOf x) := fun k => ‹¬ y = 0#u8› (byte_injective (e.1 k))
        exact (spec_ok _).2 (by dsimp only; omega)
    · exact (spec_ok _).2 (by dsimp only; scalar_tac)
  · exact (spec_ok _).2 (by dsimp only; scalar_tac)

theorem sig_val : chain_core.SIGNATURE.val = 3309 := Refine.Chain.SIGNATURE_val
@[step] theorem vote_len : forms.VOTE ⦃ r => r.val = 5756 ⦄ := by
  have := sig_val
  have := usize_big
  unfold forms.VOTE
  step*
theorem plain_val : forms.PLAIN = 0#u8 := by unfold forms.PLAIN; rfl
theorem salted_val : forms.SALTED = 1#u8 := by unfold forms.SALTED; rfl
theorem signed_val : forms.SIGNED = 2#u8 := by unfold forms.SIGNED; rfl
theorem fill_spec (v : alloc.vec.Vec U8) (n : Usize) (h : v.val.length ≤ n.val) :
    alloc.vec.Vec.resize core.clone.CloneU8 v n 0#u8 ⦃ r => bytes r.val = bytes v.val ++ zeros (n.val - v.val.length) ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, List.resize]
  simp [List.take_of_length_le h, bytes, zeros]

@[step] theorem trimmed_spec (x : Slice U8) : forms.Vote.trimmed x ⦃ v => bytesOf v = trim (bytesOf x) ⦄ := by
  unfold forms.Vote.trimmed
  have hl := lastZeros_le (bytesOf x)
  rw [bytes_length] at hl
  dsimp only
  step as ⟨z, hz⟩
  step as ⟨a, ha⟩
  refine spec_bind (sto x a (by scalar_tac)) fun s ⟨hs, _⟩ => ?_
  step as ⟨b, hb⟩
  rw [hb, bytesOf, hs, bytes_take, trim, bytes_length]
  congr 1
  scalar_tac
@[step] theorem of_spec (k : U8) (a b : Slice U8) (h : 1 + a.val.length + b.val.length ≤ 5756) :
    forms.Vote.of k a b ⦃ v => bytesOf v = vote k.val (bytesOf a ++ bytesOf b) ⦄ := by
  have := usize_big
  unfold forms.Vote.of
  step with vpush as ⟨v, h1, l1⟩
  have l1 : v.val.length = 1 := l1
  step with vext v a (by omega) as ⟨v2, h2, l2⟩
  step with vext v2 b (by omega) as ⟨v3, h3, l3⟩
  step as ⟨n, hn⟩
  step
  step as ⟨r, hr⟩
  rw [hr, bytesOf, deref_val, h3, h2, h1, vote, le_one]
  simp
@[step] theorem form_spec (v : forms.Vote) : forms.Vote.form v ⦃ k => k.val = form (bytesOf v) ⦄ := by
  unfold forms.Vote.form
  step as ⟨b, hb⟩
  rcases e : v.val with _ | ⟨y, l⟩
  · simp [hb, e, plain_val, form, bytesOf]
  · rw [if_neg (by simp [hb, e])]
    step as ⟨s, hs⟩
    refine spec_mono (sidx s 0#usize (by simp [hs, e])) fun k hk => ?_
    simp [hk, hs, e, form, bytesOf]
@[step] theorem content_spec (v : forms.Vote) (n : Usize) :
    forms.Vote.content v n ⦃ r => r.map ownedOf = content (bytesOf v) n.val ⦄ := by
  unfold forms.Vote.content
  step as ⟨b, hb⟩
  apply spec_bind (Pₘ := fun c : alloc.vec.Vec U8 => c.val = v.val.tail)
  · split
    · exact (spec_ok _).2 (by simp_all)
    · step as ⟨s, hs⟩
      have : v.val ≠ [] := by simp_all
      refine spec_bind (sfrom s 1#usize (by have := List.length_pos_iff.2 this; simp [hs]; omega)) fun t ⟨ht, _⟩ => ?_
      step as ⟨c, hc⟩
      simp [hc, ht, hs]
  intro c hc
  have e : (bytesOf v).tail = bytes c.val := by simp [hc, bytesOf, bytes]
  rw [content, e, bytes_length]
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  · have h : c.val.length ≤ n.val := by scalar_tac
    step with fill_spec c n h as ⟨r, hr⟩
    simp [h, ownedOf, hr]
theorem content_size {v : Bytes} {n : ℕ} {x : Bytes} (h : content v n = some x) : x.length = n := by
  unfold content at h
  split at h <;> simp at h
  subst h
  simp [zeros] at *
  omega

@[step] theorem cert_bytes_spec (hw : Wide) (c : forms.Certificate) (h : CertGood c) :
    c.bytes ⦃ r => ownedOf r = (certOf c).bytes ⦄ := by
  have := Refine.Freshet.max_eq hw
  have := sig_val
  unfold forms.Certificate.bytes
  cases c <;> simp only [CertGood, Small] at h <;> dsimp only <;> step with vpush as ⟨v, h1, l1⟩ <;>
    replace l1 : v.val.length = 1 := l1
  · rename_i l
    simp only [chain_scheme.list.List.bytes, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    step with vext v l (by omega) as ⟨r, hr, _⟩
    rw [ownedOf, hr, h1, plain_val]; rfl
  · rename_i l p
    simp only [chain_scheme.list.List.bytes, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    step with vext v l (by omega) as ⟨v2, h2, l2⟩
    step with vext v2 p (by omega) as ⟨v3, h3, l3⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step with fill_spec v3 k (by scalar_tac) as ⟨r, hr⟩
    rw [ownedOf, hr, h3, h2, h1, salted_val, show k.val - v3.val.length = 3309 - p.val.length by scalar_tac]
    simp [certOf, Cert.bytes, bytesOf]; rfl
  · rename_i l
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    step with vext v l (by omega) as ⟨r, hr, _⟩
    rw [ownedOf, hr, h1, signed_val]; rfl

@[step] theorem opened_size_spec (hw : Wide) (n : Usize) (h : 1 ≤ n.val) (h' : n.val < 2 ^ 32) :
    forms.opened_size n ⦃ r => r.val = openedSize n.val ⦄ := by
  have := Refine.Freshet.max_eq hw
  unfold forms.opened_size chain_core.committee.faults
  apply spec_bind (Pₘ := fun f : Usize => f.val = _root_.Consensus.faults n.val)
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [hb, ha]; rfl
  intro f hf
  have : f.val ≤ n.val := by rw [hf, _root_.Consensus.faults]; omega
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha, hf]; rfl
theorem unpadded_spec (hw : Wide) (n : Usize) (h : 1 ≤ n.val) (h' : n.val < 2 ^ 32) (x : Slice U8) (hx : x.val.length = 3309) :
    forms.unpadded n x ⦃ r => r.map (·.val) = unpadded n.val (bytesOf x) ⦄ := by
  have := sig_val
  unfold forms.unpadded unpadded
  step as ⟨s, hs⟩
  rw [← hs]
  split
  · rw [if_neg (fun c => by scalar_tac)]; exact (spec_ok _).2 rfl
  have hs' : s.val ≤ 3309 := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  step as ⟨j, hj⟩
  have e := le_lastZeros (bytesOf x) (3309 - s.val) (by simp [hx])
  rw [bytes_length, hx, show 3309 - (3309 - s.val) = s.val by omega] at e
  split
  · rw [if_neg (fun c => by have := e.2 c.2; scalar_tac)]; exact (spec_ok _).2 rfl
  · rw [if_pos ⟨hs', e.1 (by scalar_tac)⟩]; exact (spec_ok _).2 rfl

end Refine.ChainLocked
