import Sylvanite.Spec.Lemmas.Code.ReduceLayer
import Sylvanite.Proof.Impl.ReduceRouted
import Sylvanite.Gen.Reduce.Layer
import Sylvanite.Proof.Impl.NizkList
/-! The message functions of code/reduce/src/layer.rs. -/
open Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Impl.Layer
open Cost Final

abbrev V := alloc.vec.Vec U8
def str (v : V) : Bytes := bytesV v.val

@[step] theorem flag_spec (b : Bool) : layer.flag b ⦃ r => r.bv = flag b ⦄ := by
  unfold layer.flag; cases b <;> simp [flag] <;> rfl

@[step] theorem reply_spec (l : V) (a b : Option V) (ok : Bool) :
    layer.reply l a b ok ⦃ m => ofMsg m = [str l, [flag a.isSome, flag b.isSome, 0, flag ok],
      (a.map str).getD [], (b.map str).getD []] ⦄ := by
  unfold layer.reply
  cases a <;> cases b <;> (repeat' (first | step | scalar_tac)) <;>
    simp_all [ofMsg, bytesV, str] <;> scalar_tac

theorem extend_vecs (v : RMsg) (s : Slice V) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice (core.clone.CloneallocvecVec core.clone.CloneU8) v s
      ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_gen _ (fun _ => clone_vec_eq _ (fun _ => rfl) _) v s h

theorem with_outs_spec (m : RMsg) (outs : Slice V) {l f0 f1 f2 f3 rest}
    (h : ofMsg m = l :: [f0, f1, f2, f3] :: rest) (hl : m.val.length + outs.val.length ≤ Usize.max) :
    layer.with_outs m outs ⦃ r => ofMsg r = l :: [f0, f1, 1, f3] :: rest ++ outs.val.map str ⦄ := by
  obtain ⟨x, f, r, e⟩ : ∃ x f r, m.val = x :: f :: r := by
    rcases hm : m.val with _ | ⟨x, _ | ⟨f, r⟩⟩ <;> simp [ofMsg, hm] at h
    exact ⟨_, _, _, rfl⟩
  simp only [ofMsg, e, List.map_cons, List.cons.injEq] at h
  have h4 : f.val.length = 4 := by simpa [bytesV] using congrArg List.length h.2.1
  have hm : 1 < m.val.length := by simp [e]
  unfold layer.with_outs
  step as ⟨v, back, hv, hb⟩
  obtain rfl : v = f := by simp [hv, e]
  step as ⟨_, back1, _, hb1⟩
  step with extend_vecs as ⟨r, hr⟩
  · rw [hb]; simpa using hl
  have : bytesV (v.val.set 2 1#u8) = [f0, f1, 1, f3] := by
    have := h.2.1; unfold bytesV at this ⊢; rw [List.map_set, this]; rfl
  simp [ofMsg, hr, hb, hb1, e, h.1, h.2.2, this, str]

/-- The message is the encoding of a reply without outputs. -/
theorem reply_enc (l : List ℕ) (a b : Option Bytes) (ok : Bool) :
    Reply.enc ⟨l, a, b, none, ok⟩ = [l.map (BitVec.ofNat 8), [flag a.isSome, flag b.isSome, 0, flag ok],
      a.getD [], b.getD []] := rfl

@[step] theorem down_spec (op : U8) (m : RMsg) (o : Usize) (ho : o.val ≤ m.val.length)
    (hm : m.val.length < 2 ^ 31) : layer.down op m o ⦃ r => ofMsg r = [op.bv] :: (ofMsg m).drop o.val ⦄ := by
  unfold layer.down
  step; step; step as ⟨s, hs, hl⟩
  step with extend_vecs
  simp_all [ofMsg, bytesV, List.slice]

@[step] theorem num_spec (n : U128) : layer.num n ⦃ r => str r = num n.val ⦄ := by
  unfold layer.num layer.num_loop
  apply loop.spec_decr_nat (fun p : V × I32 => (16 - p.2.val).toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 16 ∧
      str p.1 = (List.range p.2.val.toNat).map fun i => BitVec.ofNat 8 (n.val / 256 ^ i))
  · rintro ⟨v, i⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    have hl : v.val.length = i.val.toNat := by simpa [str, bytesV] using congrArg List.length h2
    unfold layer.num_loop.body
    split
    · step as ⟨a, ha⟩
      step as ⟨b, hb, _⟩
      step as ⟨c, hc⟩
      have hv : v.val.length < Usize.max := by scalar_tac
      step as ⟨d, hd⟩
      step as ⟨e, he⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      rw [show e.val.toNat = i.val.toNat + 1 by omega, List.range_succ, List.map_append, ← h2]
      simp only [str, hd, bytesV, List.map_append, List.map_cons, List.map_nil]
      congr 2
      apply BitVec.eq_of_toNat_eq
      have : a.val.toNat = 8 * i.val.toNat := by omega
      simp [hc, hb, Nat.shiftRight_eq_div_pow, this, pow_mul]
    · have : i.val.toNat = 16 := by scalar_tac
      simpa [this, num] using h2
  · simp [str, bytesV]

@[step] theorem unnum_spec (b : Slice U8) (hb : b.val.length = 16) :
    layer.unnum b ⦃ r => r.val = unnum (bytesV b.val) ⦄ := by
  unfold layer.unnum layer.unnum_loop
  apply loop.spec_decr_nat (fun p : U128 × Usize => p.2.val)
    (fun p => p.2.val ≤ 16 ∧ p.1.val = unnum ((bytesV b.val).drop p.2.val) ∧ p.1.val < 256 ^ (16 - p.2.val))
  · rintro ⟨n, i⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    unfold layer.unnum_loop.body
    split
    · step as ⟨a, ha⟩
      step as ⟨c, hc, _⟩
      step as ⟨d, hd⟩
      step as ⟨e, he⟩
      step as ⟨f, hf, _⟩
      have hn : n.val < 256 ^ 15 := h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by scalar_tac))
      have e1 : c.val = n.val * 256 := by
        rw [hc, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
      have e2 : e.val = d.val := by rw [he]; scalar_tac
      have e3 : f.val = d.val + 256 * n.val := by
        rw [hf, UScalar.val_or, e1, e2, Nat.mul_comm, show 256 = 2 ^ 8 from rfl,
          ← Nat.two_pow_add_eq_or_of_lt (by scalar_tac)]; omega
      have e4 : (bytesV b.val).drop a.val = d.bv :: (bytesV b.val).drop i.val := by
        rw [List.drop_eq_getElem_cons (by simp [bytesV]; omega), show a.val + 1 = i.val by scalar_tac]
        simp [bytesV, hd]
      refine ⟨by omega, ?_, ?_, by scalar_tac⟩
      · rw [e4, e3, h1]; simp [unnum, Nat.ofDigits_cons]
      · rw [show 16 - a.val = 16 - i.val + 1 by scalar_tac, pow_succ, e3]; scalar_tac
    · have : i.val = 0 := by scalar_tac
      simpa [this] using h1
  · simp [unnum, bytesV, hb]

end Sylvanite.Impl.Layer
