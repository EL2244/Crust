import Meta.Marks
import Sylvanite.Proof.Leak.Bridge
import Sylvanite.Proof.Leak.ConstantTime
import Sylvanite.Proof.Leak.Holder
import Sylvanite.Proof.Leak.PasswordsPorter
import Sylvanite.Proof.Leak.PasswordsStrings
import Sylvanite.Proof.Leak.Shake
import Sylvanite.Proof.Leak.Sum
import Sylvanite.Proof.Leak.TokensCoins
import Sylvanite.Proof.Leak.TokensDesk
import Sylvanite.Proof.Leak.MarksTokens
import Sylvanite.Proof.Impl.ApiCommon
/-! What sponge.rs and sum.rs declassify, and facts for the other files of this folder. -/
open Aeneas Aeneas.Std Result sylvanite_core sylvanite_core.Shipped
namespace Sylvanite.Leak.Said
open Of.sylvanite_core Impl LeakCode LeakCode.Tokens
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

section
variable {α β ε : Type}
@[simp] theorem given_ok (a : α) (w : α → Pubs) : given (ok a) w = w a := rfl
@[simp] theorem given_nil (m : Result α) : given m (fun _ => []) = [] := by unfold given; split <;> rfl
theorem given_bind (m : Result α) (k : α → Result β) (w : β → Pubs) : given (m >>= k) w = given m fun a => given (k a) w := by
  by_cases c : ∃ a, m = ok a
  · obtain ⟨a, rfl⟩ := c; simp
  · have n {γ} (x : Result γ) (u) (h : ∀ a, x ≠ ok a) : given x u = [] := by
      unfold given; split
      · exact (h _ (Result.match.isOk.1 ‹_›)).elim
      · rfl
    rw [n m _ fun a e => c ⟨a, e⟩, n _ _ fun b e => c ((bind_eq_ok e).imp fun _ h => h.1)]
theorem given_spec {m : Result α} {P : α → Prop} (h : m ⦃ a => P a ⦄) {w : α → Pubs} {v} (k : ∀ a, P a → w a = v) :
    given m w = v := by
  obtain ⟨a, rfl, p⟩ := WP.spec_imp_exists h
  exact k a p
theorem of_dec {m : Result α} {t dm a w} (h : D [] m t dm) (e : m = ok a) (d : dm = ok w) : pubs t = w :=
  Result.ok_injective ((h.run e).symm.trans d)
theorem residual (T : Type) (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem deref_val (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem clone_eq (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨s, e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e]
end

/-- The bit that ends both comparisons in constant time. -/
theorem top_bit (x : U8) : given (core.num.U64.wrapping_sub 0#u64 (UScalar.cast .U64 x) >>> 63#i32) (fun y => [[y.val]]) =
    [[if x = 0#u8 then 0 else 1]] := by
  refine given_spec (U64.ShiftRight_IScalar_spec _ 63#i32 (by decide) (by decide)) fun y h => ?_
  rw [h.1, core.num.U64.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow, U8.cast_U64_val_eq]
  have := x.hBounds
  split
  · subst x; simp [UScalar.size, U64.size, U64.numBits]
  · have : x.val ≠ 0 := by scalar_tac
    simp [UScalar.size, U64.size, U64.numBits] at *; omega

theorem verdict {x : U8} {p q : Prop} [Decidable p] [Decidable q] (e : (do
      let y ← lift (UScalar.cast .U64 x); let y ← lift (core.num.U64.wrapping_sub 0#u64 y); let y ← y >>> 63#i32
      let y ← sylvanite_ct.public64 y; ok (decide (y = 0#u64))) = ok (decide p)) (h : p ↔ q) :
    [[if x = 0#u8 then 0 else 1]] = [[if q then 0 else 1]] := by
  simp only [lift, bind_tc_ok, sylvanite_ct.public64] at e
  obtain ⟨y, hy, e⟩ := bind_eq_ok e
  have t := top_bit x
  have : y = 0#u64 ↔ q := (decide_eq_decide.1 (Result.ok_injective e)).trans h
  rw [hy, given_ok] at t
  by_cases c : x = 0#u8 <;> simp only [c, if_true, if_false, List.cons.injEq, and_true] at t ⊢
  · rw [if_pos (this.1 (by scalar_tac))]
  · rw [if_neg fun k => by have := this.2 k; scalar_tac]

theorem sum_server (s) : pubs (sum.server.tr s) = [] := by read_marks []; rfl
theorem sum_evaluator (s) : pubs (sum.evaluator.tr s) = [] := by read_marks []; rfl
theorem sum_same (a b) : pubs (sum.same.tr a b) = [[(decide (a.val = b.val)).toNat]] := by
  read_marks []
  refine given_spec (Api.gather_words_spec a.to_slice b.to_slice (by simp [Slice.length])) fun x h => ?_
  simp only [h, Slice.eq_iff, Array.val_to_slice]

theorem absorb (h x) : pubs (sponge.Shake256.absorb.tr Perm.keccak_rs.tr h x) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.1 h x).quiet
theorem absorb_word (h x) : pubs (sponge.Shake256.absorb_word.tr Perm.keccak_rs.tr h x) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.2.1 h x).quiet
theorem finish (h) : pubs (sponge.Shake256.finish.tr Perm.keccak_rs.tr h) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.2.2.1 h).quiet
theorem block (h) : pubs (sponge.Shake256.block.tr Perm.keccak_rs.tr h) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.2.2.2.1 h).quiet
theorem squeeze (h x) : pubs (sponge.Shake256Reader.squeeze.tr Perm.keccak_rs.tr h x) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.2.2.2.2.1 h x).quiet
theorem hash_block (t a b) : pubs (sponge.hash_block.tr Perm.keccak_rs.tr t a b) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.2.2.2.2.2.1 t a b).quiet
theorem hash4 (t m) : pubs (sponge.hash4.tr Perm.keccak_rs.tr t m) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.2.2.2.2.2.2.1 t m).quiet
theorem block4 (t s a b) : pubs (sponge.block4.tr Perm.keccak_rs.tr t s a b) = [] :=
  (pubs_call _).symm.trans (quiet_shake.2.2.2.2.2.2.2.2.1 t s a b).quiet
theorem new : pubs sponge.Shake256.new.tr = [] := by read_marks []; rfl

end Sylvanite.Leak.Said
