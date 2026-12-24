import Refine.RimeWider.Proof.Session.Base
import Refine.AllLive.Proof.Party.Commit
import Refine.AllLive.Proof.Party.Flag
/-! # Refusals, owners and words of polynomials -/
noncomputable section
namespace Refine.RimeWider.Session
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index fill_list slice_range vec_range vec_range_mut range_get drop_get splice_get replicate_get word_lt)
open AllLive.Tie.Steer (vec_put vec_put' rows_spec copy_spec)

/-! ## Refusals -/
theorem try_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res T) = ok (.Continue v) := rfl
theorem try_err {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem passed_on {T : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
section
variable {α β : Type}
theorem need_pos {p : Prop} (h : p) (w : Why) (f : Unit → Except Why β) : need p w >>= f = f () := by rw [need, if_pos h]; rfl
theorem need_neg {p : Prop} (h : ¬ p) (w : Why) (f : Unit → Except Why β) : need p w >>= f = .error w := by rw [need, if_neg h]; rfl
theorem must_some (w : Why) (x : α) (f : α → Except Why β) : must w (some x) >>= f = f x := rfl
theorem must_none (w : Why) (f : α → Except Why β) : must w (none : Option α) >>= f = .error w := rfl
theorem refuses {P : α → β → Prop} {e : Abort} {w : Why} (h : why e = w) : (ok (.Err e) : Result (Res α)) ⦃ (Gives P · (.error w)) ⦄ :=
  (spec_ok _).2 h
end
theorem every_none {l : List ℕ} {f : ℕ → Option Pair} (h : ¬ ∀ m ∈ l, (f m).isSome) : every l f = none := if_neg h
theorem every_some {l : List ℕ} {f : ℕ → Option Pair} (h : ∀ m ∈ l, (f m).isSome) :
    every l f = some fun m => if m ∈ l then (f m).getD 0 else 0 := if_pos h
theorem H_length (φ : Fns) (label : String) (parts : List Bytes) (n : ℕ) : (φ.H label parts n).length = n := by
  rw [Fns.H, first, List.length_ofFn]
theorem bytes_part (l : List U8) (a n : ℕ) : bytes (part l a n) = part (bytes l) a n := by rw [part, part, bytes_take, bytes_drop]

/-! ## Owners -/
theorem owns_spec [rime_wider.Ext] {φ : Fns} {x : party.Signer} {a : Signer} (h : IsKeyed φ x a) {o : party.Owner} {w : Owner}
    (ho : IsOwner o w) : party.Signer.owns x o ⦃ r => r = if a.Owns φ w then .Ok () else .Err .Refused ⦄ := by
  unfold party.Signer.owns
  have e1 : (o.gid.val = x.g.gid.val) ↔ w.gid = a.g.gid φ := by rw [← ho.1, ← h.group.gid, bytes_inj]
  have e2 : o.i = x.i ↔ w.i = a.i := by
    have k1 := ho.2.1; have k2 := h.party.1
    exact ⟨fun e => by rw [e] at k1; omega, fun e => UScalar.eq_of_val_eq (by omega)⟩
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok, slice_eq, Array.val_to_slice, decide_eq_true_eq, e1, e2, Signer.Owns]
  by_cases c1 : w.gid = a.g.gid φ <;> by_cases c2 : w.i = a.i <;> simp [c1, c2]
theorem serves_eq [rime_wider.Ext] {φ : Fns} {x : party.Signer} {a : Signer} (h : IsDrawn φ x a) (s : U64) :
    party.Signer.serves x s = ok true := by
  unfold party.Signer.serves; rw [h.free]

/-! ## Words -/
theorem lifted_words (a : SignedPoly) (h : ∀ j < 256, |(a.val[j]!).val| < (q : ℤ)) :
    mldsa.ring.lifted a ⦃ r => Red r ∧ ∀ j < 256, ((r.val[j]!).val : Fq) = (a.val[j]!).val ⦄ := by
  have n : Refine.Mldsa.norm1 (Refine.Mldsa.si a) < q := by
    refine Nat.lt_succ_of_le ((Refine.Mldsa.norm1_le _ (q - 1)).2 fun j => ?_)
    have := h j.val j.isLt
    rw [Fin.getElem_fin, Refine.Mldsa.si_getElem a j.val j.isLt]
    rw [Int.abs_eq_natAbs] at this
    unfold q at this ⊢; omega
  refine spec_mono (Refine.Mldsa.lifted_spec a n) fun r ⟨h1, h2⟩ => ⟨h1, fun j hj => ?_⟩
  have := congrArg (·[j]) h2
  rw [getElem!_pos r.val j (by simpa using hj), getElem!_pos a.val j (by simpa using hj)]
  simpa [Refine.Mldsa.rq, Fips204.toRq, Refine.Mldsa.si] using this
theorem add_words (a b : Poly) (ha : Red a) (hb : Red b) : mldsa.ring.add_assign a b ⦃ r => Red r ∧
    ∀ j < 256, ((r.val[j]!).val : Fq) = ((a.val[j]!).val : Fq) + ((b.val[j]!).val : Fq) ⦄ := by
  refine spec_mono (Refine.Mldsa.add_assign_spec a b ha hb) fun r ⟨h1, h2⟩ => ⟨h1, fun j hj => ?_⟩
  have := congrArg (·[j]) h2
  rw [getElem!_pos r.val j (by simpa using hj), getElem!_pos a.val j (by simpa using hj), getElem!_pos b.val j (by simpa using hj)]
  simpa [Refine.Mldsa.rq] using this
/-- Coefficient j of polynomial l of a vector within the sampler's range for nonces is below q in size. -/
theorem nonce_small {ρ : Row} (hρ : ρ ∈ rows) {v : List SignedPoly} {y : Pair} (hv : IsVec v y) (hy : Small (reach ρ.nonce) y)
    {l : ℕ} (hl : l < 11) (j : ℕ) (hj : j < 256) : |((v[l]!).val[j]!).val| < (q : ℤ) := by
  have e := hv.2 (256 * l + j) (by omega)
  rw [co, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] at e
  rw [e]
  exact (hy _).trans_lt ((tame hρ).reach.2.2.1.trans (by unfold q; norm_num))
theorem coef_fst (y : Pair) (p : Fin (5 * 256)) : coef y p.val = y.1 p := dif_pos p.isLt
end Refine.RimeWider.Session
