import Digest.Ring
import Refine.Aggregate.Proof.Check.Header
import Refine.Aggregate.Proof.Laws
import Refine.Aggregate.Proof.Table.Loop
open Aggregate.Reader aggregate_verify.header

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem com_head_eq : HEAD = ok 15#usize := by
  have : HEAD ⦃ r => r = 15#usize ⦄ := by
    simp (config := {decide := true}) only [HEAD, ROOT_WORDS, DRAWN_WORDS,
      SALT_BYTES, shake.hw, if_false]
    step*
  obtain ⟨r, h, rfl⟩ := (WP.spec_equiv_exists _ _).1 this
  exact h

theorem com_cast_usize (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] <;> omega

theorem com_max_bytes_eq : MAX_BYTES = ok 524408#usize := by
  have : MAX_BYTES ⦃ r => r = 524408#usize ⦄ := by
    simp only [MAX_BYTES, domains.MAX_KEYS, com_head_eq]
    step as ⟨i, hi⟩
    have : i.val = 65536 := by simp_all [U64.size, U64.numBits]
    have := com_cast_usize i (by omega)
    simp only [lift, bind_tc_ok]
    step*
  obtain ⟨r, h, rfl⟩ := (WP.spec_equiv_exists _ _).1 this
  exact h

theorem com_allM : ∀ l m : List U64, l.length = m.length →
    List.allM (fun ((x, y) : U64 × U64) => do let b ← core.cmp.PartialEqU64.ne x y; ok (decide (¬ b = true))) (l.zip m) =
      ok (decide (l = m))
  | [], [], _ => rfl
  | x :: l, y :: m, h => by
    have ih := com_allM l m (by simpa using h)
    by_cases e : x = y
    · subst e
      simp only [List.zip_cons_cons, List.allM] at ih ⊢
      simp [liftFun2] at ih ⊢
      exact ih
    · have : x.val ≠ y.val := fun c => e (by scalar_tac)
      simp [liftFun2, e, pure, this]

theorem com_fn_inj {a b : Std.Array U64 8#usize} : (fn a : Fin 8 → Word) = fn b ↔ a.val = b.val := by
  refine ⟨fun h => List.ext_getElem (by simp) fun i h1 h2 => ?_, fun h => by unfold fn; rw [h]⟩
  have := congrFun h ⟨i, by simpa using h1⟩
  simp only [fn, getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this
  exact Table.wd_inj.1 this

@[step] theorem id_eq_spec (a b : header.Id) : Id.Insts.CoreCmpPartialEqId.eq a b ⦃ r =>
    r = true ↔ (fn a : Fin 8 → Word) = fn b ⦄ := by
  unfold Id.Insts.CoreCmpPartialEqId.eq core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp), com_allM _ _ (by simp), com_fn_inj]
  simp

theorem com_anyM : ∀ l : List U64, List.anyM (core.cmp.PartialEqU64.eq 0#u64) l = ok (decide (0 ∈ u64s l))
  | [] => rfl
  | x :: l => by
    have ih := com_anyM l
    by_cases e : 0#u64 = x
    · subst e; simp [List.anyM, liftFun2, u64s, pure]
    · have : x.val ≠ 0 := fun c => e (by scalar_tac)
      simp only [List.anyM]
      simp [liftFun2, e, u64s, this.symm] at ih ⊢
      exact ih

theorem com_contains (s : Slice U64) :
    core.slice.Slice.contains core.cmp.PartialEqU64 s 0#u64 = ok (decide (0 ∈ u64s s.val)) := com_anyM s.val

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val}

theorem id_of_spec (I : Implements X g) (ws : Slice U64) (h : ws.val.length ≤ Nw) :
    Id.of ws ⦃ d => fn d = cv (g (.keys (cut (wds ws.val)))) ⦄ := by
  unfold Id.of
  step with I.root_id ws h as ⟨d, hd⟩
  exact hd

end Refine.Aggregate.Check
