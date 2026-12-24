import Refine.GraupelReshare.Statement.Stored
import Refine.GraupelReshare.Proof.Mark
import Refine.Graupel.Proof.StoredMark
/-! # The record of tags at rest -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust graupel_reshare
open Refine.Graupel.Stored Refine.Graupel.Residues

theorem tagsAtRest : TagsAtRest := fun nm => by
  have := usize_big
  have n : graupel.mark.NAME = .ok 129#usize := value (by unfold graupel.mark.NAME; step*)
  have ln : nm.val.length = 129 := nm.property
  refine ⟨fun x ok => ?_, fun y h => ?_⟩
  · unfold dealt.NewStored.sealed
    step with Mark.marks.1 x ok as ⟨t, et⟩
    have lt : t.val.val.length ≤ 2 ^ 15 := by
      obtain ⟨m, a, -, b, c⟩ := ok
      rw [← bytes_length, et, Mark.kept_length x m b c]; omega
    simp only [zz_get, zz_new, zz_mut, n, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    have z : (alloc.vec.Vec.with_capacity U8 i).val = [] := rfl
    have z' : (alloc.vec.Vec.with_capacity U8 i).length = 0 := rfl
    step as ⟨v, ev⟩
    have lv : v.val.length = 129 := by rw [ev, z, to_slice_val]; exact ln
    have ld : t.val.deref.val.length = t.val.val.length := by rw [deref_val]
    step as ⟨w, ew⟩
    refine spec_mono (seal_spec _ (by rw [Slice.length, deref_val, ew, List.length_append]; omega)) fun s hs => ?_
    rw [hs, deref_val, ew, ev, z, bytes_append, deref_val, et, to_slice_val]; rfl
  unfold dealt.NewStored.unseal
  refine spec_bind (open_spec y h) ?_
  rintro (r | e) out <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, n]
  swap
  · exact (spec_ok _).2 ⟨.inl out.1, fun x _ _ => out.2 _⟩
  have parts (x) (e : Graupel.Stored.sealed (bytes nm.val ++ keptBytes x) = bytes y.val) :
      r.val.take 129 = nm.val ∧ keptBytes x = bytes (r.val.drop 129) := by
    have e := sealed_inj (e.trans out.symm)
    rw [bytes_drop, ← e, List.drop_left' (by rw [bytes_length, ln])]
    exact ⟨bytes_injective (by rw [bytes_take, ← e, List.take_left' (by rw [bytes_length, ln])]), rfl⟩
  split
  · refine (spec_ok _).2 ⟨.inr rfl, fun x _ _ e => ?_⟩
    have := congrArg List.length (parts x e).1
    rw [List.length_take] at this
    scalar_tac
  step as ⟨s, es, ls⟩
  have same : ∀ a b : List U8, core.cmp.listEq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
    intro a
    induction a with
    | nil => rintro (_ | _) <;> simp [core.cmp.listEq]
    | cons u a ih => rintro (_ | ⟨v, b⟩) <;> simp [core.cmp.listEq, ih]; split <;> simp [*]
  have es' : s.val = r.val.take 129 := es
  simp only [Slice.Insts.CoreCmpPartialEqArray.ne, core.cmp.sameList, same, if_pos (ls.trans ln.symm)]
  rw [show ((!·) <$> ok (decide (s.val = nm.val)) : Result Bool) = ok (!decide (s.val = nm.val)) from bind_tc_ok _ fun x => ok (!x),
    bind_tc_ok]
  by_cases c : s.val = nm.val
  swap
  · rw [if_pos (by simp [c])]
    exact (spec_ok _).2 ⟨.inr rfl, fun x _ _ e => c (es'.trans (parts x e).1)⟩
  rw [if_neg (by simp [c])]
  step as ⟨t, et, lt⟩
  refine spec_bind (Mark.marks.2.1 t) ?_
  rintro (x | e) o <;> simp only [bind_tc_ok, residual_eq]
  swap
  · exact (spec_ok _).2 ⟨.inl o.1, fun x ok _ e => o.2 x ok (et ▸ (parts x e).2)⟩
  step as ⟨i, ei⟩
  step as ⟨p, ep⟩
  have last : nm.val[128]? = some p := by
    rw [List.getElem?_eq_getElem (by omega), ep]; congr 2; omega
  split
  · refine (spec_ok _).2 ⟨o.1, ‹x.party = p› ▸ last, Eq.trans (congrArg Graupel.Stored.sealed ?_) out⟩
    rw [o.2, ← c, es', et, ← bytes_append]; exact congrArg _ (List.take_append_drop ..)
  · refine (spec_ok _).2 ⟨.inr rfl, fun x' _ q e => ‹¬ _› ?_⟩
    have same := congrArg (·[64]?) ((parts x' e).2.trans (et ▸ o.2.symm))
    have at64 (z : NewStored) : (keptBytes z)[64]? = some (byte z.party) := by
      have : (bytes z.handle.val).length = 64 := by rw [bytes_length]; exact z.handle.property
      simp only [keptBytes, List.append_assoc]
      rw [List.getElem?_append_right this.le, this]; rfl
    simp only [at64, Option.some.injEq] at same
    rw [← Option.some.inj (last.symm.trans q).symm]
    exact UScalar.eq_of_val_eq (congrArg Fin.val same).symm
end Refine.GraupelReshare
