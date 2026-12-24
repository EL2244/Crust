import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundOut
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundTake
import Refine.MoulinMajorityFull.Proof.ReplayHash
import Rust.MoulinMajorityFull.Funs.Replay
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {b : Board G}

def bareOf (f : MoulinMajority.Field G) (q : List Bytes) : Bytes := match f with | .echo .. | .batched .. => q.headD [] | _ => q.flatten
theorem bare_take {q : List Bytes} (w : List.Forall₂ Fills (sentForm (bareLink t n j) j f) q) {m : ℕ}
    (hm : m = if j ∈ f.senders t ∧ tagged f then 32 * (f.targets t j).length else 0) :
    m ≤ q.flatten.length ∧ q.flatten.take (q.flatten.length - m) = bareOf f q := by
  by_cases u : j ∈ f.senders t
  · rw [form_on u] at w
    cases f <;> simp only [u, tagged, bareOf, true_and, Bool.false_eq_true, or_self, if_false, or_true, true_or, if_true, onForm] at hm w ⊢
    case echo | batched =>
      obtain ⟨z, ts, rfl, wt⟩ : ∃ z ts, q = z :: ts ∧ List.Forall₂ Fills _ ts := by cases w with | cons a b => exact ⟨_, _, rfl, b⟩
      rw [hm, ← (tags_fill wt).2.2]; simp
    all_goals simp [hm]
  · rw [form_off u, List.forall₂_nil_left_iff] at w
    subst w; rw [hm, if_neg fun a => u a.1]; cases f <;> simp [bareOf]
variable [X : MoulinMajority.Rust.Ext]
theorem untagged_spec (h : QuorumFits c t) (fields : Slice wire.Field) (e : List.Forall₂ (Stands t b.n b.summed) fields.val b.fields)
    (few : b.fields.length ≤ 4) {p} (hp : At t p j) (d : Slice U8) {x} (hx : b.parts t j (bytes d.val) = some x) :
    replay.untagged fields c p d ⦃ r => bytes r.val = X.hashed "message" (X.longParts (untagged x)) ⦄ := by
  have l := e.length_eq
  have w := msg_of hx
  have xl := w.length
  unfold replay.untagged
  have lp (v : alloc.vec.Vec U8) (hv : v.val = []) : replay.untagged_loop ⟨0#usize, fields.len⟩ fields c p d v 0#usize ⦃ r => bytes r.val = untagged x ⦄ := by
    unfold replay.untagged_loop
    refine span_loop _ (fun k (r : alloc.vec.Vec U8 × Usize) => r.2.val = (before x k).length ∧ bytes r.1.val = untagged (x.take k) ∧
      r.1.val.length ≤ r.2.val) _ _ _ _ (by simp) (by simp [hv, before, untagged]) (fun k it it' ⟨r, o⟩ _ hk en ⟨i1, i2, i3⟩ => ?_)
      fun it ⟨r, o⟩ en I => ?_
    · simp only [replay.untagged_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      dsimp only at i1 i2 i3
      have hk : k.val < b.fields.length := by simpa [l] using hk
      have st := stands_at e (show k.val < _ by omega) hk
      have fk := w.at (List.getElem?_eq_getElem hk)
      have xk : x[k.val] = (b.fields[k.val], piece x k.val) := by
        refine Prod.ext ?_ (by simp [piece, List.getElem?_eq_getElem (show k.val < x.length by omega)])
        simp [← w.fields]
      step as ⟨fl, efl⟩
      step with Out.sent_in h (efl ▸ st) hp as ⟨v, sv, hv, _⟩
      have := form_long h (efl ▸ st) (at_mem hp)
      step with Out.tags_in h (efl ▸ st) hp as ⟨tg, et⟩
      step with Out.len' h.wide v.deref (by simpa using hv.1) (by rw [Plan.deref_val, hv.2.1]; omega) as ⟨z, ez⟩
      rw [Plan.deref_val, hv.2.1, ← fills_flat fk] at ez
      obtain ⟨b1, b2⟩ := bare_take fk et
      obtain ⟨s1, -⟩ := w.slice (k := k.val) (by omega) le_rfl
      obtain ⟨-, s2⟩ := w.slice (k := k.val) (by omega) (Nat.sub_le _ tg.val)
      rw [bytes_length] at s1
      step as ⟨z1, ez1⟩
      step as ⟨z2, ez2, _⟩
      step as ⟨y, ey, ly⟩
      step with Plan.extend8 r y (by scalar_tac) as ⟨r', er⟩
      refine ⟨by rw [before_succ (by omega), List.length_append]; omega, ?_, by rw [er, List.length_append]; scalar_tac⟩
      rw [er, bytes_append, i2, ey, vb_slice, i1, show z2.val = (before x k.val).length + ((piece x k.val).flatten.length - tg.val) by omega, s2, b2,
        List.take_add_one, List.getElem?_eq_getElem (by omega), xk, untagged, untagged, List.flatMap_append, Option.toList_some, List.flatMap_singleton]
      rfl
    · simp only [replay.untagged_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 (by have := I.2.1; rwa [List.take_of_length_le (by simp; omega)] at this)
  step with lp (alloc.vec.Vec.with_capacity U8 d.len) rfl as ⟨r, er⟩
  refine spec_mono (hash_long_spec (spells_toStr _ (by decide +kernel)) _) fun a ea => ?_
  rw [ea, Plan.deref_val, er]; exact bytes_arr 64#usize _
theorem le_lead : ∀ (n : ℕ) (t : Xof), MoulinMajority.le n (lead t n) = t.first n
  | 0, _ => rfl
  | n + 1, t => by
    have := (t 0).isLt
    rw [Byte.le_succ, first_succ, lead_succ, show ((t 0).val + 256 * lead (t.past 1) n) / 256 = lead (t.past 1) n by omega, le_lead]
    exact congrArg (· :: _) (Fin.ext (by simp))
theorem computes_longHash (y : Bytes) : Computes X.toTables (longHash y) (X.hashed "message" (X.longParts y)) := by
  convert Again.computes_long (X := X.toTables) y using 3
  rw [Tables.longParts, Again.longParts, Again.lanesOf]
  congr 1
  refine List.flatMap_congr fun j hj => ?_
  have := List.mem_range.1 hj
  rw [wordOfFour, le_lead]
  refine List.ext_getElem (by rw [first_length, List.length_take, List.length_drop, List.length_ofFn]; omega) fun k a b => ?_
  have : k < 8 := by rwa [first_length] at a
  simp only [Xof.first, Xof.past, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
    Tables.shake256, dif_pos (show 8 * (j / 4) + k < 256 by omega)]
  rfl
end Refine.MoulinMajorityFull.Coordinator.Cf
