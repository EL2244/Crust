import Refine.Freshet.Proof.Prepare.Label
import Refine.Freshet.Proof.Round
/-! # party.rs: the table of a session -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open ControlFlow
open Refine.RangeKeys (push_loop vpush list_ext! bytes_get nats_get)

/-- A table that the reader takes has the terms and the base that were put in. -/
theorem tableFrom_ok (hs : g.s.Ok) (hf : sh.Fits g) {plan keys entries : Bytes} {base : List ℕ} {T : Table} (hp : plan.length = 64)
    (hk : keys.length = 1952 * sh.keys) (hb : base.length = g.s.t) (hr : g.s.Rising base) (h : tableFrom O g sh plan keys base entries = .ok T) :
    T.s = g.s ∧ T.terms = sh.terms keys ∧ T.base = base ∧ T.tab.length = 64 := by
  have ec : (sh.terms keys).count = sh.keys := by simp [Terms.count, Shape.terms, hk]
  have ok : (sh.terms keys).Ok g.s :=
    ⟨List.length_pos_iff.2 hf.2.1, hf.2.2.1, ec ▸ (hf.sizes hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ec ▸ hk⟩
  have e := readTerms_bytes ok hs plan (byteList base ++ entries)
  have eb : numbers (byteList base) = base := by
    rw [numbers, byteList, List.map_map]
    refine (List.map_congr_left fun j hj => ?_).trans (List.map_id _)
    have := (hr.2 j hj).2; have := hs.2
    exact Nat.mod_eq_of_lt (by omega)
  have ea := cut_at (plan ++ (sh.terms keys).bytes) (byteList base) entries List.length_append (by rw [byteList, List.length_map, hb])
  rw [tableFrom, List.append_assoc, readTable] at h
  rw [hp] at e ea
  simp only [e, ok_bind, ea, eb] at h
  split_ifs at h
  obtain rfl := Except.ok.inj h
  exact ⟨rfl, rfl, rfl, by simp [bytesG, first]⟩

variable [X : Ext]
@[step] theorem table_from_spec (U : At X O grp g) (x : shape.Shape) (plan : A64) (keys : alloc.vec.Vec U8) (base : Slice U32) (req : Slice U8)
    (h : x.note.val.length + keys.val.length + base.val.length + req.val.length < 2 ^ 60) : party.table grp x plan keys base req ⦃ r =>
      Gives id tableOf (fun T => TableGood T ∧ T.setting = grp.setting) r
        (tableFrom O g (shapeOf x) (bytes plan.val) (bytes keys.val) (nats base.val) (bytes req.val)) ⦄ := by
  unfold party.table party.table_loop
  dsimp only
  apply spec_bind (push_loop _ (fun j (y : U8) => y.val = (base.val[j]!).val % 256) base.len _ rfl ?_ ?_)
  · rintro P ⟨l1, l2⟩
    have l1 : P.val.length = base.val.length := by simpa using l1
    have eP : bytes P.val = byteList (nats base.val) := list_ext! (by simp [byteList, l1]) fun j hj => by
      have hj : j < base.val.length := by simpa [l1] using hj
      rw [bytes_get, byteList, getElem!_pos (List.map _ _) _ (by simpa using hj), List.getElem_map, ← getElem!_pos (nats base.val), nats_get]
      exact Fin.ext (l2 j (by simpa using hj))
    step as ⟨τ, t1, t2, t3⟩
    step with table_encode_spec U.wide plan τ P.deref req (by rw [Short, t2]; omega) (by rw [Short, t3]; omega)
      (by rw [deref_val]; omega) as ⟨v, hv⟩
    have lv := congrArg List.length hv
    simp only [List.length_append, bytes_length, terms_length, termsOf, t2, t3, deref_val, l1, Array.property] at lv
    rw [t1, deref_val, eP] at hv
    refine spec_mono (table_decode_spec ⟨U.wide, U.runs, U.group.setting⟩ v.deref (by rw [Short, deref_val]; scalar_tac)) fun r hr => ?_
    rwa [deref_val, hv] at hr
  · intro j it it' v hj hn hl
    have hj' : j.val < base.val.length := by simpa using hj
    unfold party.table_loop.body
    dsimp only
    simp only [hn, lift, bind_tc_ok]
    step as ⟨y, hy⟩
    step with vpush as ⟨v', hv, _⟩
    exact ⟨_, _, by rw [← hy]; simp, hv, rfl⟩
  · intro it it' v hn
    unfold party.table_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

end Refine.Freshet.Prepare
