import Refine.SeedEngine.Proof.After.Base
import Refine.SeedEngine.Proof.After.Serves
/-! # A run after the message: the tested wires of a check, and the parts toward one target -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof

/-- One item of the list of the code holds one claim. -/
abbrev Held (P : Plan) (u : run.after.Active) (v : Pending) : Prop := u.check.val = v.check ∧ u.ring.val = v.ring ∧
  v.check < P.checks.val.length ∧ v.ring < (checkOf P v.check).folds.val.length ∧ Check.Claims P (v.folds P) v.level u.claim v.claim
/-- The points of the tested wires of a claim. -/
abbrev Tested (P : Plan) (m : Mem) (d : store.Data) (a : Pending) : Prop :=
  IsVec (deg P) 1 (a.folds P).ring (Check.testedCount (a.folds P)) d (Check.tested P (a.folds P) m a.claim)

/-- The check rings of runs. -/
def Late (ring : Ring) : Prop := ring = .K ∨ ring = .F ∨ ring = .P26
theorem late {P : Plan} (h : Running P) {c f} (hc : c ∈ P.checks.val) (hf : f ∈ c.folds.val) : Late f.ring := by
  simpa [Late] using (h.plain.1.rings.1 c hc).subset (List.mem_map_of_mem hf)
theorem encode_le {m : ℕ} {ring : Ring} {p v} (hr : Late ring) (h : IsPart ring 1 p v) : (encode m ring v).length ≤ 33 := by
  rcases hr with rfl | rfl | rfl <;> cases p <;> try exact h.elim
  · obtain ⟨-, rfl⟩ := h; simp [encode, wholeK, Vec.ks, kBytes]
  · obtain ⟨-, -, rfl⟩ := h; simp [encode, wholeF, Vec.fs, fBytes_length]
  · obtain ⟨-, -, rfl⟩ := h; simp [encode, pList, Vec.ts, pack, (pCoeffs_spec _).1]

theorem put_all_spec (W : Words64) {m : ℕ} (hm : Degree m) (out : alloc.vec.Vec U8) (parts : Slice terms.Part) (rings : Slice Ring) {v}
    (h : AreParts rings.val parts.val v) (hr : ∀ ring ∈ rings.val, Late ring) (hl : rings.val.length ≤ 3)
    (ho : out.val.length + 99 < 2 ^ 59) : run.put_all out parts rings ⦃ o =>
      bytes o.val = bytes out.val ++ (List.zipWith (encode m) rings.val v).flatten ∧ o.val.length ≤ out.val.length + 99 ⦄ := by
  unfold run.put_all run.put_all_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ ((List.zipWith (encode m) rings.val v).take k).flatten ∧
    o.val.length ≤ out.val.length + 33 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e I
    have hi : i.val < rings.val.length := by simpa using hi
    have hp : i.val < parts.val.length := h.1 ▸ hi
    have hv : i.val < v.length := h.2.1 ▸ hi
    have part := h.2.2 i.val hp
    rw [getElem!_pos rings.val _ hi, getElem!_pos v _ hv] at part
    simp only [run.put_all_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨g, eg⟩
    subst ep eg
    refine spec_bind ((putsParts_holds W _ 1#usize _ _ (by simp [cap]) part).2 m o hm (by simp) (by omega)) fun o' ho' =>
      (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ho', I.1, List.take_succ_eq_append_getElem (by simp; omega), List.flatten_append, List.append_assoc]; simp
    · have := encode_le (m := m) (hr _ (List.getElem_mem hi)) part
      have := congrArg List.length ho'
      simp only [bytes_length, List.length_append] at this
      omega
  · intro it it' o e I
    simp only [run.put_all_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by have := I.2; simp at this; omega⟩
    rw [I.1, List.take_of_length_le (by simp)]

theorem close_spec (W : Words64) {P : Plan} {s m} (S : Stands P s m) (laws : ∀ c ∈ P.checks.val, ∀ f ∈ c.folds.val, ChecksOn P f)
    (l : alloc.vec.Vec run.after.Active) {a : List Pending} (h : List.Forall₂ (Held P) l.val a) (ha : a.length < cap) (c : Usize)
    (due : ∀ y ∈ a.filter (·.check = c.val), y.level = (y.folds P).blocks.val.length ∧ Check.OpenThere P (y.folds P) m) :
    run.after.close l P s c ⦃ t l' => List.Forall₂ (Tested P m) t.val (a.filter (·.check = c.val)) ∧
      List.Forall₂ (Held P) l'.val (a.filter (·.check ≠ c.val)) ⦄ := by
  have M := umax W
  rw [cap_eq] at ha
  unfold run.after.close run.after.close_loop
  refine loop.spec_decr_nat (fun y : alloc.vec.Vec run.after.Active × alloc.vec.Vec store.Data × Usize => y.1.val.length - y.2.2.val)
    (fun y => ∃ d rest L1 L2, a = d ++ rest ∧ y.1.val = L1 ++ L2 ∧ y.2.2.val = L1.length ∧
      List.Forall₂ (Held P) L1 (d.filter (·.check ≠ c.val)) ∧ List.Forall₂ (Held P) L2 rest ∧
      List.Forall₂ (Tested P m) y.2.1.val (d.filter (·.check = c.val))) _ _ _ ?_ ⟨[], a, [], l.val, rfl, rfl, rfl, .nil, h, .nil⟩
  rintro ⟨v, t, n⟩ ⟨d, rest, L1, L2, e1, e2, e3, I1, I2, I3⟩
  dsimp only at e2 e3 I3
  simp only [run.after.close_loop.body]
  split
  · rename_i g
    have g : n.val < v.val.length := by simpa using g
    obtain ⟨u, y, L2, rest, it, J2, rfl, rfl⟩ : ∃ u y L rest', Held P u y ∧ List.Forall₂ (Held P) L rest' ∧ L2 = u :: L ∧ rest = y :: rest' := by
      cases I2 with
      | nil => rw [e2, e3] at g; simp at g
      | cons a b => exact ⟨_, _, _, _, a, b, rfl, rfl⟩
    have eu : v.val[n.val] = u := by simp [e2, e3]
    step as ⟨w, hw⟩
    rw [eu] at hw
    subst hw
    split
    · rename_i z
      have z : y.check = c.val := by rw [← it.1, z]
      have hd := due y (by simp [e1, z])
      have hc : c.val < P.checks.val.length := z ▸ it.2.2.1
      have hi : w.ring.val < (checkOf P c.val).folds.val.length := by rw [it.2.1, ← z]; exact it.2.2.2.1
      have ef : foldsAt P c.val w.ring.val = y.folds P := by rw [Pending.folds, z, it.2.1]
      simp only [alloc.vec.Vec.remove, List.getElem?_eq_getElem g, eu, bind_tc_ok]
      refine spec_bind (check_at c hc) ?_
      rintro _ rfl
      refine spec_bind (folds_at w.ring hi) ?_
      rintro _ rfl
      rw [ef]
      have law := (laws _ (check_mem hc) _ (folds_mem hi) s m S).2.2
      rw [ef] at law
      refine spec_bind ((law _ _ (hd.1 ▸ it.2.2.2.2)).2 hd.2) fun q hq => ?_
      have : t.val.length < Usize.max := by
        have := I3.length_eq
        have := List.length_filter_le (fun y : Pending => decide (y.check = c.val)) d
        simp [e1] at ha; omega
      step as ⟨t', ht'⟩
      refine ⟨⟨d ++ [y], rest, L1, L2, by simp [e1], ?_, e3, by simpa [List.filter_append, z] using I1, J2, ?_⟩, ?_⟩
      · simp [e2, e3, List.eraseIdx_append_of_length_le]
      · rw [ht', List.filter_append, List.filter_cons_of_pos (by simpa using z)]
        exact List.rel_append I3 (.cons hq .nil)
      · simp [e2, e3, List.eraseIdx_append_of_length_le]
    · rename_i z
      have z : ¬ y.check = c.val := fun e => z (UScalar.eq_of_val_eq (it.1.trans e))
      have := v.property
      step as ⟨n', hn'⟩
      refine ⟨⟨d ++ [y], rest, L1 ++ [w], L2, by simp [e1], by simp [e2], by simp [hn', e3], ?_, J2,
        by simpa [List.filter_append, z] using I3⟩, by omega⟩
      rw [List.filter_append, List.filter_cons_of_pos (by simpa using z)]
      exact List.rel_append I1 (.cons it .nil)
  · rename_i g
    have g : L2 = [] := by
      have : v.val.length ≤ n.val := by simpa using g
      rw [e2, e3, List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst g
    cases I2
    exact (spec_ok _).2 ⟨by simpa [e1] using I3, by simpa [e1, e2] using I1⟩

end Refine.SeedEngine.Batch.Proof.After
