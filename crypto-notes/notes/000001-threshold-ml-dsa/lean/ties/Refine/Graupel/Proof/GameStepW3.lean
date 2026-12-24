import Refine.Graupel.Proof.GameStepW2
/-! # W3: the machine's response against the model's -/
noncomputable section
namespace Refine.Graupel.GameStepW3
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset
  Function
open Refine.Graupel Refine.Graupel.Deployment Refine.Graupel.GameStepWBase Refine.Graupel.GameStepWModel
  Refine.Graupel.GameStepW2

variable {D : Deployment} (O : Table')

theorem w3 (h : Parties) {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (w : Record) (i : Party) (hw : w.run i = ph)
    (hd : w.ready i = rd) (t : Task) (rid : Digest) (I : Finset Attempt) (hph : ph r = .told t rid I) (y : Bytes)
    (hy : y.length + 321 ≤ Usize.max) (seed : Seed) :
    After O p w i r started ph (.inr (decode (ph r) y)) (D.step (D.X O) r (.inr (some y)) seed m)
      (D.modelStep O s r (.inr (decode (ph r) y)) seed) := by
  have hi := hi_of O hr r (by simp [hph])
  have hheld := hr.runs r hi
  rw [hph] at hheld
  obtain ⟨st, hm⟩ : ∃ st, m.run r = .told st := by
    cases e : m.run r <;> simp_all [HeldRel]
  rw [hm] at hheld
  obtain ⟨view, live, hsr, hI, hid, htold⟩ := hheld
  let C := D.setting O p hr.dealt hi
  have hs : s.secrets = C.p := hr.secrets
  obtain ⟨v, hv, hvv⟩ := vector_some y hy
  have hclaim := (h C s r hs).2.2.2.2.2.2.1 st v.deref t rid view live hsr htold
  have hbytes : bytes v.deref.val = y := by simp [alloc.vec.Vec.deref, hvv]
  obtain ⟨view', bodies, kept, hb⟩ : ∃ view' bodies kept, s.batch rid = some (.ready t view' bodies kept) := by
    rw [hsr] at htold
    cases e : s.batch rid with
    | none => simp [e, Setting.Told] at htold
    | some b => cases b with
      | ready t' view' bodies' kept =>
        rw [e] at htold
        exact ⟨view', bodies', kept, by rw [htold.1]⟩
      | _ => simp [e, Setting.Told] at htold
  have hal : s.Alive rid := ⟨_, _, _, _, hb⟩
  have hmem : ∀ a, (live a).isSome ↔ a ∈ I := fun a => by simp [← hI, support]
  have hcode : D.step (D.X O) r (.inr (some y)) seed m =
      after (@party.StatisticShared.respond (D.X O) _ _ _ D.I st (D.load p.table) v.deref)
        (fun y => ((some (bytes y.2.val), []),
          { m with run := update m.run r .idle, batch := update m.batch (dig y.1.id) (some (some y.1)) }))
        ((none, []), { m with run := update m.run r .idle }) := by
    simp only [Deployment.step, hm, hv, hr.table]
  obtain ⟨o, ho⟩ : ∃ o, decode (ph r) y = .values o ∧ (On (· ∈ I) o ∧ y = valuesBytes o ∨
      (∀ o, ¬ (On (· ∈ I) o ∧ y = valuesBytes o)) ∧ o = fun _ => if I = ∅ then some 0 else none) := by
    refine ⟨_, by rw [hph]; rfl, ?_⟩
    unfold Deployment.choose
    split
    · rename_i hex; exact .inl hex.choose_spec
    · rename_i hex; exact .inr ⟨fun o ho => hex ⟨o, ho⟩, rfl⟩
  have hmodel : D.modelStep O s r (.inr (decode (ph r) y)) seed =
      (((C.step s r (.values o)).1, notes (C.step s r (.values o)).1), (C.step s r (.values o)).2) := by
    rw [ho.1]
    simp only [modelStep, input, hr.secrets]
    rw [value_step_seed O D.F p.keys seed s r _ (by simp)]
    rfl
  have hshape := step_values O D.F p.keys 0 s r t rid view live o hsr hal
  rcases ho.2 with ⟨hon, hyo⟩ | ⟨hno, rfl⟩
  · obtain ⟨out, hout, b, msg, rfl, hrep, hbid, hready⟩ := (spec_equiv_exists _ _).1
      (hclaim.1 o (fun k => (hon k).trans (hmem k).symm) (hbytes.trans hyo))
    rw [hcode.trans (after_ok hout)]
    rcases hshape with e | ⟨-, ys, e⟩
    · change C.step s r (.values o) = _ at e
      rw [e] at hrep; simp [reply] at hrep
    · change C.step s r (.values o) = _ at e
      rw [hmodel]
      rw [e] at hrep hready ⊢
      refine ⟨by simp only [hph, Phase.signers, hrep, notes], ?_⟩
      have : w.next i r (.inr (decode (ph r) y)) (.responseShares ys) =
          { w with run := update w.run i (update (w.run i) r .idle),
                   ready := update w.ready i (update (w.ready i) rid (some t)) } := by
        simp only [Record.next, hw, hph]
      simp only [this, update_self, hw, hd, hbid]
      exact rel_back O hr r hi rid (by simp [hph, Phase.holds]) b hbid t view' bodies kept hb hready
  · obtain ⟨out, hout, rfl⟩ := (spec_equiv_exists _ _).1 (hclaim.2 fun o' ho' e =>
      hno o' ⟨fun k => (ho' k).trans (hmem k), hbytes.symm.trans e⟩)
    rw [hcode.trans (after_err hout)]
    rcases hshape with e | ⟨hon, -⟩
    · change C.step s r (.values _) = _ at e
      rw [hmodel, e]
      refine ⟨rfl, ?_⟩
      have : w.next i r (.inr (decode (ph r) y)) .dropped = { w with run := update w.run i (update (w.run i) r .idle) } := by
        simp only [Record.next, hw, hph]
      simp only [this, update_self, hw, hd]
      exact rel_drop O hr r rid (by simp [hph, Phase.holds])
    · by_cases hI0 : I = ∅
      · have := (hmem 0).1 ((hon 0).1 (by simp [hI0]))
        simp [hI0] at this
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hI0
        have := (hon a).2 ((hmem a).2 ha)
        simp [hI0] at this
end Refine.Graupel.GameStepW3
