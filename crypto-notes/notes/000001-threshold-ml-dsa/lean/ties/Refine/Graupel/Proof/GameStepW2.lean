import Refine.Graupel.Proof.GameStepWBase
import Refine.Graupel.Proof.GameStepWModel
import Refine.Graupel.Proof.Lists
/-! # W2: the machine's share of v against the model's -/
noncomputable section
namespace Refine.Graupel.GameStepW2
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset
  Function
open Refine.Graupel Refine.Graupel.Deployment Refine.Graupel.GameStepWBase Refine.Graupel.GameStepWModel

variable {D : Deployment} (O : Table')

/-- The relation after a step, as step_forward states it. -/
def After (p : Secrets) (w : Record) (i : Party) (r : ℕ) (started : ℕ → Prop) (ph : ℕ → Phase) (x' : Command types ⊕ Input)
    (a : D.Outcome) (b : (Output × List (Note types)) × State D.E) : Prop :=
  a.1 = (reply (ph r).signers b.1.1, b.1.2) ∧
    let w' := w.next i r x' b.1.1
    D.PartyRel O p a.2 b.2 (w'.run i) (w'.ready i) (update started r True)

theorem hi_of {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (hph : ph r ≠ .idle) : p.id.val < D.N := by
  by_contra h; exact hph ((hr.outside (not_lt.1 h)).1 r).2

/-- **W2.** -/
theorem w2 (h : Parties) {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (w : Record) (i : Party) (hw : w.run i = ph)
    (hd : w.ready i = rd) (t : Task) (rid : Digest) (I : Finset Attempt) (hph : ph r = .requested t rid I) (y : Bytes)
    (hy : y.length + 321 ≤ Usize.max) (seed : Seed) :
    After O p w i r started ph (.inr (decode (ph r) y)) (D.step (D.X O) r (.inr (some y)) seed m)
      (D.modelStep O s r (.inr (decode (ph r) y)) seed) := by
  have hi := hi_of O hr r (by simp [hph])
  have hheld := hr.runs r hi
  rw [hph] at hheld
  obtain ⟨st, hm⟩ : ∃ st, m.run r = .requested st := by
    cases e : m.run r <;> simp_all [HeldRel]
  rw [hm] at hheld
  obtain ⟨view, μ, bodies, taken, hsr, hI, hid, hreq⟩ := hheld
  let C := D.setting O p hr.dealt hi
  have hs : s.secrets = C.p := hr.secrets
  have hclaim := (h C s r hs).2.2.2.2.2.1 st
  obtain ⟨v, hv, hvv⟩ := vector_some y hy
  have hbytes : bytes v.deref.val = y := by simp [alloc.vec.Vec.deref, hvv]
  have hal : s.Alive rid := by
    rw [hsr] at hreq
    cases e : s.batch rid with
    | none => simp [e, Setting.Requested] at hreq
    | some b => cases b with
      | ready t' view' bodies' kept => exact ⟨t', view', bodies', kept, e⟩
      | _ => simp [e, Setting.Requested] at hreq
  have hne : I.Nonempty ∧ t.signers.Nonempty := by
    obtain ⟨t', view', bodies', kept, e⟩ := hal
    rw [hsr, e] at hreq
    obtain ⟨-, -, string, hb, -, -, -, hn, -⟩ := hreq
    exact ⟨hI ▸ hn, ⟨_, hb.1.2.1⟩⟩
  have hmem : ∀ a, (taken a).isSome ↔ a ∈ I := fun a => by simp [← hI, support]
  have hcode : D.step (D.X O) r (.inr (some y)) seed m =
      after (@party.WOpened.share_statistic (D.X O) _ _ _ D.I st (D.load p.table) v.deref)
        (fun y => ((some (bytes y.2.val), []), { m with run := update m.run r (.told y.1) }))
        ((none, []), { m with run := update m.run r .idle }) := by
    simp only [Deployment.step, hm, hv, hr.table]
  obtain ⟨o, ho⟩ : ∃ o, decode (ph r) y = .openers o ∧
      ((∀ a, On (fun j => j ∈ t.signers ∧ a ∈ I) (o a)) ∧ y = byParty o ∨
        (∀ o, ¬ ((∀ a, On (fun j => j ∈ t.signers ∧ a ∈ I) (o a)) ∧ y = byParty o)) ∧ o = fun _ _ => none) := by
    refine ⟨_, by rw [hph]; rfl, ?_⟩
    unfold Deployment.choose
    split
    · rename_i hex; exact .inl hex.choose_spec
    · rename_i hex; exact .inr ⟨fun o ho => hex ⟨o, ho⟩, rfl⟩
  have hmodel : D.modelStep O s r (.inr (decode (ph r) y)) seed =
      (((C.step s r (.openers o)).1, notes (C.step s r (.openers o)).1), (C.step s r (.openers o)).2) := by
    rw [ho.1]
    simp only [modelStep, input, hr.secrets]
    rw [value_step_seed O D.F p.keys seed s r _ (by simp)]
    rfl
  have hshape := step_openers O D.F p.keys 0 s r t rid view μ bodies taken o hsr hal
  have hdrop : (C.step s r (.openers o)) = (.dropped, (s.put r .idle).store rid .dropped) →
      After O p w i r started ph (.inr (decode (ph r) y)) ((none, []), { m with run := update m.run r .idle })
        (D.modelStep O s r (.inr (decode (ph r) y)) seed) := fun e => by
    rw [hmodel, e]
    refine ⟨rfl, ?_⟩
    have : w.next i r (.inr (decode (ph r) y)) .dropped = { w with run := update w.run i (update (w.run i) r .idle) } := by
      simp only [Record.next, hw, hph]
    simp only [this, update_self, hw, hd]
    exact rel_drop O hr r rid (by simp [hph, Phase.holds])
  rcases ho.2 with ⟨hon, hyo⟩ | ⟨hno, rfl⟩
  · obtain ⟨out, hout, hpost⟩ := (spec_equiv_exists _ _).1
      ((hclaim v.deref t rid view μ bodies taken hsr hreq).1 o (fun a k => (hon a k).trans (and_congr_right fun _ => (hmem a).symm)) (hbytes.trans hyo))
    rcases out with ⟨st', msg⟩ | k
    · rw [hcode.trans (after_ok hout)]
      obtain ⟨hrep, htold⟩ := hpost
      rcases hshape with e | ⟨-, view', live, ys, e, hsup⟩
      · change C.step s r (.openers o) = _ at e
        rw [e] at hrep; simp [reply] at hrep
      · change C.step s r (.openers o) = _ at e
        rw [hmodel]
        rw [e] at hrep htold ⊢
        refine ⟨by simp only [hph, Phase.signers, hrep, notes], ?_⟩
        have : w.next i r (.inr (decode (ph r) y)) (.valueShares ys) =
            { w with run := update w.run i (update (w.run i) r (.told t rid (support ys))) } := by
          simp only [Record.next, hw, hph]
        simp only [this, update_self, hw, hd]
        have hrun : (s.put r (.told t rid view' live)).run r = .told t rid view' live := update_self ..
        rw [hrun] at htold
        refine rel_run O hr r hi (.told st') _ _ ⟨view', live, rfl, hsup.symm, ?_, htold⟩
          (by simp [hph, Phase.holds]) (by simp [hph, Phase.session])
        obtain ⟨t', view'', bodies', kept, e'⟩ := hal
        change C.Told st' _ (s.batch rid) at htold
        rw [e'] at htold
        obtain ⟨-, string, -, hid', -⟩ := htold
        exact hid'
    · rw [hcode.trans (after_err hout)]
      rcases hshape with e | ⟨-, view', live, ys, e, -⟩
      · exact hdrop e
      · change C.step s r (.openers o) = _ at e
        have := hpost.1; rw [e] at this; cases this
  · have hlen : v.deref.length ≠ 48 * #(support taken) * #t.signers := fun e => by
      obtain ⟨o, h1, h2⟩ := exists_byParty (m := 48) I t.signers y (by rw [← hbytes, bytes_length, ← hI]; exact e)
      exact hno o ⟨h1, h2.symm⟩
    obtain ⟨out, hout, rfl⟩ := (spec_equiv_exists _ _).1 ((hclaim v.deref t rid view μ bodies taken hsr hreq).2 hlen)
    rw [hcode.trans (after_err hout)]
    rcases hshape with e | ⟨hon, -⟩
    · exact hdrop e
    · obtain ⟨⟨a, ha⟩, j, hj⟩ := hne
      have := (hon a j).2 ⟨hj, (hmem a).2 ha⟩
      simp at this
end Refine.Graupel.GameStepW2
