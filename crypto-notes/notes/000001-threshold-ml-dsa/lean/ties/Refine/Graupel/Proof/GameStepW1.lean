import Refine.Graupel.Proof.GameStepW2
/-! # W1: the machine's opening of w against the model's -/
noncomputable section
namespace Refine.Graupel.GameStepW1
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset
  Function
open Refine.Graupel Refine.Graupel.Deployment Refine.Graupel.GameStepWBase Refine.Graupel.GameStepWModel
  Refine.Graupel.GameStepW2

variable {D : Deployment} (O : Table') {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase}
  {rd : Digest → Option Task} {started : ℕ → Prop}

theorem refused (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (w : Record) (i : Party) (hw : w.run i = ph)
    (hd : w.ready i = rd) (x' : Command types ⊕ Input) : After O p w i r started ph x' ((none, []), m) ((.refused, []), s) := by
  refine ⟨rfl, ?_⟩
  have : w.next i r x' .refused = w := by simp only [Record.next]
  simp only [this, hw, hd]
  exact rel_same O hr r

theorem vector_bytes (y : Bytes) (hy : y.length + 321 ≤ Usize.max) : ∃ v, vector y = some v ∧ bytes v.val = y := by
  obtain ⟨v, hv, e⟩ := vector_some y hy
  exact ⟨v, hv, by simp [e]⟩
theorem vector_le {y : Bytes} {v : alloc.vec.Vec U8} (h : vector y = some v) : y.length + 321 ≤ Usize.max := by
  by_contra k; simp [vector, k] at h

/-- The call of open_w on a batch that no run holds. -/
theorem opens (h : Parties) (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (w : Record) (i : Party) (hw : w.run i = ph)
    (hd : w.ready i = rd) (hm : s.run r = .idle) (hph : ph r = .idle) (rid : Digest) (b : party.Batch D.Eng D.Blk D.Att)
    (hb : m.batch rid = some (some b)) (S : Finset Party) (I : Finset Attempt) (v : alloc.vec.Vec U8) (a : party.Approval)
    (hv : bytes v.val = requestBytes rid I) (hk : dig a.key = p.handle) (hS : bytes a.signers.val = numbers S)
    (hl : a.formatted.length + 64 ≤ Usize.max)
    (hkf : (bytes a.formatted.val).head? = some 255 → bytes a.formatted.val = D.file p.table) (seed : Seed) :
    let x' : Command types ⊕ Input := .inl (.sign ⟨⟨p.table.pk, committee p.T p.N⟩, S,
      bytes a.formatted.val, .inr (rid, I)⟩)
    After O p w i r started ph x' (after (@party.Batch.open_w (D.X O) _ _ _ D.I b v.deref a)
      (fun y => ((some (bytes y.2.val), [.release (dig y.1.view)]),
        { m with run := update m.run r (.requested y.1), batch := update m.batch rid (some none) })) ((none, []), m))
      (D.modelStep O s r x' seed) := by
  intro x'
  obtain ⟨hi, t, view, bodies, kept, hrd, rfl, hsb, hready⟩ := hr.ready rid b hb
  let C := D.setting O p hr.dealt hi
  have hs : s.secrets = C.p := hr.secrets
  let x : Input := .sign S (dig b.id) I (bytes a.formatted.val)
  have hmodel : D.modelStep O s r x' seed = (((C.step s r x).1, notes (C.step s r x).1), (C.step s r x).2) := by
    simp only [modelStep, input, hr.secrets, x', if_true]
    rw [value_step_seed O D.F p.keys seed s r _ (by simp)]
    rfl
  have hshape := step_sign O D.F p.keys 0 s r t (dig b.id) view bodies kept S I
    (bytes a.formatted.val) hm hsb
  obtain ⟨out, hout, hpost⟩ := (spec_equiv_exists _ _).1 (((h C s r hs).2.2.2.2.1 b v.deref a t view bodies kept hm hsb
    hready hl).1 S I ⟨by simpa [alloc.vec.Vec.deref] using hv, hk, hS, hkf⟩)
  rw [hmodel]
  rcases out with ⟨st, msg⟩ | k
  · refine (after_ok hout).symm ▸ ?_
    obtain ⟨hrep, hid, hreq⟩ := hpost
    rcases hshape with e | ⟨hI, view', μ, masked, gates, e⟩
    · change C.step s r x = _ at e
      rw [e] at hrep; simp [reply] at hrep
    · change C.step s r x = _ at e
      rw [e] at hrep hreq ⊢
      have hreq' : C.Requested st (.opened t (dig b.id) view' μ bodies fun a => if a ∈ I then kept a else none)
          (some (.ready t view bodies fun a => if a ∈ I then none else kept a)) := by
        simp only [State.put, State.store, update_self] at hreq
        exact hreq
      have hview : dig st.view = view' := by
        obtain ⟨-, -, string, -, -, e', -⟩ := hreq'
        exact e'
      refine ⟨by simp only [hph, Phase.signers, hrep, notes, hview], ?_⟩
      have : w.next i r x' (.openers view' masked gates) =
          { w with run := update w.run i (update (w.run i) r (.requested t (dig b.id) I)),
                   ready := update w.ready i (update (w.ready i) (dig b.id) none) } := by
        simp only [Record.next, hw, hph, hd, hrd, x', Option.elim]
      simp only [this, update_self, hw, hd]
      refine rel_take O hr r hi _ hph b hb st _ _ t I ⟨view', μ, bodies, _, rfl, ?_, by rw [hid], ?_⟩
      · ext a; by_cases ha : a ∈ I <;> simp [support, ha, hI]
      · rw [update_self]; exact hreq'
  · refine (after_err hout).symm ▸ ?_
    rcases hshape with e | ⟨-, view', μ, masked, gates, e⟩
    · change C.step s r x = _ at e
      rw [e]; exact refused O hr r w i hw hd x'
    · change C.step s r x = _ at e
      have := hpost.1; rw [e] at this; cases this

/-- **W1.** -/
theorem w1 (h : Parties) (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (w : Record) (i : Party) (hw : w.run i = ph)
    (hd : w.ready i = rd) (hn : ¬ started r) (q : Request types) (seed : Seed) (hfile : w.file = D.file p.table) :
    let x' : Command types ⊕ Input := .inl (if Passes w i (.sign q) then .sign q else .other (.inr (0, ∅)))
    After O p w i r started ph x' (D.step (D.X O) r (.inl (.sign q)) seed m) (D.modelStep O s r x' seed) := by
  intro x'
  obtain ⟨hm, hs, hph⟩ := hr.fresh r hn
  have big := Rust.usize_big
  obtain ⟨hh, S, msg, t | ⟨rid, I⟩⟩ := q
  · have e1 : D.step (D.X O) r (.inl (.sign ⟨hh, S, msg, .inl t⟩)) seed m = ((none, []), m) := by
      simp only [Deployment.step, hm]
    have e2 : D.modelStep O s r x' seed = ((.refused, []), s) := by
      have hx : x' = .inl (.sign ⟨hh, S, msg, .inl t⟩) := congrArg Sum.inl (if_pos trivial)
      simp only [hx, modelStep, input]
    rw [e1, e2]; exact refused O hr r w i hw hd x'
  by_cases hP : Passes w i (.sign ⟨hh, S, msg, .inr (rid, I)⟩)
  · have hx : x' = .inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩) := by simp only [x', hP, if_true]
    obtain ⟨hrd, hl, hkm⟩ := hP
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hrd
    obtain ⟨b, hb⟩ := hr.task rid t (hd ▸ ht)
    have hI : #I ≤ 56 := by simpa using I.card_le_univ
    have hS : #S ≤ 128 := by simpa using S.card_le_univ
    obtain ⟨v, hv, hv'⟩ := vector_bytes (requestBytes rid I) (by simp [requestBytes, attemptBytes_length]; omega)
    obtain ⟨sv, hsv, hsv'⟩ := vector_bytes (numbers S) (by rw [numbers_length]; omega)
    obtain ⟨fv, hfv, hfv'⟩ := vector_bytes msg hl
    have hcom : committee D.T D.N = committee p.T p.N := by rw [hr.dealt.T, hr.dealt.N]
    by_cases hk : hh = ⟨p.table.pk, committee p.T p.N⟩
    · subst hk
      have e1 : D.step (D.X O) r (.inl (.sign ⟨⟨p.table.pk, committee p.T p.N⟩, S, msg, .inr (rid, I)⟩))
          seed m = after (@party.Batch.open_w (D.X O) _ _ _ D.I b v.deref ⟨arr 64#usize m.handle, sv, fv⟩)
          (fun y => ((some (bytes y.2.val), [.release (dig y.1.view)]),
            { m with run := update m.run r (.requested y.1), batch := update m.batch rid (some none) })) ((none, []), m) := by
        simp only [Deployment.step, hm, hb, hv, hsv, hfv, hr.table, hcom, if_true]
      rw [e1, hx, ← hfv']
      exact opens O h hr r w i hw hd hs hph rid b hb S I v ⟨arr 64#usize m.handle, sv, fv⟩ hv'
        ((fixed_arr 64#usize _).trans hr.handle) hsv' (by show fv.val.length + 64 ≤ Usize.max; rw [← hfv', bytes_length] at hl; omega)
        (by show (bytes fv.val).head? = some 255 → bytes fv.val = D.file p.table; rw [hfv', ← hfile]; exact hkm) seed
    · have e1 : D.step (D.X O) r (.inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩)) seed m = ((none, []), m) := by
        simp only [Deployment.step, hm, hb, hv, hsv, hfv, hr.table, hcom, hk, if_false]
      have e2 : D.modelStep O s r x' seed = ((.refused, []), s) := by
        simp only [hx, modelStep, input, hr.secrets, hk, if_false]
      rw [e1, e2]; exact refused O hr r w i hw hd x'
  · have e1 : D.step (D.X O) r (.inl (.sign ⟨hh, S, msg, .inr (rid, I)⟩)) seed m = ((none, []), m) := by
      simp only [Deployment.step, hm]
      split
      · rename_i b v sv fv hb hv hsv hfv
        obtain ⟨hi, t, view, bodies, kept, ht, rfl, hsb, hready⟩ := hr.ready rid b hb
        have hkm : ¬ (msg.head? = some 255 → msg = w.file) := fun k => hP ⟨by simp [hd, ht], vector_le hfv, k⟩
        split
        · rename_i hcond
          let C := D.setting O p hr.dealt hi
          have hs' : s.secrets = C.p := hr.secrets
          have hfv' : bytes fv.val = msg := by
            obtain ⟨fv', e, e'⟩ := vector_bytes msg (vector_le hfv); rw [hfv] at e; cases e; exact e'
          have hnf : ∀ S' I', ¬ ((bytes v.deref.val = requestBytes (dig b.id) I' ∧ dig (⟨arr 64#usize m.handle, sv, fv⟩ : party.Approval).key = C.p.handle ∧
              bytes sv.val = numbers S' ∧ ((bytes fv.val).head? = some 255 → bytes fv.val = C.file))) := by
            rintro S' I' ⟨-, -, -, k⟩
            exact hkm (by rw [hfile]; rw [hfv'] at k; exact k)
          have := ((h C s r hs' ).2.2.2.2.1 b v.deref ⟨arr 64#usize m.handle, sv, fv⟩ t view bodies kept hs hsb hready
            (by show fv.val.length + 64 ≤ Usize.max; have := vector_le hfv; rw [← hfv', bytes_length] at this; omega)).2 hnf
          obtain ⟨out, hout, hpost⟩ := (spec_equiv_exists _ _).1 this
          rw [hpost] at hout
          simp only [after]
          rw [dif_neg]
          rintro ⟨y, hy⟩
          have := (Result.ok.injEq ..).mp (hy.symm.trans hout)
          cases this
        · rfl
      · rfl
    have e2 : D.modelStep O s r x' seed = ((.refused, []), s) := by simp only [x', hP, if_false, modelStep, input]
    rw [e1, e2]; exact refused O hr r w i hw hd x'
end Refine.Graupel.GameStepW1
