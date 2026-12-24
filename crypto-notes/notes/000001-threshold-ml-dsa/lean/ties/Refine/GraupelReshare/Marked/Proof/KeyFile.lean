import Refine.GraupelReshare.Marked.Proof.Dress
/-! # W1 on a key file, at a machine n that is m but for its key files -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Deployment (vector)
namespace Field
open Refine.Graupel.Deployment Refine.Graupel.GameStepWBase Refine.Graupel.GameStepWModel Refine.Graupel.GameStepW2 Refine.Graupel.GameStepW1
variable {G : Refine.Graupel.Deployment} {O : Table'} {p : Secrets} {m : G.Machine} {s : State G.E} {ph : ℕ → Phase}
  {rd : Digest → Option _root_.Graupel.Task} {started : ℕ → Prop} (hP : Parties) (hr : G.PartyRel O p m s ph rd started) {r : ℕ} (hn : ¬ started r)
  {n : G.Machine} (same : m = dress (alloc.vec.Vec.new U8) m.share n) {fr fb} (files : Files n fr fb) (seed : Seed) (h : Threshold.Holding _root_.Graupel.types) (S : Finset Party)
  (msg : Bytes) (rid : Digest) (I : Finset Attempt)
include hP hr hn same files
omit hP files in
theorem run_idle : n.run r = .idle := by
  have : held _ (n.run r) = _ := (congrArg (·.run r) same).symm.trans (hr.fresh r hn).1
  cases e : n.run r <;> rw [e] at this <;> first | rfl | cases this
/-- Another M' that starts with 255 is refused. -/
theorem refuses (head : msg.head? = some 255) (ne : (rd rid).isSome → msg.length + 321 ≤ Usize.max → msg ≠ fb rid) :
    G.step (G.X O) r (.inl (.sign ⟨h, S, msg, .inr (rid, I)⟩)) seed n = ((none, []), n) := by
  obtain ⟨hm, hs, -⟩ := hr.fresh r hn
  have here := run_idle hr hn same
  simp only [Refine.Graupel.Deployment.step, here]
  split
  swap; · rfl
  rename_i b x sv fv hb hx hsv hfv
  split
  swap; · rfl
  obtain ⟨hi, t, view, bodies, kept, ht, rfl, hsb, hready⟩ := hr.ready rid (batch (alloc.vec.Vec.new U8) b)
    ((congrArg (·.batch rid) same).trans (congrArg (Option.map (Option.map _)) hb))
  let v := b.signer.key_file
  have hfv' : bytes fv.val = msg := by obtain ⟨fv', e, e'⟩ := vector_bytes msg (vector_le hfv); rw [hfv] at e; cases e; exact e'
  obtain ⟨out, hout, hpost⟩ := spec_imp_exists (((hP { G.setting O p hr.dealt hi with file := bytes v.val } s r hr.secrets).2.2.2.2.1
    b x.deref ⟨arr 64#usize n.handle, sv, fv⟩ t view bodies kept hs hsb (ready (C := G.setting O p hr.dealt hi) v rfl hready :)
    (by show fv.val.length + 64 ≤ Usize.max; have := vector_le hfv; rw [← hfv', bytes_length] at this; omega)).2
    fun _ _ ⟨_, _, _, k⟩ => ne (by simp [ht]) (vector_le hfv) (hfv' ▸ (k (hfv'.symm ▸ head)).trans (files.2 _ b hb).2))
  exact after_err (hpost ▸ hout)
/-- The machine's own key file is signed as the model signs any message. -/
theorem signs (w : Record) (i : Party) (hw : w.run i = ph) (hd : w.ready i = rd) (plain : G.file p.table = [])
    (free : (rd rid).isSome) (hl : msg.length + 321 ≤ Usize.max) (own : msg = fb rid) :
    let x : Command _root_.Graupel.types := .sign ⟨h, S, msg, .inr (rid, I)⟩
    let y := G.step (G.X O) r (.inl x) seed n
    After O p w i r started ph (.inl x) (Prod.map id (dress (alloc.vec.Vec.new U8) m.share) y) (G.modelStep O s r (.inl x) seed) := by
  intro x y
  obtain ⟨hm, hs, hph⟩ := hr.fresh r hn
  have here := run_idle hr hn same
  have big := Rust.usize_big
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 free
  obtain ⟨b, hb⟩ := hr.task rid t ht
  obtain ⟨b', hb', rfl⟩ : ∃ b', n.batch rid = some (some b') ∧ b = batch (alloc.vec.Vec.new U8) b' := by
    have := (congrArg (·.batch rid) same).symm.trans hb
    simp only [dress, comp, Option.map_eq_some_iff] at this
    obtain ⟨_, a, b', rfl, c⟩ := this
    exact ⟨b', a, c.symm⟩
  let v := b'.signer.key_file
  replace own := own.trans (files.2 _ b' hb').2.symm
  have hI : #I ≤ 56 := by simpa using I.card_le_univ
  have hS : #S ≤ 128 := by simpa using S.card_le_univ
  obtain ⟨u, hu, hu'⟩ := vector_bytes (requestBytes rid I) (by simp [requestBytes, attemptBytes_length]; omega)
  obtain ⟨sv, hsv, hsv'⟩ := vector_bytes (numbers S) (by rw [numbers_length]; omega)
  obtain ⟨fv, hfv, hfv'⟩ := vector_bytes msg hl
  have hcom : _root_.Graupel.committee G.T G.N = _root_.Graupel.committee p.T p.N := by rw [hr.dealt.T, hr.dealt.N]
  have back := same.symm
  have table : n.table = p.table := (congrArg (·.table) same).symm.trans hr.table
  have handle : n.handle = p.handle := (congrArg (·.handle) same).symm.trans hr.handle
  by_cases hk : h = ⟨p.table.pk, _root_.Graupel.committee p.T p.N⟩
  swap
  · have e1 : y = ((none, []), n) := by
      simp only [y, x, Refine.Graupel.Deployment.step, here, hb', hu, hsv, hfv, table, hcom, hk, if_false]
    have e2 : G.modelStep O s r (.inl x) seed = ((.refused, []), s) := by simp only [x, modelStep, input, hr.secrets, hk, if_false]
    rw [e1, e2, Prod.map, back]
    exact refused O hr r w i hw hd _
  subst hk
  have e1 : y = Refine.Graupel.Deployment.after (@graupel.party.Batch.open_w (G.X O) _ _ _ G.I b' u.deref ⟨arr 64#usize n.handle, sv, fv⟩)
      (fun z => ((some (bytes z.2.val), [.release (dig z.1.view)]), { n with
        run := update n.run r (.requested z.1), batch := update n.batch rid (some none) }))
      ((none, []), n) := by
    simp only [y, x, Refine.Graupel.Deployment.step, here, hb', hu, hsv, hfv, table, hcom, if_true]
  obtain ⟨hi, t', view, bodies, kept, hrd, rfl, hsb, hready⟩ := hr.ready rid _ hb
  obtain rfl : t' = t := Option.some.inj (hrd.symm.trans ht)
  let C := G.setting O p hr.dealt hi
  let z : Input := .sign S (dig b'.id) I (bytes fv.val)
  have hmodel : G.modelStep O s r (.inl x) seed = (((C.step s r z).1, _root_.Graupel.notes (C.step s r z).1), (C.step s r z).2) := by
    simp only [modelStep, input, hr.secrets, x, if_true, ← hfv']
    rw [value_step_seed O G.F p.keys seed s r _ (by simp)]
    rfl
  have hshape := GameStepWModel.step_sign O G.F p.keys 0 s r t' (dig b'.id) view bodies kept S I (bytes fv.val) hs hsb
  obtain ⟨out, hout, hpost⟩ := spec_imp_exists (((hP { C with file := bytes v.val } s r hr.secrets).2.2.2.2.1 b' u.deref
    ⟨arr 64#usize n.handle, sv, fv⟩ t' view bodies kept hs hsb (ready (C := C) v rfl hready :)
    (by show fv.val.length + 64 ≤ Usize.max; rw [← hfv', bytes_length] at hl; omega)).1 S I
    ⟨(congrArg bytes (Rust.deref_val u)).trans hu', (fixed_arr 64#usize _).trans handle, hsv', fun _ => hfv'.trans own⟩)
  rw [hmodel, e1]
  rcases out with ⟨st, said⟩ | k
  · refine (after_ok hout).symm ▸ ?_
    obtain ⟨hrep, hid, hreq⟩ := hpost
    change reply 0 (C.step s r z).1 = _ at hrep
    change Setting.Requested _ st ((C.step s r z).2.run r) ((C.step s r z).2.batch (dig b'.id)) at hreq
    rcases hshape with e | ⟨hI, view', μ, masked, gates, e⟩ <;> change C.step s r z = _ at e
    · rw [e] at hrep; simp [reply] at hrep
    rw [e] at hrep hreq ⊢
    simp only [State.put, State.store, update_self] at hreq
    have hview : dig st.view = view' := by obtain ⟨-, -, string, -, -, e', -⟩ := hreq; exact e'
    refine ⟨by simp only [hph, Phase.signers, hrep, _root_.Graupel.notes, hview, Prod.map, id], ?_⟩
    · have : w.next i r (.inl x) (.openers view' masked gates) = { w with
          run := update w.run i (update (w.run i) r (.requested t' (dig b'.id) I)),
          ready := update w.ready i (update (w.ready i) (dig b'.id) none) } := by
        simp only [Record.next, hw, hph, hd, hrd, x, Option.elim]
        rfl
      simp only [this, update_self, hw, hd]
      have e' : dress (alloc.vec.Vec.new U8) m.share { n with
          run := update n.run r (.requested st), batch := update n.batch (dig b'.id) (some none) } =
          { m with run := update m.run r (.requested (requested (alloc.vec.Vec.new U8) st)), batch := update m.batch (dig b'.id) (some none) } := by
        unfold dress at back ⊢
        simp only [comp_update, show held _ ∘ n.run = m.run from congrArg (·.run) back,
          show Option.map _ ∘ n.batch = m.batch from congrArg (·.batch) back, table, handle, hr.table, hr.handle]
        rfl
      simp only [Prod.map]
      erw [e']
      refine rel_take O hr r hi _ hph _ hb _ _ _ t' I ⟨view', μ, bodies, _, rfl, ?_, congrArg dig hid, ?_⟩
      · ext a; by_cases ha : a ∈ I <;> simp [Refine.Graupel.support, ha, hI]
      · rw [update_self]; exact asked (alloc.vec.Vec.new U8) (f := G.file p.table) plain.symm hreq
  · refine (after_err hout).symm ▸ ?_
    rw [Prod.map, back]
    rcases hshape with e | ⟨-, view', μ, masked, gates, e⟩ <;> change C.step s r z = _ at e
    · rw [e]; exact refused O hr r w i hw hd _
    · have : (C.step s r z).1 = _ := hpost.1
      rw [e] at this; cases this
end Field
end Refine.GraupelReshare
