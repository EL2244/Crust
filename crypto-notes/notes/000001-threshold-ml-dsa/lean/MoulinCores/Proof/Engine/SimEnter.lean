import MoulinCores.Proof.Engine.SimEnterFinal

/-! # The two sides agree on entries -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over
namespace Enter
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {f : (F.setting C C').Func} {j : p.Party} {m n : ℕ} {rid : F.Dg} {B B' : (F.setting C C').Record} {o : F.Order}
  {T : Tab (ZV F C C')} {s : F.Home C C'} {c : F.Copy C C'} {W : Desk F.rings} {V : Vault p} {y : Name → p.Party → Vec 5 Fq}
  {r : MoulinCores.Request p}

namespace Scene
variable (H : Scene N X key s f c W V y T j m n rid B o r) (h' : Step c.func j m rid o.sends B' o) (Q : RecRel B B')
include H h' Q
/-- An entry that sends terms. -/
theorem agree (lc : LawCores) (vt : ValuesTerms) (ev : EnterValues) (ew : EnterWire) (e offset) :
    Coupled (Next₂ N X key) 1 0 (law (lateLeft N X key (.engine (.enter j m e offset)) (s, f)) T)
      (law (served N key (lateMove N X) (.engine (.enter j m e offset)) (c, W, V, y)) T) := by
  obtain ⟨pr, cr, sz, le, jn, jc, ng, hq⟩ := H.shape
  have nx : Next f j m (rid, B, o) := next_iff.2 ⟨H.step, H.program, H.signer⟩
  have nx' : Next c.func j m (rid, B', o) := next_iff.2 ⟨h', H.program, H.signer⟩
  have ex : ∃ z, Next f j m z := ⟨_, nx⟩
  have ex' : ∃ z, Next c.func j m z := ⟨_, nx'⟩
  have num : s.number o = n := H.rel.names.number H.at'.1
  have num' : c.number o = n := (congrArg (·.number o) H.rel.front).trans num
  have un : Unsent B' o = Unsent B o := by simp only [Unsent, Q.given]
  have left : law (lateLeft N X key (.engine (.enter j m e offset)) (s, f)) T =
      ((hiddenAt f rid (Unsent B o)).bind fun a => ((noiseOf s j o).bind fun ys => (unif F.Values).map (ys, ·)).map (a, ·)).map fun a =>
        (((enterL o key B (under' f B.req.prog rid a.1) j e offset a.2.1 a.2.2).1, { s with
          noise := fun b => if h : b.1 = n ∧ b.2 < F.most then update (s.noise b) j (modq (a.2.1 ⟨b.2, h.2⟩).1) else s.noise b },
          stepTo f rid a.1 (enterL o key B (under' f B.req.prog rid a.1) j e offset a.2.1 a.2.2).2 j m o.sends), T) := by
    simp only [lateLeft, dif_pos ex, next_unique ex.choose_spec nx, atTerms_eq, law_sample_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      comp_def, num]
    refine congrArg _ (funext fun a => congrArg _ (funext fun ys => ?_))
    have g := H.step.guard H.rel.sound
    have := enter_ok (X := X) (f := Func.note { f with hid := update f.hid rid a } rid (withPriv key B j ys)) (j := j) (m := m)
      (B := withPriv key B j ys) H.step.stand (by simp only [Func.note, update_self]) (x := fun a => image key.1.2 (ys a))
      (by simp only [withPriv, update_self]) g e offset
    erw [this]
    simp only [port_map, port_sample, bind_map_left, law_sample_bind, stepTo, Func.note, update_self, update_idem]
    rfl
  have right : law (served N key (lateMove N X) (.engine (.enter j m e offset)) (c, W, V, y)) T =
      ((hiddenAt c.func rid (Unsent B o)).bind fun a => (law (serveWire N key (forEach o (calls (C := C) (C' := C') n j
        (fun i => F.named (o.dealt (C' := C') (under' c.func B.req.prog rid a) i none)) (offsetOf C C' o (under' c.func B.req.prog rid a) offset))) (W, V, y)) T).map
          (a, ·)).map fun q => (((enterR o B' (under' c.func B.req.prog rid q.1) j e q.2.1.1).1,
            { c with func := stepTo c.func rid q.1 (enterR o B' (under' c.func B.req.prog rid q.1) j e q.2.1.1).2 j m o.sends }, q.2.1.2), q.2.2) := by
    simp only [served, lateMove, dif_pos ex', next_unique ex'.choose_spec nx', atTerms_eq, un, serveWire_bind, serveWire_sample, bind_map_left,
      _root_.map_bind, law_sample_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
    refine congrArg _ (funext fun a => ?_)
    rw [← num', copy_enter, ← Q.req, serveWire_map, Functor.map_map, law_map]
  rw [left, right]
  refine Coupled.map (coupled_trans (H.draws h' Q lc ev) (coupled_binds _ fun a _ => Coupled.map (Rel := fun (b : _ × (F.Index → Draw p))
    (q : _ × ((F.Index → Vec 6 Fq) × Wire.State (R := F.rings)) × Tab (ZV F C C')) => b.1 = q.1 ∧ q.2.1.1 = (fun i : F.Index =>
      if i.val < r.size then termOf C key n j r (Unsent B o) (W, V, y) (offsetOf C C' o (under' c.func B.req.prog rid b.1) offset i) i (b.2 i) else 0) ∧
      After C key n j r (Unsent B o) (W, V, y) (offsetOf C C' o (under' c.func B.req.prog rid b.1) offset) b.2 q.2.1.2 ∧ q.2.2 = T)
    ((ew p F C C' N key n j r _ (W, V, y) o _ _ T H.ready sz.symm).mono (fun _ _ h => ⟨rfl, h⟩) le_rfl le_rfl)) ?_)
  rintro ⟨a, ys, u⟩ ⟨a', x⟩ ⟨_, ⟨d, W', V', y'⟩, _⟩ ⟨L, D, hx⟩ ⟨rfl, hd, A, rfl⟩
  exact H.final h' Q vt ev L D hx (fun i hi => (congrFun hd i).trans (if_pos (H.has.1 hi))) A
end Scene
end Enter
open Enter

theorem simEnter (lc : LawCores) (vt : ValuesTerms) (vo : ValuesOut) : SimEnter := by
  intro p F C C' X N key x G hx
  rcases x with _ | _ | _ | _ | _ | _ | _ | z <;> try cases hx
  cases z <;> try cases hx
  rename_i j m e offset
  refine agree_of fun s f c W V y T R => ?_
  by_cases ex : ∃ z, Next f j m z
  · obtain ⟨⟨rid, B, o⟩, nx⟩ := ex
    obtain ⟨h, pr, sg⟩ := next_iff.1 nx
    obtain ⟨B', h', Q⟩ := h.twin R.twin
    have ls : o ∈ s.orders := by_contra fun a => by
      have := R.names.unlisted rid B o h.record h.x a j sg
      have pj := (h.facts R.sound).2.1
      rw [this] at pj; cases pj
    have A := R.names.at R.sound ls h.record h.x
    obtain ⟨r, hr⟩ := R.names.request_at A.1
    exact Scene.agree ⟨G, R, h, pr, sg, A, hr⟩ h' Q lc vt (enterValues vo) enterWire e offset
  have ex' : ¬ ∃ z, Next c.func j m z := fun ⟨⟨rid, B', o⟩, nx⟩ =>
    let ⟨h', a⟩ := next_iff.1 nx; let ⟨B₀, h⟩ := h'.twin' R.twin; ex ⟨(rid, B₀, o), next_iff.2 ⟨h, a⟩⟩
  have left : lateLeft N X key (.engine (.enter j m e offset)) (s, f) =
      (fun r => (r.1, s, r.2)) <$> port (adversary X.matching (.enter j m e offset) (ready f j m)) := by
    simp only [lateLeft, dif_neg ex]; exact left_enter ..
  have right : served N key (lateMove N X) (.engine (.enter j m e offset)) (c, W, V, y) =
      (fun r => (r.1, { c with func := r.2 }, W, V, y)) <$> port (adversary X.matching (.enter j m e offset) (ready c.func j m)) := by
    have : ¬ ∃ z, c.Enters j m z := ex'
    simp only [served, lateMove, dif_neg ex', Copy.move, dif_neg this, serveWire_map, serveWire_inner, Functor.map_map]
  rw [left, right]
  by_cases ok : ∃ rid r B o, Step f j m rid r B o
  · obtain ⟨rid, r, B, o, h⟩ := ok
    obtain ⟨B', h', Q⟩ := h.twin R.twin
    obtain ⟨r1, pj, -, -, -, -, -, rq⟩ := h.facts R.sound
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 pj
    have hq : B.req.prog = o.program' (X.layout o) := by rw [rq]; rfl
    have hq' : B'.req.prog = o.program' (X.layout o) := Q.req ▸ hq
    have q : ¬ (o.program = .attempts ∧ j ∈ p.signers o.crew ∧ r = o.sends) := fun ⟨a, b, d⟩ => ex ⟨(rid, B, o), next_iff.2 ⟨d ▸ h, a, b⟩⟩
    have ns (i) : ¬ Sends o j r i := fun a => q ⟨a.1.1, a.2.2, a.2.1⟩
    have tr {B₀ : (F.setting C C').Record} (hq : B₀.req.prog = o.program' (X.layout o)) (t x e u) :
        (B₀.enter t x j r e () offset u).2.terms = B₀.terms := funext fun k => by
      by_cases c : ∃ i, k = .terms i
      · obtain ⟨i, rfl⟩ := c; rw [enter_terms hq, if_neg (ns i)]
      · exact enter_terms_other hq _ _ _ _ _ _ fun i e => c ⟨i, e⟩
    rw [enter_ok h.stand h.record hw (h.guard R.sound), enter_ok h'.stand h'.record (x := 0) (by rw [Q.priv, hw]; rfl) (h'.guard R.copy)]
    simp only [port_map, port_sample, Functor.map_map, law_map, law_sample, PMF.map_comp]
    refine coupled_maps _ fun u _ => ?_
    have el := enter_lists hq (f.streams B.req.prog rid) w j (B.extend j r e) offset u r1
    have el' := enter_lists hq' (c.func.streams B'.req.prog rid) 0 j (B'.extend j r e) offset u r1
    have kn (U) (hU : U ≠ C') : f.streams B.req.prog rid U = c.func.streams B'.req.prog rid U := by
      rw [← Q.req]; exact known_streams (rid := rid) R.twin (R.sound.known _ _ h.record) f.hid c.func.hid U hU
    obtain ⟨ls, rp⟩ := lists_congr (o := o) j (r := r) kn (d := shownOf B (f.streams B.req.prog rid) w j r (B.extend j r e) offset u)
      (d' := shownOf B' (c.func.streams B'.req.prog rid) 0 j r (B'.extend j r e) offset u)
      fun i hi => (ns i hi).elim
    refine ⟨funext fun k => ((el k).2.trans (congrFun rp k)).trans (el' k).2.symm, quiet_rel R h h' q
      (moved R.sound h rfl (fun _ => rfl) ..) (moved R.copy h' rfl (fun _ => rfl) ..)
      ⟨Q.x, Q.req, Q.named, Q.stage, ?_, funext fun k => ?_, Q.first, Q.priv, fun k l => by rw [tr hq, tr hq']; exact Q.terms k l⟩ rfl (tr hq ..)⟩
    · exact given_eq Q j r e
    · exact (el k).1.trans ((congrArg₂ _ (congrFun ls k) (congrFun Q.own k)).trans (el' k).1.symm)
  · rw [enter_no R.sound ok, enter_no R.copy fun ⟨rid, r, B', o, h'⟩ => let ⟨B₀, h⟩ := h'.twin' R.twin; ok ⟨rid, r, B₀, o, h⟩]
    exact Coupled.pure ⟨rfl, rel_entry R _ _⟩

end MoulinCores.Run
