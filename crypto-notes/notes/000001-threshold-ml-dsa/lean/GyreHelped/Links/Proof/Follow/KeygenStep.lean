import GyreHelped.Links.Proof.Follow.KeygenCode
/-! # A helper's step in key generation, but for its last echo, and a holder's dealing -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t : State p L}
  {n : ℕ} {x y : Proc p L 1} {j : Fin p.M}

theorem echoRun (c : Core p) (x : Proc p L 1) : c.runIn (.inr (echoText x)) = some x.core.run := by
  unfold echoText; cases x.kid <;> rfl
theorem bornAfter_alike {α α'} {c : Plan 1 Fq α} {c' : Plan 1 Fq α'} (h : Alike c c') (st : Step p) (b) :
    bornAfter st c' x.face b = bornAfter st c x b := by
  have : (∃ v k, c' = .sealed v k) ↔ ∃ v k, c = .sealed v k := by cases h <;> simp
  unfold bornAfter
  exact if_congr (and_congr Iff.rfl (and_congr this Iff.rfl)) rfl rfl
theorem ideal_face (e : y.core.nonces = x.core.nonces) : y.ideal x.core.nonces = y.face.core := by rw [← e]; rfl
theorem rel_plain (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) {st o}
    (hl : ∀ o, st = .echo → x.face.core.keyAt X.E X.sl X.ω x.core.view ≠ .echo (.pass o))
    (out : Outcome X w (place X w.I n j x (echoText x)) st x y o w') :
    Rel X w' { s with keys := s.keys.set n y, born := bornAfter st (x.face.core.keyAt X.E X.sl X.ω x.core.view) x s.born }
      { t with keys := t.keys.set n y.face, born := bornAfter st (x.face.core.keyAt X.E X.sl X.ω x.core.view) x s.born } := by
  have tie := h.key x (List.mem_of_getElem? hx)
  have ok := keyOk F h hx
  have good : j ∉ p.Ch := by have := ok.honest; rw [show x.face.core.party = .inl j from hp] at this; exact this
  obtain ⟨e1, e2, -, -, e5, -, e7, e8⟩ := out.same
  obtain ⟨l, hI⟩ := out.I
  have hI : w'.I = { w.I with keys := w.I.keys.set n y.face.core, said := l, born := bornAfter st (x.face.core.keyAt X.E X.sl X.ω x.core.view) x s.born } := by
    rw [hI, bornAfter, ← h.born, show y.ideal (place X w.I n j x (echoText x)).ns = y.face.core from ideal_face e5]
    by_cases k : st = .send ∧ (∃ v c', (place X w.I n j x (echoText x)).c = .sealed v c') ∧ x.core.halted = false
    · rw [if_pos k]; exact congrArg (fun b => ({ w.I with keys := _, said := l, born := b } : Engine.State p L)) (if_pos k).symm
    · rw [if_neg k]; exact congrArg (fun b => ({ w.I with keys := _, said := l, born := b } : Engine.State p L)) (if_neg k).symm
  have now : w'.I.keys[n]? = some y.face.core := by
    rw [hI]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (ideal_at h hx)).1
  obtain ⟨y', e, g⟩ := out.after.ext.keys n _ (ideal_at h hx)
  rw [now] at e; cases e
  have stay {V} (hV : takesIn V ≤ takesIn x.core.view) := keyAt_stable X.E X.sl X.ω g ok.counted hV
  refine rel_set F h hx out.wire out.le out.starts out.nonces out.ends hI out.after.reached out.after.ext out.after.coins ?_
    (fun r k e => .inl (out.kids ▸ e)) fun r a b z e => (out.made _ e).imp id fun e => ?_
  · refine tie_of F h hx out.le out.ends out.after.reached out.after.ext now e7 (fun k e => .inl (e8 ▸ e)) (fun k e => e8.trans e)
      (e2 ▸ out.dg) out.streams (fun d => ?_) out.short (fun m j' hj => ?_) ?_
    · rcases out.own with ⟨a, b, c⟩ | ⟨-, a⟩
      · rw [b, c, e1, e2]; exact tie.own (a ▸ d)
      · rw [Drew] at a
        split at a
        · rw [e1, e2]; exact a
        · next k => rw [a.1, a.2, e1, e2]; exact tie.own fun c => k ⟨tie.rid, c⟩
    · cases (hj.symm.trans e1).trans hp
      rcases out.view with ⟨v, said⟩ | ⟨i, v, md, -⟩
      · have v : y.core.view = x.core.view := by rcases v with v | v <;> rw [v]
        rw [v, e2, stay le_rfl, e8]
        rcases said m with a | ⟨a, c, hc, b⟩ | ⟨u, c, hc, f, hf, b⟩
        · obtain ⟨h1, h2⟩ := tie.said a j hp
          exact ⟨fun k e => ⟨out.after.ext.said.subset (h1 k e).1, (h1 k e).2⟩, fun v k e => out.after.ext.said.subset (h2 v k e)⟩
        · exact ⟨fun k e => ⟨b, fun o e' => (hl o a (e' ▸ e)).elim⟩, fun v k e => by cases (show _ = _ from hc).symm.trans e⟩
        · cases hf
          refine ⟨fun k e => (by cases (show _ = _ from hc).symm.trans e), fun v k e => ?_⟩
          cases (show _ = _ from hc).symm.trans e
          exact b
      · rw [v, md] at m
        have := tie.made _ m
        simp at this
    · rcases out.view with ⟨v, -⟩ | ⟨i, v, -, ec⟩
      · left; rcases v with v | v <;> rw [v]
      · refine .inr ⟨i, v, fun o e => ?_⟩
        rw [v] at e
        obtain ⟨rfl, hc⟩ := pass_after e
        obtain ⟨m, ⟨c, hc'⟩, ht⟩ := ec rfl
        cases hc c ((stay le_rfl).trans hc')
        obtain ⟨k, h1, h2⟩ := passed_ok F h hx hp m hc' ht
        exact ⟨k, e2 ▸ out.le.kids _ _ h1, e8.trans h2⟩
  · rcases e with ⟨b', e, sd⟩ | ⟨b', v, e, f, hf, sd⟩
    · cases e
      refine ⟨j, good, rfl, ?_⟩
      simp only [place, echoText]
      cases hk : x.kid with
      | none => exact ⟨rfl, _, out.le.get _ _ tie.dg, sd⟩
      | some kid =>
        obtain ⟨j', V, o, h1, h2⟩ := tie.kid kid hk
        cases h1.symm.trans hp
        obtain ⟨x', l', -⟩ := F.lastMono w w' _ _ _ _ _ _ h.reached out.le out.after.ext h2
        exact ⟨rfl, V, x', o, l'⟩
    · cases e; cases hf
      exact ⟨j, good, rfl, rfl, _, out.le.get _ _ tie.dg, sd⟩

theorem step_plain (O : Ops X) (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) (st : Step p)
    (hl : ∀ o, st = .echo → x.keyAt X.E X.sl x.core.view ≠ .echo (.pass o)) :
    X.Sim (procStep (fun _ => True) X.E X.sl (.inr n) st s) (procStep Role.Bad X.E X.sl (.inr n) st t) w
      fun a b w' => a.1 = b.1 ∧ Rel X w' a.2 b.2 := by
  have shape := F.keyShape x x.core.view
  have al := alike_of_map shape
  have hl' : ∀ o, st = .echo → x.face.keyAt X.E X.sl x.face.core.view ≠ .echo (.pass o) := fun o e c => by
    rw [show x.face.core.view = x.core.view from rfl] at c
    rw [c] at shape
    obtain ⟨k, e1, e2⟩ := Plan.map_eq_echo shape.symm
    obtain ⟨o', e3, -⟩ := Plan.map_eq_pass e2.symm
    exact hl o' e (e3 ▸ e1)
  rw [code_plain hx hp st hl, code_plain (shadow_at h hx) hp st hl', h.shadow.born]
  rw [show x.face.core.view = x.core.view from rfl, bornAfter_alike al]
  rw [plan_at F h hx] at hl al ⊢
  rw [stepProc_last [] (place X w.I n j x (echoText x)).last fun e ⟨c, hc⟩ => by
    simp only [place, hc]
    cases c
    case pass o => exact (hl o e hc).elim
    all_goals rfl]
  exact .map ((stepProc_sim O F (spot F h hx hp h.wire (.refl _) rfl (fun _ e => e) rfl x.kid _ (echoRun _ x) fun _ => rfl) _ _ al st).mono
    fun a b w' ⟨e1, e2, out⟩ => ⟨e1, e2 ▸ rel_plain F h hx hp hl out⟩)
end GyreHelped.Links.Keygen
