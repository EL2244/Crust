import MoulinCores.Proof.Engine.SimEnterDraws

/-! # The replies and the relation after an entry that sends terms -/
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
theorem final (vt : ValuesTerms) (ev : EnterValues) {e offset a a' ys u x d W' V' y'} (L : Link C' o (under' f B.req.prog rid a) key.2.1 (under' c.func B.req.prog rid a'))
    (D : Drawn C f (W, V, y) n rid B o r (under' f B.req.prog rid a) x) (hx : ∀ i, o.Has .attempts i → ys i = (x i).2.1 ∧ u (.terms i) = (x i).2.2)
    (hd : ∀ i, o.Has .attempts i → d i = termOf C key n j r (Unsent B o) (W, V, y) (offsetOf C C' o (under' c.func B.req.prog rid a') offset i) i (x i))
    (A : After C key n j r (Unsent B o) (W, V, y) (offsetOf C C' o (under' c.func B.req.prog rid a') offset) x (W', V', y')) :
    (enterL o key B (under' f B.req.prog rid a) j e offset ys u).1 = (enterR o B' (under' c.func B.req.prog rid a') j e d).1 ∧ Rel N X key (({ s with
        noise := fun b => if h : b.1 = n ∧ b.2 < F.most then update (s.noise b) j (modq (ys ⟨b.2, h.2⟩).1) else s.noise b },
      stepTo f rid a (enterL o key B (under' f B.req.prog rid a) j e offset ys u).2 j m o.sends), T)
      (({ c with func := stepTo c.func rid a' (enterR o B' (under' c.func B.req.prog rid a') j e d).2 j m o.sends }, W', V', y'), T) := by
  obtain ⟨pr, cr, sz, le, jn, jc, ng, hq₀⟩ := H.shape
  have hq : (withPriv key B j ys).req.prog = o.program' (X.layout o) := hq₀
  have hq' : B'.req.prog = o.program' (X.layout o) := Q.req ▸ hq₀
  have tm (i) (hi : o.Has .attempts i) :
      shownOf (withPriv key B j ys) (under' f B.req.prog rid a) (fun a => image key.1.2 (ys a)) j o.sends (B.extend j o.sends e) offset u i = d i :=
    (H.term D vt ev L hi (congrArg _ (hx i hi).1) (hx i hi).2 _).trans (hd i hi).symm
  have tm' := shown_copy (j := j) hq' (under' c.func B.req.prog rid a') (B'.extend j o.sends e) d
  have kn (U) (hU : U ≠ C') : under' f B.req.prog rid a U = under' c.func B.req.prog rid a' U :=
    known_streams H.rel.twin (H.rel.sound.known _ _ H.step.record) _ _ U hU
  obtain ⟨ls, rp⟩ := lists_congr (o := o) j (r := o.sends) kn fun i hi => (tm i hi.1).trans (tm' i hi).symm
  have el := enter_lists hq (under' f B.req.prog rid a) (fun a => image key.1.2 (ys a)) j (B.extend j o.sends e) offset u (r := o.sends) (Nat.le_add_left ..)
  have el' := fun v w => enter_lists hq' (under' c.func B.req.prog rid a') 0 j (B'.extend j o.sends e) v w (r := o.sends) (Nat.le_add_left ..)
  obtain ⟨-, pj, -⟩ := H.step.facts H.rel.sound
  have M : Moved o j o.sends B (enterL o key B (under' f B.req.prog rid a) j e offset ys u).2 := by
    unfold enterL
    exact moved (B₀ := withPriv key B j ys) H.rel.sound H.step rfl (fun l => by by_cases c : l = j <;> simp [c, pj]) _ _ _ _ _
  have M' : Moved o j o.sends B' (enterR o B' (under' c.func B.req.prog rid a') j e d).2 := by
    unfold enterR
    exact moved (B₀ := B') H.rel.copy h' rfl (fun _ => rfl) _ _ _ _ _
  have Q' : RecRel (enterL o key B (under' f B.req.prog rid a) j e offset ys u).2 (enterR o B' (under' c.func B.req.prog rid a') j e d).2 := by
    refine ⟨by rw [M.x, M'.x, Q.x], by rw [M.req, M'.req, Q.req], by rw [M.named, M'.named, Q.named], by rw [M.stage, M'.stage, Q.stage], ?_,
      funext fun k => ?_, by rw [M.first, M'.first, Q.first], fun l => ?_, fun k l => ?_⟩
    · exact given_eq Q j o.sends e
    · rw [enterL, enterR, (el k).1, (el' _ _ k).1, ls, ← Q.own]; rfl
    · show B'.priv l = (update B.priv j _ l).map _
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 pj
      rw [Q.priv]; by_cases c : l = j <;> simp [c, hw]
    · unfold enterL enterR
      by_cases c : ∃ i, k = .terms i
      · obtain ⟨i, rfl⟩ := c
        rw [enter_terms hq, enter_terms hq']
        split_ifs with c
        · by_cases c' : l = j
          · subst c'; rw [update_self, update_self, tm i c.1, tm' i c, Option.map_some, Option.map_some]
          · rw [update_of_ne c', update_of_ne c']; exact Q.terms _ l
        · exact Q.terms _ l
      · rw [enter_terms_other hq _ _ _ _ _ _ fun i e => c ⟨i, e⟩, enter_terms_other hq' _ _ _ _ _ _ fun i e => c ⟨i, e⟩]
        exact Q.terms _ l
  refine ⟨funext fun k => by rw [enterL, enterR, (el k).2, (el' _ _ k).2, rp],
    H.after D rfl A h' M M' Q' L (fun i hi => ⟨congrArg _ (hx i hi).1, (hx i hi).1⟩) rfl fun i hi => ?_⟩
  rw [enterL, enter_terms hq, if_pos ⟨hi, rfl, H.signer⟩, tm i hi, hd i hi]; rfl
end Scene
end Enter

end MoulinCores.Run
