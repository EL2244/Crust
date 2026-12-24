import GyreHelped.Links.Proof.Follow.KeygenStep
/-! # The last echo of key generation -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t : State p L}
  {n : ℕ} {x y : Proc p L 1} {j : Fin p.M}

theorem dealt_of_echo {y : Engine.Proc p 1} (hc : Engine.Counted y) (hp : y.party = .inl j) {c}
    (e : y.keyAt X.E X.sl X.ω y.view = .echo c) : y.dealNamed ≠ [] := fun d => by
  have := (hc.deals (by rw [hp]; rfl)).1
  rw [d] at this
  rw [Engine.Proc.keyAt, Engine.Proc.keyPlan, hp] at e
  generalize y.view = V at e this
  cases V with
  | nil => cases e
  | cons i V =>
    have hi : i ≠ .dealt := by rintro rfl; simp [dealsIn] at this
    have : ∀ (k : Plan 1 Fq (KeyOut p L X.sl)), (Plan.deal 0 0 k).run (i :: V) = .stop := fun k => by
      rw [Plan.run, List.foldl_cons, show (Plan.deal 0 0 k).after i = .stop by cases i <;> first | rfl | exact (hi rfl).elim]
      exact run_stop V
    exact absurd ((this _).symm.trans e) (by simp)
/-- A name of the key made at the process's view is the hash of its digest. -/
theorem named_here (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) {o}
    (hc : x.face.core.keyAt X.E X.sl X.ω x.core.view = .echo (.pass o)) {V kid z o'} (l : LastEcho X w j x.core.run V kid z o') :
    V = x.core.view ∧ kid = X.h (.kid x.core.run x.dg (o.rho, o.t)) := by
  cases l.1.symm.trans (keyProc_at F h hx hp)
  have v : x.core.view = V := by
    rcases F.last x.face.core V x.core.view o' l.2.2.1 l.2.1 le_rfl with e | e | e
    · exact e
    · cases hc.symm.trans e
    · cases hc.symm.trans e
  subst v
  cases hc.symm.trans l.2.2.1
  obtain ⟨d, -, e, g⟩ := l.2.2.2.1
  cases h.wire.apart _ _ _ g (h.key x (List.mem_of_getElem? hx)).dg fun _ => by simp
  exact ⟨rfl, e.symm⟩

theorem step_last (O : Ops X) (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) {o}
    (hc : x.keyAt X.E X.sl x.core.view = .echo (.pass o)) :
    X.Sim (procStep (fun _ => True) X.E X.sl (.inr n) .echo s) (procStep Role.Bad X.E X.sl (.inr n) .echo t) w
      fun a b w' => a.1 = b.1 ∧ Rel X w' a.2 b.2 := by
  have tie := h.key x (List.mem_of_getElem? hx)
  have ok := keyOk F h hx
  have good : j ∉ p.Ch := by have := ok.honest; rw [show x.face.core.party = .inl j from hp] at this; exact this
  have shape := F.keyShape x x.core.view
  rw [hc] at shape
  obtain ⟨k, hc', e2⟩ := Plan.map_eq_echo shape
  obtain ⟨o', rfl, e3⟩ := Plan.map_eq_pass e2.symm
  have pk : (o'.rho, o'.t) = (o.rho, o.t) := Prod.ext (congrArg Key.Held.rho e3).symm (congrArg Key.Held.t e3).symm
  rw [code_last hx hp hc, code_last (shadow_at h hx) hp hc', pk]
  rw [plan_at F h hx] at hc
  refine .ite Iff.rfl (fun _ => .pure fun _ => ⟨rfl, h⟩) fun hh => ?_
  have hh : x.core.halted = false := by simpa using hh
  refine (O.hash w _ h.wire).bind fun a b w₁ ⟨ea, eb, mem, k1, c1⟩ => ?_
  subst ea eb
  refine (O.kid w₁ j _ _ _ x.core.view k1 mem).bind fun _ _ w₂ ⟨k2, l2, c2, b2, i2⟩ => ?_
  set kid := X.h (.kid x.core.run x.dg (o.rho, o.t))
  have le₂ := c1.le.trans l2
  have last : (if p.settingA then [] else x.core.toHolders X.sl x.table o) = (place X w.I n j x (.kid x.core.run kid)).last := by
    simp only [place, hc, lastOf]
    split
    · rfl
    · next a =>
      exact F.toHolders x o tie.streams tie.rid ok.honest (fun d => dealt_of_echo ok.counted hp hc (by simp [Proc.face, d]))
        (by simpa using a)
  have sp := spot F h hx hp k2 le₂ (by rw [b2, c1.ends]) (fun e a => (c1.made e (b2 ▸ a)).resolve_right id) (i2.trans c1.I) (some kid)
    (.kid x.core.run kid) rfl fun m => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (((tie.said m j hp).1 _ hc).2 o rfl)
      obtain ⟨_, -, l⟩ := last_here F h hx hp hk hc
      rw [echoText, hk, (named_here F h hx hp hc l).2]; rfl
  rw [last, ← hc]
  refine (stepProc_sim O F sp _ _ (by rw [show (place X w.I n j x _).c = _ from hc]; exact .echo ..) .echo).bind
    fun a b w₃ ⟨e1, e2, out⟩ => ?_
  obtain ⟨v1, v2, v3⟩ := out.echoed rfl ⟨_, hc⟩ hh
  rw [← e1, e2]
  refine (Ctx.Sim.eachOf (T := {e | ∃ i, p.settingA = false ∧ e = .tag x.core.run (party (.inl j)) (party (.inr i))
      (.toHolder x.core.run kid (o.rho, o.t) (a.1.1.headD []) (a.1.1.getD (i.val + 1) []))}) (S := fun _ => Eq) out.wire
    fun b w' hw' _ => ?_).bind fun τ τ' w₄ ⟨e, k4, c4⟩ => .pure fun _ => ⟨by rw [funext e], ?_⟩
  · cases b with
    | inl b => exact .pure fun _ => ⟨rfl, hw', .refl ..⟩
    | inr i =>
      exact .ite Iff.rfl (fun _ => .pure fun _ => ⟨rfl, hw', .refl ..⟩) fun a => (O.tag w' _ _ _ _ hw' rfl).mono fun _ _ _ e =>
        ⟨e.1, e.2.1, e.2.2.mono (by rintro _ rfl; exact ⟨i, by simpa using a, rfl⟩)⟩
  have le₄ := (le₂.trans out.le).trans c4.le
  have ends : w₄.b.ends = w.b.ends := by rw [c4.ends, out.ends, b2, c1.ends]
  have ext : Extends w.I w₄.I := by rw [c4.I, ← c1.I, ← i2]; exact out.after.ext
  have reached := c4.I ▸ out.after.reached
  have hI : w₄.I = { w.I with keys := w.I.keys.set n a.2.face.core, born := s.born, said := (j, .keyEcho x.core.run x.core.view) :: (extraOf j x.face.core (.echo (.pass o)) ++ w.I.said) } := by
    rw [c4.I, v3, v2, ← h.born, ← hc]; rfl
  have now : w₄.I.keys[n]? = some a.2.face.core := by
    rw [hI]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (ideal_at h hx)).1
  have same : a.2.face.core = x.face.core := by rw [v2]; rfl
  have kids : w₄.c.kids = (w₁.c.after (L := L) (.kid j x.core.run kid x.core.view)).kids := by rw [c4.kids, out.kids, c2]
  have said : (j, Said.keyEcho x.core.run x.core.view) ∈ w₄.I.said := by rw [hI]; exact List.mem_cons_self
  have le : LastEcho X w₄ j x.core.run x.core.view kid x.face.core o := by
    refine ⟨hp ▸ keyProc_of_mem F reached (same ▸ List.mem_of_getElem? now), List.prefix_rfl, hc,
      ⟨x.dg, c4.le.hashed _ (out.le.hashed _ (l2.hashed _ mem)), rfl, le₄.get _ _ tie.dg⟩, said, fun f => ?_⟩
    cases e : w.c.kids x.core.run with
    | none => rw [kids, Core.after, if_pos ⟨f, c1.kids ▸ e⟩]; simp
    | some k =>
      obtain ⟨j', f', z, o'', l⟩ := h.kids _ _ e
      cases Luck.first_unique f f'
      obtain ⟨h1, h2⟩ := named_here F h hx hp hc l
      exact (le₄.kids _ _ e).trans (congrArg some (Prod.ext h2 h1))
  have := rel_set (born := s.born) F h hx k4 le₄ (by rw [c4.starts, out.starts, c2, ← c1.starts, Core.after]; split <;> rfl)
    (by rw [c4.nonces, out.nonces, c2, ← c1.nonces, Core.after]; split <;> rfl) ends hI reached ext (c4.I ▸ out.after.coins) ?_
    (fun r k e => ?_) fun r a' b z e => ?_
  · convert this using 2
    exact h.shadow.born
  · rw [v2] at now ⊢
    refine tie_of F h hx le₄ ends reached ext now rfl (fun k e => .inr ⟨j, _, o, hp, Option.some.inj e ▸ le⟩) (fun k e => ?_)
      (le₄.get _ _ tie.dg) ⟨tie.streams.out, tie.streams.inn⟩ tie.own (fun m hm => ?_) (fun _ j' hj => ?_) (.inl rfl)
    · obtain ⟨_, -, l⟩ := last_here F h hx hp e hc
      exact congrArg some (named_here F h hx hp hc l).2.symm
    · exact (List.mem_cons.1 hm).elim le_of_eq (tie.made m)
    · cases (show x.core.party = _ from hj).symm.trans hp
      exact ⟨fun k _ => ⟨said, fun _ _ => rfl⟩, fun v k e => by cases hc.symm.trans e⟩
  · rw [kids, Core.after] at e
    split at e
    · next f =>
      by_cases hr : r = x.core.run
      · subst hr
        simp only [update_self, Option.some.injEq] at e
        subst e
        exact .inr ⟨j, f.1, _, o, le⟩
      · exact .inl (by simpa only [update_of_ne hr, c1.kids] using e)
    · exact .inl (c1.kids ▸ e)
  · rcases c4.made _ e with e | ⟨i, hA, e⟩
    · rcases out.made _ e with e | ⟨b', e, -⟩ | ⟨b', v, e, f, hf, sd⟩
      · exact .inl ((c1.made _ (b2 ▸ e)).resolve_right id)
      · cases e; exact .inr ⟨j, good, rfl, rfl, _, _, o, le⟩
      · cases e; cases hf
        exact .inr ⟨j, good, rfl, rfl, _, le₄.get _ _ tie.dg, c4.I ▸ sd⟩
    · cases e
      have v1 : a.1.1 = x.face.core.toHolders X.sl X.ω o := by rw [v1]; simp only [place, hc, lastOf, hA]; rfl
      refine .inr ⟨j, good, rfl, rfl, i, _, _, o, rfl, le, rfl, by rw [v1], by rw [v1], ?_⟩
      rw [hI]
      simp only [extraOf, hA]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
end GyreHelped.Links.Keygen
