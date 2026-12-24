import GyreHelped.Links.Proof.Follow.KeygenLast
/-! # The steps of key generation keep `Rel` -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ} {s t : State p L}
  {n : ℕ} {x : Proc p L 1}

theorem proc_holder {I : Engine.State p L} {y : Engine.Proc p 1} {i} (hy : I.keys[n]? = some y) (hp : y.party = .inr i)
    (hd : y.dealNamed = []) (hh : y.halted = false) (nm) : X.proc (.deal (.inr n) nm) (.inr n) I =
      ((List.finRange p.M).map (formsSent X.sl X.ω { y with dealNamed := [nm] }),
        { I with keys := I.keys.set n { y with dealNamed := [nm] } }) := by
  obtain ⟨party, run, task, nonces, pk, dn, cn, tn, got, view, halted⟩ := y
  cases hp; cases hd; cases hh
  simp only [Ctx.proc, Engine.procStep, hy, via_pure, eval_pure, and_self, if_true]
theorem step_holder (O : Ops X) (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) {i} (hp : x.core.party = .inr i)
    (st : Step p) : X.Sim (procStep (fun _ => True) X.E X.sl (.inr n) st s) (procStep Role.Bad X.E X.sl (.inr n) st t) w
      fun a b w' => a.1 = b.1 ∧ Rel X w' a.2 b.2 := by
  have tie := h.key x (List.mem_of_getElem? hx)
  have ok := keyOk F h hx
  have B : p.settingA = false := by
    by_contra a
    have := ok.settingA (by simpa using a)
    rw [show x.face.core.party = .inr i from hp] at this; cases this
  rw [code_holder hx hp, code_holder (shadow_at h hx) hp]
  refine .ite (by simp [Proc.face]) (fun ⟨_, hd, hh⟩ => ?_) fun _ => .pure fun _ => ⟨rfl, h⟩
  refine (O.prepare w x true (.inr ()) h.wire tie.linked ok.honest (.inr B) tie.streams (.inl ⟨tie.rid, rfl⟩)).bind
    fun y y' w₁ ⟨e, ts, ⟨nm, key, blind, ey, own⟩, k1, c1⟩ => ?_
  subst e
  rw [if_pos rfl, hd, List.nil_append] at ey
  rw [if_pos ⟨rfl, tie.rid, hd⟩] at own
  have h₁ := F.calm w w₁ s t ∅ h k1 c1 fun _ _ _ _ e => e.elim
  refine (O.told w₁ (.values ..) (.values ..) k1 trivial trivial).bind fun a b w₂ ⟨ea, eb, e2, k2⟩ => .pure fun _ => ?_
  have core : y.face.core = { x.face.core with dealNamed := [mask nm] } := by rw [ey]; rfl
  have pr := proc_holder (X := X) (ideal_at h₁ hx) hp (by simp [Proc.face, hd]) hh (mask nm)
  have last : y.face.core.dealNamed.getLastD 0 = mask nm := by rw [core]; rfl
  rw [heard_values, last] at eb e2
  simp only [Step.asks] at eb e2
  have af := (After.refl h₁.reached h₁.coins).asks F (.inr n) (mask nm) .deal
  simp only [Step.asks] at af
  rw [pr, ← core] at eb e2 af
  have hI : w₂.I = { w₁.I with keys := w₁.I.keys.set n y.face.core, born := s.born, said := w₁.I.said } := by
    rw [e2, ← h₁.born]; rfl
  have c2 : w₂.c = w₁.c := by rw [e2]; rfl
  have b2 : w₂.b = w₁.b := by rw [e2]; rfl
  have i2 : w₂.I = { w₁.I with keys := w₁.I.keys.set n y.face.core } := by rw [e2]; rfl
  have le : w₁.c.Le w₂.c := c2 ▸ .refl _
  have p1 : y.core.party = x.core.party := by rw [ey]
  have own' : (∀ i ∈ holderOf y.core.party, y.key = X.ω.key y.core.run i) ∧ ∀ a, y.core.party = .inl a → y.blind = X.ω.blind y.core.run a := by
    rw [ey]; exact own
  refine ⟨?_, ?_⟩
  · rw [ea, eb, Signal.own, F.formsSent y ts (p1 ▸ ok.honest) (.inr B) (by rw [ey]; simp) own'.1 own'.2]
  have tie₁ := h₁.key x (List.mem_of_getElem? hx)
  have := rel_set (born := s.born) F h₁ hx k2 le (by rw [c2]) (by rw [c2]) (by rw [b2]) hI (i2 ▸ af.reached) (i2 ▸ af.ext)
    (i2 ▸ af.coins) (tie_of F h₁ hx le (by rw [b2]) (i2 ▸ af.reached) (i2 ▸ af.ext)
      (by rw [i2]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (ideal_at h₁ hx)).1) (by rw [ey])
      (fun k e => .inl (by rw [ey] at e; exact e)) (fun k e => by rw [ey]; exact e) (by rw [ey]; exact le.get _ _ tie₁.dg) ts
      (fun _ => own') (by rw [ey]; exact tie.made) (fun _ j e => by cases (e.symm.trans p1).trans hp) (.inl (by rw [ey])))
    (fun r k e => .inl (c2 ▸ e)) fun r a b z e => .inl (b2 ▸ e)
  convert this using 2
  exact h.shadow.born

/-- A step of a process of key generation. -/
theorem step (O : Ops X) (F : Facts X) (n : ℕ) (st : Step p) : Moves X (.step (.inr n) st) := fun w s t h => by
  simp only [answerWith]
  cases hx : s.keys[n]? with
  | none =>
    rw [code_none hx, code_none (by rw [h.shadow.keys, List.getElem?_map, hx]; rfl)]
    exact .pure fun _ => ⟨rfl, h⟩
  | some x =>
    cases hp : x.core.party with
    | inr i => exact step_holder O F h hx hp st
    | inl j =>
      by_cases k : ∃ o, st = .echo ∧ x.keyAt X.E X.sl x.core.view = .echo (.pass o)
      · obtain ⟨o, rfl, e⟩ := k
        exact step_last O F h hx hp e
      · exact step_plain O F h hx hp st fun o a b => k ⟨o, a, b⟩
end GyreHelped.Links.Keygen
