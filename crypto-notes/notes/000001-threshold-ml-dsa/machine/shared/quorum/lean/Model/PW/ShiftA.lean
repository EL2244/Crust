import Model.PW.Base
/-! The dealer on true tables beside the dealer over the true pool of rows: states, invariant, single calls. -/
namespace E2E.PW.Sh
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2

abbrev Kp := (Nat × Nat) × (Id × Nat) → List FP
abbrev Mm := Table (Nat × Nat) Tb
abbrev Rd := Nat → Option (Views × (Nat → List FP))
/-- The data, the phase and the state with the hidden values κ added. -/
noncomputable def mv (κ : Kp) (rd : Rd) (b : Nat) (I : List Nat) (y : Dat) : Dat :=
  match rd b with
  | some x => { y with T := shiftT x.1 I y fun z => κ ((b, phNo I), z) }
  | none => y
noncomputable def upP (κ : Kp) (rd : Rd) (φ : PD) : PD := { φ with y := φ.y.map (mv κ rd φ.b φ.I) }
noncomputable def up (κ : Kp) (s : SD) : SD := { s with phs := s.phs.map (upP κ s.rd) }
noncomputable def evR (O : Bytes → Y) (n : Nat) (κ : Kp) {α : Type} (T : TP α) (m : Mm) (F : α × Mm → Rat) : Rat :=
  (T.run (fun m q => under O ((rowPool n).real κ m q)) m).E F
structure Inv (n : Nat) (s : SD) (m : Mm) : Prop where
  bat : ∀ B ∈ s.bats, BatOk B
  sum : ((s.bats.map (·.K)).map (· / 4)).sum = 8 * s.bats.length
  cap : 8 * s.bats.length ≤ n
  ok : ∀ b x, s.rd b = some x → ∃ B, s.bats[b]? = some B ∧ x.1.Ok B
  ph : ∀ φ ∈ s.phs, Shape φ.I ∧ s.rd φ.b ≠ none ∧ ∀ y, φ.y = some y → y.Ok ∧ look m (φ.b, phNo φ.I) = some y.T
  apart : ∀ (u v : Nat) φ ψ, s.phs[u]? = some φ → s.phs[v]? = some ψ → φ.b = ψ.b → phNo φ.I = phNo ψ.I → u = v
  tb : ∀ j, look m j ≠ none → ∃ φ ∈ s.phs, φ.y ≠ none ∧ (φ.b, phNo φ.I) = j
def Sim (O : Bytes → Y) (n : Nat) (κ : Kp) (T : CP (AH × SD)) (T' : TP (AH × SD)) (m : Mm) : Prop :=
  ∀ (f : AH × SD → Rat) (F : (AH × SD) × Mm → Rat), (∀ r, 0 ≤ F r) → (∀ a s m, Inv n s m → f (a, up κ s) ≤ F ((a, s), m)) →
    (fr T).E f ≤ evR O n κ T' m F

section
variable {O : Bytes → Y} {n : Nat} {κ : Kp} {α β : Type} {m : Mm}
theorem evR_ret (a : α) (F) : evR O n κ (.ret a) m F = F (a, m) := by simp only [evR, run, E_pure]
theorem evR_coin (d : Dist β) (c : β → TP α) (F) : evR O n κ (.coin d c) m F = d.E fun x => evR O n κ (c x) m F := by
  simp only [evR, run, E_bind]
theorem evR_bind (T : TP α) (c : α → TP β) (F) : evR O n κ (T.bind c) m F = evR O n κ T m fun r => evR O n κ (c r.1) r.2 F := by
  simp only [evR, E_run_bind]
theorem evR_map (T : TP α) (c : α → β) (F) : evR O n κ (T.map c) m F = evR O n κ T m fun r => F (c r.1, r.2) := by
  simp only [evR, E_run_map]
theorem evR_nonneg (T : TP α) {F} (h : ∀ r, 0 ≤ F r) : 0 ≤ evR O n κ T m F := E_nonneg _ h
theorem evR_via (T : TP α) (F) : (under O (T.via ((rowPool n).real κ) m)).E F = evR O n κ T m F := under_via ..
theorem evR_lift (T : Prog Bytes Y α) (F) : evR O n κ (liftT T) m F = (under O T).E fun a => F (a, m) := by
  induction T with
  | ret a => rw [under_ret]; exact evR_ret ..
  | ask x k ih =>
    rw [under_ask, ← ih]
    simp only [evR, liftT, run, E_bind, TPool.real, under_ask, under_ret]
  | coin d k ih => rw [under_coin]; simp only [liftT, evR_coin, ih]
theorem evR_read {j : Nat × Nat} (h1 : j ∈ (rowPool n).ix) (h2 : look m j = none) (c : Y ⊕ TA Tb Y → TP α) (F) :
    evR O n κ (.ask (.inr (.read j)) c) m F = tbLaw.E fun T => evR O n κ (c (.inr (.tab T))) ((j, T) :: m) F := by
  have h : ¬ (j ∉ (rowPool n).ix ∨ look m j ≠ none) := fun c => c.elim (· h1) (· h2)
  simp only [evR, run, E_bind, TPool.real]
  rw [if_neg h, under_coin]
  simp only [under_ret]
  rfl
theorem fr_up (T : Prog Bytes Y α) (f : α → Rat) : (fr ((src0 O).up T)).E f = (under O T).E f :=
  (fr_coin f (under O T) .ret).trans (E_congr _ fun a => fr_ret f a)

variable {T : CP (AH × SD)} {T' : TP (AH × SD)} {s : SD}
theorem sim_fail : Sim O n κ Prog.fail T' m := fun _ _ h _ => by rw [fr_fail]; exact evR_nonneg _ h
theorem sim_ret {a : AH} (h : Inv n s m) : Sim O n κ (.ret (a, up κ s)) (.ret (a, s)) m := fun _ _ _ hf => by
  rw [fr_ret, evR_ret]; exact hf a s m h
theorem sim_of (d : Dist β) (a : β → AH) (s' : β → SD) (m' : β → Mm) (h1 : ∀ f, (fr T).E f = d.E fun x => f (a x, up κ (s' x)))
    (h2 : ∀ F, evR O n κ T' m F = d.E fun x => F ((a x, s' x), m' x)) (h3 : ∀ x, Inv n (s' x) (m' x)) : Sim O n κ T T' m :=
  fun f F _ hf => by rw [h1, h2]; exact E_mono _ fun x => hf _ _ _ (h3 x)
theorem sim_coin (d : Dist β) {c : β → CP (AH × SD)} {c' : β → TP (AH × SD)} (h : ∀ x, Sim O n κ (c x) (c' x) m) :
    Sim O n κ (.coin d c) (.coin d c') m := fun f F h0 hf => by
  rw [fr_coin, evR_coin]; exact E_mono _ fun x => h x f F h0 hf
theorem sim_up (P : Prog Bytes Y β) {c : β → CP (AH × SD)} {c' : β → TP (AH × SD)} (h : ∀ x, Sim O n κ (c x) (c' x) m) :
    Sim O n κ (((src0 O).up P).bind c) ((liftT P).bind c') m := fun f F h0 hf => by
  rw [fr_bind, fr_up, evR_bind, evR_lift]; exact E_mono _ fun x => h x f F h0 hf

theorem at_up (b : Nat) (I : List Nat) : (up κ s).at b I = (s.at b I).map fun x => (upP κ s.rd x.1, x.2) := by
  unfold SD.at up
  rw [List.zipIdx_map, List.find?_map]; rfl
theorem set_get {l : List α} {u v : Nat} {x y : α} (h : (l.set u x)[v]? = some y) : (v = u ∧ y = x) ∨ (v ≠ u ∧ l[v]? = some y) := by
  rw [List.getElem?_set] at h
  split at h
  · next c => split at h
              · cases h; exact .inl ⟨c.symm, rfl⟩
              · cases h
  · next c => exact .inr ⟨fun e => c e.symm, h⟩
theorem mem_ix {b p : Nat} (hb : b < n / 8) (hp : p < 32) : (b, p) ∈ (rowPool n).ix :=
  List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩⟩

variable (h : Inv n s m)
include h
theorem Inv.lt {b B} (hb : s.bats[b]? = some B) : b < n / 8 := by
  have := h.cap; have := (List.getElem?_eq_some_iff.1 hb).1; omega
theorem Inv.back (b I o) : Inv n (s.back b I o) m := by
  cases o with
  | none => exact h
  | some g => exact ⟨h.bat, h.sum, h.cap, h.ok, h.ph, h.apart, h.tb⟩
theorem Inv.unread {u : Nat} {φ : PD} (hu : s.phs[u]? = some φ) (hy : φ.y = none) : look m (φ.b, phNo φ.I) = none :=
  Classical.byContradiction fun c => by
    obtain ⟨ψ, hm, a, e⟩ := h.tb _ c
    obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 hm
    have := h.apart v u ψ φ hv hu (Prod.mk.inj e).1 (Prod.mk.inj e).2
    subst this; rw [hu] at hv; cases hv; exact a hy
/-- A phase reads its table. -/
theorem Inv.set {u : Nat} {φ : PD} (hu : s.phs[u]? = some φ) {y : Dat} (ok : y.Ok) :
    Inv n { s with phs := s.phs.set u { φ with y := some y } } (((φ.b, phNo φ.I), y.T) :: m) := by
  have new : ({ φ with y := some y } : PD) ∈ s.phs.set u { φ with y := some y } :=
    List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hu).1)
  have old := h.ph φ (List.mem_of_getElem? hu)
  refine ⟨h.bat, h.sum, h.cap, h.ok, fun ψ hm => ?_, fun v w a c hv hw e1 e2 => ?_, fun j hj => ?_⟩
  · obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 hm
    rcases set_get hv with ⟨-, rfl⟩ | ⟨ne, x⟩
    · exact ⟨old.1, old.2.1, fun z e => by cases e; exact ⟨ok, if_pos rfl⟩⟩
    · obtain ⟨p1, p2, p3⟩ := h.ph ψ (List.mem_of_getElem? x)
      refine ⟨p1, p2, fun z e => ⟨(p3 z e).1, (if_neg fun c : (φ.b, phNo φ.I) = (ψ.b, phNo ψ.I) => ?_).trans (p3 z e).2⟩⟩
      exact ne (h.apart u v φ ψ hu x (Prod.mk.inj c).1 (Prod.mk.inj c).2).symm
  · have key : ∀ (v : Nat) a, (s.phs.set u { φ with y := some y })[v]? = some a → ∃ a', s.phs[v]? = some a' ∧ a'.b = a.b ∧ a'.I = a.I :=
      fun v a hv => by
        rcases set_get hv with ⟨rfl, rfl⟩ | ⟨-, x⟩
        · exact ⟨φ, hu, rfl, rfl⟩
        · exact ⟨a, x, rfl, rfl⟩
    obtain ⟨a', x1, x2, x3⟩ := key v a hv
    obtain ⟨c', y1, y2, y3⟩ := key w c hw
    exact h.apart v w a' c' x1 y1 (by rw [x2, y2, e1]) (by rw [x3, y3, e2])
  · by_cases c : (φ.b, phNo φ.I) = j
    · exact ⟨_, new, nofun, c⟩
    · obtain ⟨ψ, hm, a, e⟩ := h.tb j fun z => hj ((if_neg c).trans z)
      obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 hm
      have ne : u ≠ v := fun z => by subst z; rw [hu] at hv; cases hv; exact c e
      exact ⟨ψ, List.mem_of_getElem? ((List.getElem?_set_ne ne).trans hv), a, e⟩
/-- A new phase. -/
theorem Inv.add {b I V} (M er) (hr : s.rd b ≠ none) (c : NewOk b V I (s.phs.map fun φ => (φ.b, φ.I)) s.ret) :
    Inv n { s with phs := s.phs ++ [{ b := b, I := I, M := M, er := er }], msgs := M :: s.msgs } m := by
  have ne : ∀ ψ ∈ s.phs, ψ.b = b → phNo ψ.I ≠ phNo I := fun ψ hm e x => by
    have p := (h.ph ψ hm).1
    have l : ∀ J, Shape J → J.getLastD 0 ∈ J := fun J hJ => by
      cases J with
      | nil => exact absurd hJ.2.1 (by decide)
      | cons a J => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
    have a := p.2.2.2.1; have a' := c.1.2.2.2.1
    have : I.getLastD 0 = ψ.I.getLastD 0 := by unfold phNo at x; omega
    exact c.2.2.1 (ψ.b, ψ.I) (List.mem_map_of_mem hm) e _ (l I c.1) (this ▸ l _ p)
  have get : ∀ (v : Nat) (a x : PD), (s.phs ++ [x])[v]? = some a → s.phs[v]? = some a ∨ (v = s.phs.length ∧ a = x) := fun v a x hv => by
    rw [List.getElem?_append] at hv
    split at hv
    · exact .inl hv
    · obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 hv
      simp only [List.length_cons, List.length_nil] at l
      exact .inr ⟨by omega, by simpa using e.symm⟩
  refine ⟨h.bat, h.sum, h.cap, h.ok, fun ψ hm => ?_, fun v w a d hv hw e1 e2 => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact h.ph ψ hm
    · rw [List.mem_singleton.1 hm]; exact ⟨c.1, hr, nofun⟩
  · rcases get v a _ hv with x | ⟨rfl, rfl⟩ <;> rcases get w d _ hw with y | ⟨rfl, rfl⟩
    · exact h.apart v w a d x y e1 e2
    · exact absurd e2 (ne a (List.mem_of_getElem? x) e1)
    · exact absurd e2.symm (ne d (List.mem_of_getElem? y) e1.symm)
    · rfl
  · obtain ⟨ψ, hm, a⟩ := h.tb j hj
    exact ⟨ψ, List.mem_append_left _ hm, a⟩
theorem Inv.sample {f K H} (xk d lt) (c : SampleOk n f K s.kr H (s.bats.map (·.K))) :
    Inv n { s with bats := s.bats ++ [⟨f, K, H, xk, d, lt⟩] } m := by
  obtain ⟨c1, -, rfl, -, c5, c6, c7⟩ := c
  have e := h.sum
  refine ⟨fun B hB => ?_, ?_, ?_, fun b x hx => ?_, h.ph, h.apart, h.tb⟩
  · rcases List.mem_append.1 hB with hB | hB
    · exact h.bat B hB
    · rw [List.mem_singleton.1 hB]; exact ⟨c1, rfl, c5, c6⟩
  · simp only [List.map_append, List.sum_append, List.length_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil] at e ⊢; omega
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · obtain ⟨B, a, o⟩ := h.ok b x hx
    exact ⟨B, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], o⟩
theorem Inv.ready {b B V} (c : Nat → List FP) (hb : s.bats[b]? = some B) (h0 : s.rd b = none) (ok : V.Ok B) :
    Inv n { s with rd := E2E.upd s.rd b (some (V, c)) } m ∧
    up κ { s with rd := E2E.upd s.rd b (some (V, c)) } = { up κ s with rd := E2E.upd s.rd b (some (V, c)) } := by
  have same : ∀ φ ∈ s.phs, E2E.upd s.rd b (some (V, c)) φ.b = s.rd φ.b := fun φ hm =>
    if_neg fun e : φ.b = b => (h.ph φ hm).2.1 (by rw [e]; exact h0)
  refine ⟨⟨h.bat, h.sum, h.cap, fun b' x hx => ?_, fun φ hm => ?_, h.apart, h.tb⟩, ?_⟩
  · simp only [E2E.upd] at hx
    split at hx
    · next e => cases hx; exact ⟨B, e ▸ hb, ok⟩
    · exact h.ok b' x hx
  · exact ⟨(h.ph φ hm).1, fun z => (h.ph φ hm).2.1 ((same φ hm).symm.trans z), (h.ph φ hm).2.2⟩
  · have : s.phs.map (upP κ (E2E.upd s.rd b (some (V, c)))) = s.phs.map (upP κ s.rd) := List.map_congr_left fun φ hm => by
      have : mv κ (E2E.upd s.rd b (some (V, c))) φ.b φ.I = mv κ s.rd φ.b φ.I := by funext y; unfold mv; rw [same φ hm]
      unfold upP; rw [this]
    unfold up; dsimp only; rw [this]
end

end E2E.PW.Sh
