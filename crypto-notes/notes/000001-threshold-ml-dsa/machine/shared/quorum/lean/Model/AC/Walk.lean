import Model.AC.Store
/-! Draws, nonces and sessions on the store with labels. -/
namespace E2E.AC
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.L
open E2E.SK.N hiding box_supp lift hashP_hr draw_hr nonce_hr hello_hr keys_hr first_hr ctrl_hr step_hr
open E2E.SC hiding ne_hr non_hr hello_kp notes_hr first_seen
variable {K : Kem1} {U : Setup} {named : Bool} {cd : Codec} {nk cm : Nat} {σ : SL K} {b s₀ : ISt K}

theorem hashP_hr (b : Aft s₀ σ.1) (c : PCall) : Hr (stL cd nk cm) (fun y u => Aft s₀ u.1 ∧ Tab u.1 c y) (hashP c) σ := by
  intro r hr
  have := box_supp (N.boxI_all cd true b _) hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact ⟨this.1, this.2 c _ rfl rfl⟩
theorem draw_hr (b : Aft s₀ σ.1) (p : Party) (kd nw per sd) : Hr (stL cd nk cm) (fun k u => Aft s₀ u.1 ∧ N.At u.1 k (.der (.hedge p) (.draw kd nw per sd)))
    ((getH (.hedge p)).bind fun h0 => getH (.derive h0 (.draw kd nw per sd))) σ := by
  intro r hr
  have := box_supp (p := fun r => Aft s₀ r.2 ∧ ∀ k, r.1 = .h k → N.At r.2 k (.hedge p))
    (show AllS _ (boxI cd true σ.1 (.hedge p)) from ⟨b.same, fun k e => by cases e; exact at_new _ _⟩) hr
  obtain ⟨a, t⟩ := r
  cases a <;> try exact fun b => b.elim
  next k =>
  intro r hr
  have e : boxI cd true t.1 (.derive k (.draw kd nw per sd)) = t.1.give (.der (.hedge p) (.draw kd nw per sd)) := by
    simp only [boxI]; rw [(this.2 k rfl).name]
  have := box_supp (p := fun r => Aft s₀ r.2 ∧ ∀ k', r.1 = .h k' → N.At r.2 k' (.der (.hedge p) (.draw kd nw per sd)))
    (by rw [e]; exact ⟨this.1.same, fun k e => by cases e; exact at_new _ _⟩) hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact ⟨this.1, this.2 _ rfl⟩
theorem nonce_hr (b : Aft s₀ σ.1) {k n c} (hk : N.At σ.1 k (.der n c)) (e : K.EK) (l : Nat) :
    Hr (stL cd nk cm) (fun x u => Aft s₀ u.1 ∧ Non u.1 (.der n c) e l x.y) (getBig (.eval k (.nonce e l))) σ := by
  intro r hr
  have a2 : AllS (fun r : BA K × ISt K => ∀ x, r.1 = .big x → Non r.2 (.der n c) e l x.y) (boxI cd true σ.1 (.eval k (.nonce e l))) := by
    simp only [boxI]; rw [hk.name]; dsimp only
    cases q : look σ.1.priv (.der n c, .nonce e l) with
    | some y => exact fun x z => by cases z; exact ⟨_, q, rfl⟩
    | none =>
      intro x _; (try dsimp only); split
      · exact AllS.fail _
      · exact fun y z => by cases z; exact ⟨_, by rw [look_cons, if_pos rfl], rfl⟩
  have h1 := box_supp (N.boxI_all cd true b _) hr
  have h2 := box_supp a2 hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact ⟨h1.1, h2 _ rfl⟩
theorem hello_hr (h : Aft b σ.1) (s : RWorld K) (p hd name per seed) :
    Hr (stL cd nk cm) (fun r u => Aft b u.1 ∧ ∀ P, r.2.procs = s.procs ++ [P] → Own u.1 P per seed) (rhello U s p hd name per seed) σ := by
  unfold rhello
  refine (lift (All.triv _) h).bind fun e u1 ⟨_, h1⟩ => ?_
  rw [← bind_assoc']
  refine (draw_hr h1 p _ _ _ _).bind fun dr u4 ⟨h4, a4⟩ => (lift (All.triv _) (Aft.refl h4.inv)).bind fun sv u5 ⟨_, h5⟩ =>
    (lift (All.triv _) h5).bind fun cts u7 ⟨_, h7⟩ =>
    (nonce_hr h7 (a4.aft h7) e _).bind fun z u8 ⟨h8, a8⟩ => ⟨h4.trans h8, fun P x => ?_⟩
  cases List.cons.inj (List.append_cancel_left x) with
  | intro y _ => subst y; exact ⟨e, a8⟩
theorem keys_hr (cap : Caps) (h : Aft b σ.1) (s : RWorld K) (P : RProc K) (ns cts rc) :
    Hr (stL cd nk cm) (fun o u => Aft b u.1 ∧ ∀ rid th pk rk, o = some (rid, th, pk, rk) →
      Tab u.1 (.rid P.hd P.name ((U.par P.hd).places.map ns)) rid ∧ ns P.i = P.nonce) (keysUp U cap s P ns cts rc) σ := by
  unfold keysUp
  refine (lift (All.triv _) h).bind fun _ u1 ⟨_, h1⟩ => (lift (All.triv _) h1).bind fun z u2 ⟨_, h2⟩ => ?_
  split
  · exact ⟨h2, nofun⟩
  next c =>
  refine (hashP_hr h2 _).bind fun rid u3 ⟨h3, t3⟩ => ?_
  split
  · exact fun b => b.elim
  refine (lift (p := fun o => ∀ rid' th pk rk, o = some (rid', th, pk, rk) → rid' = rid) ?_ (Aft.refl h3.inv)).mono
    fun o u ⟨a, e⟩ => ⟨h3.trans e, fun _ _ _ _ z => ⟨a _ _ _ _ z ▸ e.tab _ _ t3, (Classical.not_not.1 c).2.2⟩⟩
  exact All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ _ _ _ _ z => by cases z; rfl
attribute [local irreducible] Par.step in
theorem first_hr (cap : Caps) (h : Aft b σ.1) (s : RWorld K) {j : Nat} {P : RProc K} (hP : s.procs[j]? = some P) (hr : P.rid = none)
    (ns cts rc) : Hr (stL cd nk cm) (fun r u => Aft b u.1 ∧ ∀ X, r.2.procs[j]? = some X → RidOk U u.1 X) (rfirst U cap s j P ns cts rc) σ := by
  have lt := (List.getElem?_eq_some_iff.1 hP).1
  unfold rfirst
  refine (keys_hr cap h s P ns cts rc).bind fun o u1 ⟨h1, a⟩ => ?_
  split
  · refine ⟨h1, fun X x rid e => ?_⟩
    have x : (s.procs.set j _)[j]? = _ := x
    rw [List.getElem?_set_self lt] at x; cases x
    exact absurd (hr.symm.trans e) nofun
  next rid th pk rk =>
  obtain ⟨a1, a2⟩ := a _ _ _ _ rfl
  refine (lift (All.triv _) (Aft.refl h1.inv)).bind fun _ u2 ⟨_, h2⟩ => (lift (All.triv _) h2).bind fun _ u3 ⟨_, h3⟩ => ?_
  dsimp only
  split
  · refine ⟨h1.trans h3, fun X x rid' e => ?_⟩
    have x : (s.procs.set j _)[j]? = _ := x
    rw [List.getElem?_set_self lt] at x; cases x
    cases e; exact ⟨ns, h3.tab _ _ a1, a2⟩
  · exact fun b => b.elim
attribute [local irreducible] rhello rfirst Left in
theorem ctrl_hr (cap : Caps) (E : Env) (np : Nat) (h : N.Inv σ.1) (s₀ : RWorld K) (q : RCmd K) :
    Hr (stL cd nk cm) (fun r u => Aft σ.1 u.1 ∧ Left U s₀.procs q r.2.procs u.1) (rctrl U cap E np named s₀ q) σ := by
  unfold rctrl
  rw [← wake_procs s₀ q]
  generalize s₀.wake q = s
  have no : ∀ P : RProc K, s.procs ≠ s.procs ++ [P] := fun P e => by have := congrArg List.length e; simp at this
  by_cases c : ∃ p hd name per seed, q = .task p hd name per seed
  · obtain ⟨p, hd, name, per, seed, rfl⟩ := c
    have go : ∀ s' : RWorld K, s'.procs = s.procs → Hr (stL cd nk cm) (fun r u => Aft σ.1 u.1 ∧ Left U s.procs (.task p hd name per seed) r.2.procs u.1)
        (rhello U s' p hd name per seed) σ := fun s' e =>
      (hello_hr (Aft.refl h) s' p hd name per seed).mono fun _ _ x => ⟨x.1, .task fun P z => x.2 P (by rw [e]; exact z)⟩
    simp only [rstep]
    generalize (if hd.kind = Kind.reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = i
    split
    · exact ⟨Aft.refl h, .task fun P e => absurd e (no P)⟩
    split
    · exact fun b => b.elim
    split
    · exact go s rfl
    split
    · exact go _ rfl
    · exact ⟨Aft.refl h, .task fun P e => absurd e (no P)⟩
  by_cases c' : ∃ j ns cts rc, q = .first j ns cts rc
  · obtain ⟨j, ns, cts, rc, rfl⟩ := c'
    simp only [rstep]
    split
    · next P hP =>
      split
      · refine ⟨Aft.refl h, .first fun P' X a r x rid z => ?_⟩
        have x : s.procs[j]? = some X := x
        rw [a] at x; cases x; exact absurd (r.symm.trans z) nofun
      · next d =>
        exact (first_hr cap (Aft.refl h) s hP (by cases e : P.rid with | none => rfl | some _ => exact absurd (.inr (by rw [e]; rfl)) d)
          ns cts rc).mono fun _ _ x => ⟨x.1, .first fun _ X _ _ y => x.2 X y⟩
    · next e => exact ⟨Aft.refl h, .first fun _ _ a => by rw [e] at a; cases a⟩
  · refine (lift (All.triv _) (Aft.refl h)).mono fun _ _ x => ⟨x.2, ?_⟩
    unfold Left
    exact ⟨fun _ _ _ _ _ _ e => absurd ⟨_, _, _, _, _, e⟩ c, fun _ _ _ _ _ _ e => absurd ⟨_, _, _, _, e⟩ c'⟩

attribute [local irreducible] rctrl in
theorem step_hr (cap : Caps) (E : Env) (np : Nat) (s : RWorld K) (h : J U s σ.1) (q : RCmd K) :
    Hr (stL cd nk cm) (fun r u => Eff U named q (s.wake q) r.2 ∧ Aft σ.1 u.1 ∧ J U r.2 u.1 ∧
      ∀ P p hd name per seed, q = .task p hd name per seed → r.2.procs = s.procs ++ [P] → Own u.1 P per seed)
      (rctrl U cap E np named s q) σ :=
  (Hr.and_all (rctrl_all U cap E np named s q) (ctrl_hr cap E np h.1 s q)).mono fun r u ⟨ef, af, ow, fi⟩ =>
    ⟨ef, af, ⟨af.inv, fun X m => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 m
      rcases eff_procs ef hj with ⟨P, a, f, e⟩ | ⟨ns, cts, rc, P, e, a, z, _⟩ | ⟨_, _, _, _, z⟩
      · exact ((h.2 P (wake_procs s q ▸ a)).aft af).fix f e
      · exact fi j ns cts rc P X e (wake_procs s q ▸ a) z hj
      · exact fun rid e => absurd (z.symm.trans e) nofun⟩, ow⟩
theorem non_hr (b : Kp s₀ σ.1) {k n c} (hk : N.At σ.1 k (.der n c)) (e : K.EK) (l : Nat) :
    Hr (stL cd nk cm) (fun x u => s₀.seen ⊆ u.1.seen ∧ (∀ m e' l' y, Non u.1 m e' l' y → Non s₀ m e' l' y ∨ y = x.y) ∧
      (x.y ∈ s₀.seen → Non s₀ (.der n c) e l x.y)) (getBig (.eval k (.nonce e l))) σ := by
  intro r hr
  have a2 : AllS (fun r : BA K × ISt K => ∀ x, r.1 = .big x → s₀.seen ⊆ r.2.seen ∧
      (∀ m e' l' y, Non r.2 m e' l' y → Non s₀ m e' l' y ∨ y = x.y) ∧ (x.y ∈ s₀.seen → Non s₀ (.der n c) e l x.y))
      (boxI cd true σ.1 (.eval k (.nonce e l))) := by
    simp only [boxI]; rw [hk.name]; dsimp only
    cases q : look σ.1.priv (.der n c, .nonce e l) with
    | some y => exact fun x z => by cases z; exact ⟨b.seen, fun _ _ _ _ a => .inl (b.non _ _ _ _ a), fun _ => b.non _ _ _ _ ⟨_, q, rfl⟩⟩
    | none =>
      intro x _; (try dsimp only); split
      · exact AllS.fail _
      · next ns =>
        refine fun y z => ?_
        cases z
        refine ⟨List.Subset.trans b.seen (List.subset_cons_self _ _), fun m e' l' y ⟨z, a, d⟩ => ?_, fun h => absurd (b.seen h) ns⟩
        dsimp only at a; rw [look_cons] at a; split at a
        · cases a; exact .inr d.symm
        · exact .inl (b.non _ _ _ _ ⟨z, a, d⟩)
  have h2 := box_supp a2 hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact h2 _ rfl
theorem hello_kp {U : Setup} (h : N.Inv σ.1) (s : RWorld K) (p hd name per seed) :
    Hr (stL cd nk cm) (fun r u => σ.1.seen ⊆ u.1.seen ∧ ∀ P, r.2.procs = s.procs ++ [P] →
      (∀ m e l y, Non u.1 m e l y → Non σ.1 m e l y ∨ y = P.nonce) ∧ (P.nonce ∈ σ.1.seen → ∃ c e l, Non σ.1 (.der (.hedge p) c) e l P.nonce))
      (rhello U s p hd name per seed) σ := by
  unfold rhello
  refine (Hr.and (ne_hr (ne_getEk _) (Kp.refl _)) (lift (All.triv _) (Aft.refl h))).bind fun e u1 ⟨h1, _, g1⟩ => ?_
  rw [← bind_assoc']
  refine (Hr.and (ne_hr ((ne_getH rfl).bind fun _ => ne_getH rfl) h1) (show Hr (stL cd nk cm) (fun k u => ∃ c, N.Inv u.1 ∧ N.At u.1 k (.der (.hedge p) c)) _ u1 from
    (draw_hr g1 p _ _ _ _).mono fun _ _ x => ⟨_, x.1.inv, x.2⟩)).bind fun dr u4 ⟨k4, c, h4, a4⟩ => ?_
  refine (Hr.and (ne_hr (ne_getH rfl) k4) (lift (All.triv _) (Aft.refl h4))).bind fun sv u5 ⟨k5, _, h5⟩ => ?_
  refine (Hr.and (ne_hr (ne_each (fun j => NE.map ?_ _) _) k5) (lift (All.triv _) h5)).bind fun cts u7 ⟨k7, _, h7⟩ =>
    (non_hr k7 (a4.aft h7) e _).bind fun z u8 ⟨b1, b2, b3⟩ => ⟨b1, fun P x => ?_⟩
  · split
    · split
      · exact ne_getCt rfl
      · exact ne_fail
    · exact ne_getCt rfl
  · cases List.cons.inj (List.append_cancel_left x) with
    | intro y _ => subst y; exact ⟨b2, fun m => ⟨_, _, _, b3 m⟩⟩
theorem notes_hr : ∀ (l : List Y) {σ : SL K}, Hr (stL cd nk cm) (fun _ u => ∀ y ∈ l, y ∈ u.1.seen) (RO.each note l) σ
  | [], _ => fun _ h => nomatch h
  | a :: l, σ => by
    intro r hr
    have h1 : a ∈ r.2.1.seen := box_supp (p := fun r => a ∈ r.2.seen) (show AllS _ (boxI cd true σ.1 (.mention a)) from List.mem_cons_self) hr
    exact (Hr.and (notes_hr l) (ne_hr (ne_each ne_note l) (Kp.refl r.2.1))).bind fun _ u ⟨b, k⟩ y hy =>
      (List.mem_cons.1 hy).elim (fun e => e ▸ k.seen h1) (b y)
theorem first_seen {U : Setup} {cap : Caps} (s : RWorld K) (j : Nat) (P : RProc K) (ns cts rc) :
    Hr (stL cd nk cm) (fun _ u => ∀ i ∈ (U.par P.hd).places, ns i ∈ u.1.seen) (rfirst U cap s j P ns cts rc) σ := by
  have a : NE (rfirst U cap s j P ns cts rc) := ne_first
  unfold rfirst keysUp at a ⊢
  dsimp only at a ⊢
  rw [bind_assoc'] at a ⊢
  have key : ∀ {α β : Type} {T : BP K α} {f : α → BP K β} {σ : SL K} {p : ISt K → Prop},
      (∀ s t, Kp s t → p s → p t) → NE (T.bind f) → Hr (stL cd nk cm) (fun _ u => p u.1) T σ → Hr (stL cd nk cm) (fun _ u => p u.1) (T.bind f) σ :=
    fun {α β T f σ p} hp a b => by
      induction T generalizing σ with
      | ret x => exact (ne_hr a (Kp.refl _)).mono fun _ u k => hp _ _ k b
      | ask q k ih => exact fun r hr => ih r.1 (a.2 r.1) (b r hr)
      | coin d k ih => exact fun x => ih x (a x) (b x)
  exact key (p := fun b => ∀ i ∈ (U.par P.hd).places, ns i ∈ b.seen) (fun _ _ k h i hi => k.seen (h i hi)) a
    ((notes_hr _).mono fun _ _ h (i : Id) hi => h (ns i) (List.mem_map_of_mem hi))

end E2E.AC
