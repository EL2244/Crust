import Model.AC.Inv
/-! One command of the parties, beside the clock. -/
namespace E2E.AC
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.L E2E.SK.G
open E2E.SK.N hiding box_supp lift hashP_hr draw_hr nonce_hr hello_hr keys_hr first_hr ctrl_hr step_hr
open E2E.SC hiding ne_hr non_hr hello_kp notes_hr first_seen first_tab seen_hr other task_hr
variable {K : Kem1} {G : List Party} {U : Setup} {named : Bool} {C : Clock} {c : CSt} {s : RWorld K} {cd : Codec} {nk cm : Nat} {σ : SL K}
  (cap : Caps) (E : Env) (np : Nat)

attribute [local irreducible] Par.step in
theorem first_tab (h : N.Inv σ.1) {j : Nat} {P : RProc K} (hP : s.procs[j]? = some P) (hr : P.rid = none) (ns cts rc) :
    Hr (stL cd nk cm) (fun r u => ∀ X rid, r.2.procs[j]? = some X → X.rid = some rid →
      Tab u.1 (.rid P.hd P.name ((U.par P.hd).places.map ns)) rid) (rfirst U cap s j P ns cts rc) σ := by
  have lt := (List.getElem?_eq_some_iff.1 hP).1
  unfold rfirst
  refine (keys_hr cap (Aft.refl h) s P ns cts rc).bind fun o u1 ⟨h1, a⟩ => ?_
  split
  · intro X rid x e
    have x : (s.procs.set j _)[j]? = _ := x
    rw [List.getElem?_set_self lt] at x; cases x
    exact absurd (hr.symm.trans e) nofun
  next rid th pk rk =>
  obtain ⟨a1, _⟩ := a _ _ _ _ rfl
  refine (lift (All.triv _) (Aft.refl h1.inv)).bind fun _ u2 ⟨_, h2⟩ => (lift (All.triv _) h2).bind fun _ u3 ⟨_, h3⟩ => ?_
  dsimp only
  split
  · intro X rid' x e
    have x : (s.procs.set j _)[j]? = _ := x
    rw [List.getElem?_set_self lt] at x; cases x
    cases e; exact h3.tab _ _ a1
  · exact fun b => b.elim
attribute [local irreducible] rfirst in
theorem seen_hr (h : N.Inv σ.1) (q : RCmd K) : Hr (stL cd nk cm) (fun r u => N.Inv u.1 → ∀ j ns cts rc P X rid hd name nl, q = .first j ns cts rc →
    s.procs[j]? = some P → P.rid = none → r.2.procs[j]? = some X → X.rid = some rid → Tab u.1 (.rid hd name nl) rid →
    ∀ y ∈ nl, y ∈ u.1.seen) (rstep U cap E np named s q) σ := by
  by_cases c : ∃ j ns cts rc, q = .first j ns cts rc
  · obtain ⟨j, ns, cts, rc, rfl⟩ := c
    simp only [rstep]
    split
    · next P hP =>
      split
      · intro _ _ _ _ _ P' X rid _ _ _ e a r x z; cases e
        have x : s.procs[j]? = some X := x
        rw [a] at x; cases x; exact absurd (r.symm.trans z) nofun
      · next d =>
        have r : P.rid = none := by cases e : P.rid with | none => rfl | some _ => exact absurd (.inr (by rw [e]; rfl)) d
        refine (Hr.and (first_tab cap h hP r ns cts rc) (first_seen s j P ns cts rc)).mono
          fun r u ⟨a, b⟩ iv _ _ _ _ _ X rid _ _ _ e _ _ x z tb y hy => ?_
        cases e
        have := iv.pinj _ _ _ tb (a X rid x z)
        injection this with _ _ e3
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (e3 ▸ hy); exact b i hi
    · next e => intro _ _ _ _ _ _ _ _ _ _ _ e' a; cases e'; rw [e] at a; cases a
  · exact (lift (All.triv _) (Aft.refl h)).mono fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ e => absurd ⟨_, _, _, _, e⟩ c
theorem other (I : CJ G U named C c s σ.1) (q : RCmd K) (n1 : ∀ h, q ≠ .copy h) (n2 : ∀ p hd nm per sd, q ≠ .task p hd nm per sd) {c' : CSt}
    (e1 : c'.procs = c.procs) (e2 : c'.draws = c.draws) (e3 : c'.now = c.now) (e4 : c.acts ⊆ c'.acts) (e5 : c.hits ⊆ c'.hits)
    (e6 : c'.idle = match q.target with | some h => c.idle.filter (· ≠ h) | none => c.idle)
    (act : ∀ h X, q.target = some h → c.procs[h]? = some X → c.now < X.born + C.life ∧
      (X.second = true → (X.p, c.now) ∈ c'.acts) ∧ (h ∈ c.idle → (X.p, c.now) ∈ c'.hits)) :
    Hr (stL cd nk cm) (fun r u => Eff U named q (s.wake q) r.2 ∧ CJ G U named C c' r.2 u.1) (rctrl U cap E np named s q) σ := by
  refine (Hr.and (step_hr cap E np s I.j q) (Hr.and (ne_hr (ne_step (s := s.wake q) np named q n2) (Kp.refl _))
    (seen_hr (s := s.wake q) cap E np I.j.1 q))).mono fun r u ⟨⟨ef, af, j, _⟩, kp, sn⟩ => ⟨ef, ?_⟩
  obtain ⟨x1, x2, x3⟩ := eff_idx ef n1 n2
  rw [wake_procs] at x1 x3 sn
  refine I.move q.target j ((I.w.wake q).step ef) ((I.r.wake q).step (fun _ _ _ _ => trivial) ef) af (kq_of kp) e1 e2 (Nat.le_of_eq e3.symm) e4 e5
    (by rw [e6, x2, wake_idle, I.idle.1]; rfl) (by rw [e6]; split; exact List.filter_sublist.subset; exact List.Subset.refl _)
    (fun h m n => ?_) (fun h X a b => ⟨e3, act h X a b⟩) x1 fun h X m => ?_
  · rw [e6] at n; split at n
    · next g e => rw [e]; exact congrArg some (Classical.byContradiction fun z => n (List.mem_filter.2 ⟨m, by simpa using fun y => z y.symm⟩))
    · exact absurd m n
  · obtain ⟨P, a, f, d⟩ := x3 h X m
    exact ⟨P, a, f, d.imp_right fun ⟨ns, cts, rc, e, z⟩ => ⟨by rw [e]; rfl, fun rid _ _ _ y => sn af.inv h ns cts rc P X rid _ _ _ e a z m y⟩⟩
attribute [local irreducible] rhello in
theorem task_hr (h : N.Inv σ.1) (p hd name per seed) : Hr (stL cd nk cm) (fun r u => (r = (.quiet, s) ∧ u = σ) ∨ ∃ Z n l, r.1 = .hello n l ∧
    r.2.procs = s.procs ++ [Z] ∧ r.2.idle = s.idle ∧ Z.p = p ∧ Z.hd = hd ∧ Z.rid = none ∧ σ.1.seen ⊆ u.1.seen ∧
    (∀ m e l y, Non u.1 m e l y → Non σ.1 m e l y ∨ y = Z.nonce) ∧ (Z.nonce ∈ σ.1.seen → ∃ d e l, Non σ.1 (.der (.hedge p) d) e l Z.nonce))
    (rctrl U cap E np named s (.task p hd name per seed)) σ := by
  have go : ∀ s' : RWorld K, s'.procs = s.procs → s'.idle = s.idle → Hr (stL cd nk cm) (fun r u => (r = (.quiet, s) ∧ u = σ) ∨ ∃ Z n l, r.1 = .hello n l ∧
      r.2.procs = s.procs ++ [Z] ∧ r.2.idle = s.idle ∧ Z.p = p ∧ Z.hd = hd ∧ Z.rid = none ∧ σ.1.seen ⊆ u.1.seen ∧
      (∀ m e l y, Non u.1 m e l y → Non σ.1 m e l y ∨ y = Z.nonce) ∧ (Z.nonce ∈ σ.1.seen → ∃ d e l, Non σ.1 (.der (.hedge p) d) e l Z.nonce))
      (rhello U s' p hd name per seed) σ := fun s' e e' => by
    have a : All (fun r => ∃ Z n l, r.1 = .hello n l ∧ r.2.procs = s'.procs ++ [Z] ∧ r.2.idle = s'.idle ∧ Z.p = p ∧ Z.hd = hd ∧ Z.rid = none)
        (rhello U s' p hd name per seed) := by
      unfold rhello
      exact All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ =>
        ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (Hr.and_all a (hello_kp h s' p hd name per seed)).mono fun r u ⟨⟨Z, n, l, a1, a2, a3, a4⟩, b1, b2⟩ =>
      .inr ⟨Z, n, l, a1, e ▸ a2, e' ▸ a3, a4.1, a4.2.1, a4.2.2, b1, b2 Z a2⟩
  show Hr (stL cd nk cm) _ (rstep U cap E np named s (.task p hd name per seed)) σ
  simp only [rstep]
  generalize (if hd.kind = Kind.reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = i
  split
  · exact .inl ⟨rfl, rfl⟩
  split
  · exact fun b => b.elim
  split
  · exact go s rfl rfl
  split
  · exact go _ rfl rfl
  · exact .inl ⟨rfl, rfl⟩
attribute [local irreducible] rctrl in
theorem task_step (hC : 0 < C.per) (I : CJ G U named C c s σ.1) {p} (hp : p ∉ G) (hd name seed) :
    Hr (stL cd nk cm) (fun r u => Eff U named (.task p hd name (c.now / C.per) seed) (s.wake (.task p hd name (c.now / C.per) seed)) r.2 ∧
      CJ G U named C (match r.1 with
        | .hello .. => c.drew p (p, hd.byte, decide (hd.kind = .reshare ∧ p.1 = hd.newDesc), c.now / C.per, seed) | _ => c) r.2 u.1)
      (rctrl U cap E np named s (.task p hd name (c.now / C.per) seed)) σ := by
  refine (Hr.and (step_hr cap E np s I.j _) (task_hr cap E np I.j.1 p hd name _ seed)).mono fun r u ⟨⟨ef, af, j, ow⟩, z⟩ => ⟨ef, ?_⟩
  rcases z with ⟨rfl, rfl⟩ | ⟨Z, n, l, z1, z2, z3, rfl, rfl, z6, z7, z8, z9⟩
  · exact I
  rw [z1]
  have o := ow Z _ _ _ _ _ rfl z2
  have rep : ∀ Q ∈ s.procs, Q.nonce = Z.nonce → drawOf Z (c.now / C.per) seed ∈ c.draws ∧ ∃ h X, At2 c s h Q X ∧ X.p = Z.p ∧
      X.born / C.per = c.now / C.per := fun Q m e => by
    obtain ⟨h, hh⟩ := List.mem_iff_getElem?.1 m
    have lt : h < c.procs.length := I.len ▸ (List.getElem?_eq_some_iff.1 hh).1
    have a : At2 c s h Q _ := ⟨hh, List.getElem?_eq_getElem lt⟩
    obtain ⟨k1, _, ⟨sd, k3, k4⟩, _⟩ := I.own h Q _ a
    have y := own_eq af.inv (k3.aft af) o e
    refine ⟨y ▸ k4, h, _, a, k1.trans (congrArg (·.1) y), congrArg (·.2.2.2.1) y⟩
  have nl : c.procs.length ∉ c.idle := fun m => Nat.lt_irrefl _ (I.idle.2 _ m)
  refine I.add (c' := c.drew Z.p (drawOf Z (c.now / C.per) seed)) j ((I.w.wake _).step ef)
    ((I.r.wake _).step (fun _ _ _ _ => trivial) ef) af z7 z8 rfl (List.subset_cons_self _ _) rfl (drew_sub ..).1 (drew_sub ..).2 (I.idle.1.trans z3.symm) (.inl rfl) z2
    ⟨rfl, Nat.le_refl _, ⟨seed, o, List.mem_cons_self⟩, fun m => absurd m nl, fun y _ => ⟨c.now, Nat.le_refl _, Nat.le_refl _, ?_⟩⟩
    (fun y Q m e => by simpa using (of_decide_eq_false y) (rep Q m e).1) (.inl z6) fun F le l0 sn old => ?_
  · simp [CSt.drew, of_decide_eq_true y]
  · obtain ⟨_, _, _, a⟩ := z9 sn
    obtain ⟨Q, m, e⟩ := (I.non _ _ _ _ a).resolve_left fun x => hp (x _ _ rfl)
    obtain ⟨d, h, X, a, b, pe⟩ := rep Q m e
    right
    rcases old h Q X a e with x | x
    · have : c.now < X.born + C.per := by
        have u := Nat.div_add_mod c.now C.per; have v := Nat.div_add_mod X.born C.per; have w := Nat.mod_lt c.now hC
        rw [pe] at v; omega
      exact ⟨⟨c.now, le, by omega, by simp [CSt.drew, d]⟩, c.now, by omega, by omega, by simp [CSt.drew, d]⟩
    · exact (b ▸ x).mono (drew_sub ..).1 (drew_sub ..).2
attribute [local irreducible] rctrl in
theorem copy_step (I : CJ G U named C c s σ.1) (h : Nat) : Hr (stL cd nk cm)
    (fun r u => Eff U named (.copy h) (s.wake (.copy h)) r.2 ∧ CJ G U named C (c.image h) r.2 u.1) (rctrl U cap E np named s (.copy h)) σ := by
  have rf : ∀ {γ : Type} (l : List γ), l ⊆ l := List.Subset.refl
  have a : All (fun r => r.2 = match s.procs[h]? with
      | some P => { s with procs := s.procs ++ [P], idle := s.procs.length :: s.idle } | none => s)
      (rctrl U cap E np named s (.copy h)) := by
    unfold rctrl; rw [show s.wake (.copy h) = s from rfl]; simp only [rstep]
    cases s.procs[h]? with
    | none => rfl
    | some P =>
      dsimp only
      by_cases z : np ≤ s.procs.length
      · rw [if_pos z]; exact All.fail _
      · rw [if_neg z]; exact rfl
  have k : NE (rctrl U cap E np named s (.copy h)) := by unfold rctrl; exact ne_step np named _ fun _ _ _ _ _ e => nomatch e
  refine (Hr.and_all a (Hr.and (step_hr cap E np s I.j _) (ne_hr k (Kp.refl _)))).mono fun r u ⟨a, ⟨ef, af, j, _⟩, kp⟩ => ⟨ef, ?_⟩
  have w := (I.w.wake _).step ef; have ri := (I.r.wake _).step (fun _ _ _ _ => trivial) ef
  unfold CSt.image
  cases e : s.procs[h]? with
  | none =>
    rw [e] at a; rw [List.getElem?_eq_none (I.len ▸ List.getElem?_eq_none_iff.1 e)]
    dsimp only at a ⊢; rw [a] at j w ri ⊢
    exact I.move none j w ri af (kq_of kp) rfl rfl (Nat.le_refl _) (rf _) (rf _) I.idle.1 (rf _)
      (fun _ m n => absurd m n) (fun _ _ e => nomatch e) rfl fun _ P a => ⟨P, a, .refl P, .inl rfl⟩
  | some P =>
    have lt : h < c.procs.length := I.len ▸ (List.getElem?_eq_some_iff.1 e).1
    have x := List.getElem?_eq_getElem lt
    rw [e] at a; rw [x]; dsimp only at a ⊢
    obtain ⟨k1, k2, ⟨sd, k3, k4⟩, _⟩ := I.own h P _ ⟨e, x⟩
    refine I.add (Z := P) j w ri af kp.seen (fun _ _ _ _ z => .inl (kp.non _ _ _ _ z)) rfl (rf _) rfl (rf _) (rf _)
      (by rw [a, I.len, I.idle.1]) (.inr rfl) (by rw [a]) ⟨k1, k2, ⟨sd, k3.aft af, k4⟩, fun _ => rfl, fun _ n => absurd List.mem_cons_self n⟩
      nofun (.inr ⟨List.mem_cons_self, List.mem_of_getElem? e⟩) fun F _ _ _ old => by have := old h P _ ⟨e, x⟩ rfl; exact this

end E2E.AC
