import Model.SC.Inv
namespace E2E.SC
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SK.L E2E.SK.G
variable {K : Kem1} {U : Setup} {named : Bool} {C : Clock} {c : CSt} {s t : RWorld K} {q : RCmd K} {α β : Type}

noncomputable def fil (pass : RCmd K → Prop) {α : Type} : Prog (RCmd K) (RAns K) α → Prog (RCmd K) (RAns K) α
  | .ret x => .ret x
  | .ask q k => if pass q then .ask q fun a => fil pass (k a) else fil pass (k .quiet)
  | .coin d k => .coin d fun b => fil pass (k b)
theorem fil_true (T : Prog (RCmd K) (RAns K) α) : fil (fun _ => True) T = T := by
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [fil, if_true, ih]
  | coin d k ih => simp only [fil, ih]
theorem fil_bind (pass : RCmd K → Prop) (T : Prog (RCmd K) (RAns K) α) (f : α → Prog (RCmd K) (RAns K) β) :
    fil pass (T.bind f) = (fil pass T).bind fun x => fil pass (f x) := by
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind, fil]; split <;> simp only [Prog.bind, ih]
  | coin d k ih => simp only [Prog.bind, fil, ih]
theorem via_bind {Q A Q' A' τ : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (x : τ) :
    (T.bind f).via impl x = (T.via impl x).bind fun r => (f r.1).via impl r.2 := by
  induction T generalizing x with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, via, bind_assoc', ih]
  | coin d k ih => simp only [Prog.bind, via, ih]

theorem drew_sub (c : CSt) (p d) : c.acts ⊆ (c.drew p d).acts ∧ c.hits ⊆ (c.drew p d).hits := by
  unfold CSt.drew; dsimp only; split
  · exact ⟨List.subset_cons_self _ _, List.subset_cons_self _ _⟩
  · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
theorem wake_idle (s : RWorld K) (q : RCmd K) :
    (s.wake q).idle = match q.target with | some h => s.idle.filter (· ≠ h) | none => s.idle := by cases q <;> rfl
theorem eff_idx (h : Eff U named q s t) (n1 : ∀ h, q ≠ .copy h) (n2 : ∀ p hd nm per sd, q ≠ .task p hd nm per sd) :
    t.procs.length = s.procs.length ∧ t.idle = s.idle ∧ ∀ (j : Nat) X, t.procs[j]? = some X → ∃ P, s.procs[j]? = some P ∧ L.Fix P X ∧
      (X.rid = P.rid ∨ ∃ ns cts rc, q = .first j ns cts rc ∧ P.rid = none) := by
  have sm0 : t.procs = s.procs → t.idle = s.idle → _ := fun a b =>
    (⟨by rw [a], b, fun j X m => ⟨X, a ▸ m, .refl X, .inl rfl⟩⟩ : t.procs.length = s.procs.length ∧ t.idle = s.idle ∧ ∀ (j : Nat) X,
      t.procs[j]? = some X → ∃ P, s.procs[j]? = some P ∧ L.Fix P X ∧ (X.rid = P.rid ∨ ∃ ns cts rc, q = .first j ns cts rc ∧ P.rid = none))
  have set : ∀ {h P P'}, s.procs[h]? = some P → L.Fix P P' → (P'.rid = P.rid ∨ ∃ ns cts rc, q = .first h ns cts rc ∧ P.rid = none) →
      t.procs = s.procs.set h P' → t.idle = s.idle → t.procs.length = s.procs.length ∧ t.idle = s.idle ∧ ∀ (j : Nat) X,
      t.procs[j]? = some X → ∃ P, s.procs[j]? = some P ∧ L.Fix P X ∧ (X.rid = P.rid ∨ ∃ ns cts rc, q = .first j ns cts rc ∧ P.rid = none) :=
    fun {h P P'} hP fx r a b => ⟨by rw [a, List.length_set], b, fun j X m => by
      by_cases c : h = j
      · subst c; rw [a, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1] at m; cases m; exact ⟨P, hP, fx, r⟩
      · rw [a, List.getElem?_set_ne c] at m; exact ⟨X, m, .refl X, .inl rfl⟩⟩
  cases h with
  | «same» a b => exact sm0 a b
  | approve _ _ _ _ a b => exact sm0 a b
  | copy h P e => exact absurd e (n1 h)
  | task P per seed e => exact absurd e (n2 _ _ _ _ _)
  | put _ _ _ hP sm a b => exact set hP sm.fix (.inl sm.rid) a b
  | first _ _ _ ns cts rc e hP r fx _ _ _ _ a b => exact set hP fx (.inr ⟨ns, cts, rc, e, r⟩) a b
  | emit _ _ _ _ _ _ _ hP _ fx r _ _ _ _ _ a b => exact set hP fx (.inl r) a b
  | fail _ _ _ _ _ hP _ sm _ _ _ a b => exact set hP sm.fix (.inl sm.rid) a b
  | begin _ _ _ _ _ _ _ _ _ _ hP _ fx r _ _ _ _ _ _ _ _ _ _ a b => exact set hP fx (.inl r) a b
def Gd (pass : RCmd K → Prop) (s : RWorld K) : Prop := ∀ P ∈ s.procs, ∃ per seed, pass (.task P.p P.hd P.name per seed)
theorem Gd.step {pass : RCmd K → Prop} (g : Gd pass s) (hq : pass q) (h : Eff U named q (s.wake q) t) : Gd pass t := fun X m => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 m
  have fx : ∀ P ∈ s.procs, L.Fix P X → ∃ per seed, pass (.task X.p X.hd X.name per seed) := fun P a f => by
    rw [f.1, f.2.1, f.2.2.1]; exact g P a
  rcases eff_procs h hj with ⟨P, a, f, _⟩ | ⟨_, _, _, P, _, a, _, f⟩ | ⟨per, seed, e, _⟩
  · exact fx P (wake_procs s q ▸ a) f
  · exact fx P (wake_procs s q ▸ List.mem_of_getElem? a) f
  · exact ⟨per, seed, e ▸ hq⟩

section
variable {cd : Codec} {nk cm : Nat} {kem real : Bool} {σ : (boxISys K cd nk cm kem real).σ} (cap : Caps) (E : Env) (np : Nat)
local notation "ST" => Sys.step (boxISys K cd nk cm kem real)
attribute [local irreducible] Par.step in
theorem first_tab (h : N.Inv σ.1) {j : Nat} {P : RProc K} (hP : s.procs[j]? = some P) (hr : P.rid = none) (ns cts rc) :
    Hr ST (fun r u => ∀ X rid, r.2.procs[j]? = some X → X.rid = some rid →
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
theorem seen_hr (h : N.Inv σ.1) (q : RCmd K) : Hr ST (fun r u => N.Inv u.1 → ∀ j ns cts rc P X rid hd name nl, q = .first j ns cts rc →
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
theorem other (I : CI U named C c s σ.1) (q : RCmd K) (n1 : ∀ h, q ≠ .copy h) (n2 : ∀ p hd nm per sd, q ≠ .task p hd nm per sd) {c' : CSt}
    (e1 : c'.procs = c.procs) (e2 : c'.draws = c.draws) (e3 : c'.now = c.now) (e4 : c.acts ⊆ c'.acts) (e5 : c.hits ⊆ c'.hits)
    (e6 : c'.idle = match q.target with | some h => c.idle.filter (· ≠ h) | none => c.idle)
    (act : ∀ h X, q.target = some h → c.procs[h]? = some X → c.now < X.born + C.life ∧
      (X.second = true → (X.p, c.now) ∈ c'.acts) ∧ (h ∈ c.idle → (X.p, c.now) ∈ c'.hits)) :
    Hr ST (fun r u => Eff U named q (s.wake q) r.2 ∧ CI U named C c' r.2 u.1) (rctrl U cap E np named s q) σ := by
  refine (Hr.and (step_hr cap E np s I.j q) (Hr.and (ne_hr (ne_step (s := s.wake q) np named q n2) (Kp.refl _))
    (seen_hr (s := s.wake q) cap E np I.j.1 q))).mono fun r u ⟨⟨ef, af, j, _⟩, kp, sn⟩ => ⟨ef, ?_⟩
  obtain ⟨x1, x2, x3⟩ := eff_idx ef n1 n2
  rw [wake_procs] at x1 x3 sn
  refine I.move q.target j ((I.w.wake q).step ef) ((I.r.wake q).step (fun _ _ _ _ => trivial) ef) af kp e1 e2 (Nat.le_of_eq e3.symm) e4 e5
    (by rw [e6, x2, wake_idle, I.idle.1]) (by rw [e6]; split; exact List.filter_sublist.subset; exact List.Subset.refl _)
    (fun h m n => ?_) (fun h X a b => ⟨e3, act h X a b⟩) x1 fun h X m => ?_
  · rw [e6] at n; split at n
    · next g e => rw [e]; exact congrArg some (Classical.byContradiction fun z => n (List.mem_filter.2 ⟨m, by simpa using fun y => z y.symm⟩))
    · exact absurd m n
  · obtain ⟨P, a, f, d⟩ := x3 h X m
    exact ⟨P, a, f, d.imp_right fun ⟨ns, cts, rc, e, z⟩ => ⟨by rw [e]; rfl, fun rid _ _ _ y => sn af.inv h ns cts rc P X rid _ _ _ e a z m y⟩⟩
attribute [local irreducible] rhello in
theorem task_hr (h : N.Inv σ.1) (p hd name per seed) : Hr ST (fun r u => (r = (.quiet, s) ∧ u = σ) ∨ ∃ Z n l, r.1 = .hello n l ∧
    r.2.procs = s.procs ++ [Z] ∧ r.2.idle = s.idle ∧ Z.p = p ∧ Z.hd = hd ∧ Z.rid = none ∧ σ.1.seen ⊆ u.1.seen ∧
    (∀ m e l y, Non u.1 m e l y → Non σ.1 m e l y ∨ y = Z.nonce) ∧ (Z.nonce ∈ σ.1.seen → ∃ m e l, Non σ.1 m e l Z.nonce))
    (rctrl U cap E np named s (.task p hd name per seed)) σ := by
  have go : ∀ s' : RWorld K, s'.procs = s.procs → s'.idle = s.idle → Hr ST (fun r u => (r = (.quiet, s) ∧ u = σ) ∨ ∃ Z n l, r.1 = .hello n l ∧
      r.2.procs = s.procs ++ [Z] ∧ r.2.idle = s.idle ∧ Z.p = p ∧ Z.hd = hd ∧ Z.rid = none ∧ σ.1.seen ⊆ u.1.seen ∧
      (∀ m e l y, Non u.1 m e l y → Non σ.1 m e l y ∨ y = Z.nonce) ∧ (Z.nonce ∈ σ.1.seen → ∃ m e l, Non σ.1 m e l Z.nonce))
      (rhello U s' p hd name per seed) σ := fun s' e e' => by
    have a : All (fun r => ∃ Z n l, r.1 = .hello n l ∧ r.2.procs = s'.procs ++ [Z] ∧ r.2.idle = s'.idle ∧ Z.p = p ∧ Z.hd = hd ∧ Z.rid = none)
        (rhello U s' p hd name per seed) := by
      unfold rhello
      exact All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ =>
        ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (Hr.and_all a (hello_kp h s' p hd name per seed)).mono fun r u ⟨⟨Z, n, l, a1, a2, a3, a4⟩, b1, b2⟩ =>
      .inr ⟨Z, n, l, a1, e ▸ a2, e' ▸ a3, a4.1, a4.2.1, a4.2.2, b1, b2 Z a2⟩
  show Hr ST _ (rstep U cap E np named s (.task p hd name per seed)) σ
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

variable {pass : RCmd K → Prop} (hp : ∀ q, ¬ pass q → (∃ p hd nm per sd, q = .task p hd nm per sd) ∨ ∃ p a, q = .okRun p a) (hC : 0 < C.per)
include hp hC
attribute [local irreducible] rctrl in
theorem clk_hr (I : CI U named C c s σ.1) (g : Gd pass s) (q : CCmd K) :
    Hr ST (fun r u => CI U named C r.1.2 r.2 u.1 ∧ Gd pass r.2) ((fil pass (clk C c q)).via (rctrl U cap E np named) s) σ := by
  have rf : ∀ {γ : Type} (l : List γ), l ⊆ l := List.Subset.refl
  have plain : ∀ (q' : RCmd K) (f : RAns K → RAns K) (c' : CSt), (pass q' ∨ c' = c) → (Hr ST (fun r u => Eff U named q' (s.wake q') r.2 ∧
      CI U named C c' r.2 u.1) (rctrl U cap E np named s q') σ) → Hr ST (fun r u => CI U named C r.1.2 r.2 u.1 ∧ Gd pass r.2)
      ((fil pass (.ask q' fun a => .ret (f a, c'))).via (rctrl U cap E np named) s) σ := fun q' f c' a b => by
    unfold fil; split
    · next x => exact b.bind fun r u z => ⟨z.2, g.step x z.1⟩
    · next x => exact ⟨a.resolve_left x ▸ I, g⟩
  have ps : ∀ q' : RCmd K, (∀ p hd nm per sd, q' ≠ .task p hd nm per sd) → (∀ p a, q' ≠ .okRun p a) → pass q' := fun q' a b =>
    Classical.byContradiction fun n => (hp q' n).elim (fun ⟨_, _, _, _, _, e⟩ => a _ _ _ _ _ e) fun ⟨_, _, e⟩ => b _ _ e
  cases q with
  | tick d =>
    exact ⟨I.move none I.j I.w I.r (Aft.refl I.j.1) (Kp.refl _) rfl rfl (Nat.le_add_right _ _) (rf _) (rf _) I.idle.1 (rf _)
      (fun _ m n => absurd m n) (fun _ _ e => nomatch e) rfl fun _ P a => ⟨P, a, .refl P, .inl rfl⟩, g⟩
  | base q =>
    have free : q.target = none → (∀ h, q ≠ .copy h) → (∀ p hd nm per sd, q ≠ .task p hd nm per sd) → Hr ST (fun r u =>
        CI U named C r.1.2 r.2 u.1 ∧ Gd pass r.2) ((fil pass (.ask q fun a => .ret (a, c))).via (rctrl U cap E np named) s) σ :=
      fun e n1 n2 => plain q id c (.inr rfl) (other cap E np I q n1 n2 rfl rfl rfl (rf _) (rf _) (by rw [e]) fun _ _ x => by rw [e] at x; cases x)
    have tg : ∀ h, q.target = some h → Hr ST (fun r u => CI U named C r.1.2 r.2 u.1 ∧ Gd pass r.2) ((fil pass (match c.procs[h]? with
        | none => .ret (.quiet, c)
        | some X => if X.born + C.life ≤ c.now then .ask (.drop h) fun _ => .ret (.quiet, c) else .ask q fun a => .ret (a, c.took h X))).via
          (rctrl U cap E np named) s) σ := fun h e => by
      split
      · exact ⟨I, g⟩
      · next X hX =>
        split
        · exact plain (.drop h) (fun _ => .quiet) c (.inr rfl)
            (other cap E np I (.drop h) (fun _ e => by cases e) (fun _ _ _ _ _ e => by cases e) rfl rfl rfl (rf _) (rf _) rfl fun _ _ x => nomatch x)
        · next lt =>
          have n2 : ∀ p hd nm per sd, q ≠ .task p hd nm per sd := fun _ _ _ _ _ x => by rw [x] at e; cases e
          refine plain q id _ (.inl (ps q n2 fun _ _ x => by rw [x] at e; cases e)) (other cap E np I q (fun _ x => by rw [x] at e; cases e) n2
            rfl rfl rfl ?_ ?_ (by rw [e]; rfl) fun h' X' a b => ?_)
          · unfold CSt.took; dsimp only; split; exact List.subset_cons_self _ _; exact rf _
          · unfold CSt.took; dsimp only; split; exact List.subset_cons_self _ _; exact rf _
          · cases e.symm.trans a; cases hX.symm.trans b
            exact ⟨by omega, fun y => by simp [CSt.took, y], fun y => by simp [CSt.took, y]⟩
    cases q with
    | task p hd name x seed =>
      simp only [clk]; unfold fil; split
      · next ok =>
        refine (Hr.and (step_hr cap E np s I.j _) (task_hr cap E np I.j.1 p hd name _ seed)).bind fun r u ⟨⟨ef, af, j, ow⟩, z⟩ => ?_
        rcases z with ⟨rfl, rfl⟩ | ⟨Z, n, l, z1, z2, z3, rfl, rfl, z6, z7, z8, z9⟩
        · exact ⟨I, g⟩
        rw [z1]
        refine ⟨?_, g.step ok ef⟩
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
          obtain ⟨Q, m, e⟩ := I.non _ _ _ _ a
          obtain ⟨d, h, X, a, b, pe⟩ := rep Q m e
          right
          rcases old h Q X a e with x | x
          · have : c.now < X.born + C.per := by
              have u := Nat.div_add_mod c.now C.per; have v := Nat.div_add_mod X.born C.per; have w := Nat.mod_lt c.now hC
              rw [pe] at v; omega
            exact ⟨⟨c.now, le, by omega, by simp [CSt.drew, d]⟩, c.now, by omega, by omega, by simp [CSt.drew, d]⟩
          · exact (b ▸ x).mono (drew_sub ..).1 (drew_sub ..).2
      · exact ⟨I, g⟩
    | copy h =>
      have pc : pass (.copy h) := ps _ (fun _ _ _ _ _ e => by cases e) fun _ _ e => by cases e
      simp only [clk]; unfold fil; rw [if_pos pc]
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
      refine (Hr.and_all a (Hr.and (step_hr cap E np s I.j _) (ne_hr k (Kp.refl _)))).bind fun r u ⟨a, ⟨ef, af, j, _⟩, kp⟩ => ⟨?_, g.step pc ef⟩
      have w := (I.w.wake _).step ef; have ri := (I.r.wake _).step (fun _ _ _ _ => trivial) ef
      unfold CSt.image
      cases e : s.procs[h]? with
      | none =>
        rw [e] at a; rw [List.getElem?_eq_none (I.len ▸ List.getElem?_eq_none_iff.1 e)]
        dsimp only at a ⊢; rw [a] at j w ri ⊢
        exact I.move none j w ri af kp rfl rfl (Nat.le_refl _) (rf _) (rf _) I.idle.1 (rf _)
          (fun _ m n => absurd m n) (fun _ _ e => nomatch e) rfl fun _ P a => ⟨P, a, .refl P, .inl rfl⟩
      | some P =>
        have lt : h < c.procs.length := I.len ▸ (List.getElem?_eq_some_iff.1 e).1
        have x := List.getElem?_eq_getElem lt
        rw [e] at a; rw [x]; dsimp only at a ⊢
        obtain ⟨k1, k2, ⟨sd, k3, k4⟩, _⟩ := I.own h P _ ⟨e, x⟩
        refine I.add (Z := P) j w ri af kp.seen (fun _ _ _ _ z => .inl (kp.non _ _ _ _ z)) rfl (rf _) rfl (rf _) (rf _)
          (by rw [a, I.len, I.idle.1]) (.inr rfl) (by rw [a]) ⟨k1, k2, ⟨sd, k3.aft af, k4⟩, fun _ => rfl, fun _ n => absurd List.mem_cons_self n⟩
          nofun (.inr ⟨List.mem_cons_self, List.mem_of_getElem? e⟩) fun F _ _ _ old => by have := old h P _ ⟨e, x⟩ rfl; exact this
    | first | reply | handed | fin | request | «unseal» | phase | check | free => exact tg _ rfl
    | _ => exact free rfl (fun _ e => nomatch e) fun _ _ _ _ _ e => nomatch e
theorem via_ci (T : Prog (CCmd K) (RAns K) α) (I : CI U named C c s σ.1) (g : Gd pass s) :
    Hr ST (fun r u => CI U named C r.1.2 r.2 u.1 ∧ Gd pass r.2) ((fil pass (T.via (clk C) c)).via (rctrl U cap E np named) s) σ := by
  induction T generalizing c s σ with
  | ret x => exact ⟨I, g⟩
  | coin d k ih => exact fun x => ih x I g
  | ask q k ih =>
    rw [via, fil_bind, via_bind]
    exact (clk_hr cap E np hp hC I g q).bind fun r u ⟨a, b⟩ => ih r.1.1 a b
end

theorem CI.init {b : ISt K} (h : N.Inv b) (n : b.priv = []) : CI U named C {} ({} : RWorld K) b :=
  ⟨⟨h, fun _ m => nomatch m⟩, W.init, RInv.init, rfl, ⟨rfl, fun _ m => nomatch m⟩, fun _ _ _ a => (nomatch a.1),
    fun _ _ _ _ _ _ a => (nomatch a.1), fun _ _ _ _ ⟨_, a, _⟩ => (by rw [n] at a; cases a), fun _ ⟨_, m, _⟩ => nomatch m⟩
theorem timed_le (cd : Codec) (cap : Caps) (np nk cm : Nat) (m : Dated) (hC : 0 < C.per) {pass : RCmd K → Prop}
    (hp : ∀ q, ¬ pass q → (∃ p hd nm per sd, q = .task p hd nm per sd) ∨ ∃ p a, q = .okRun p a) (A : CAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (pr : CSt → Prop)
    (h : ∀ c p hd nm per sd, pr c → pass (.task p hd nm per sd) → m.holds C (U.com hd.desc) hd.desc c) :
    rplay U cap np named (fun _ => True) (fun E => fil pass (timed C A E)) (fun E o s => if pr o.2 then fin E o.1 s else .ret false)
      (boxISys K cd nk cm true false) ≤
    rplay U cap np named (Borne U) (fun E => (fil pass (timed C A E)).map (·.1)) fin (boxISys K cd nk cm true false) := by
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  dsimp only
  rw [Prog.map, via_bind, bind_assoc', Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  have n : v.1.priv = [] := by obtain ⟨z, _, rfl⟩ := supp_map hv; rfl
  refine (via_ci cap E np hp hC (A E) (CI.init (inv_init hv) n) fun _ m => nomatch m).E_le fun x t ⟨a, b⟩ => ?_
  rw [if_pos trivial]
  exact prem_le _ _ (fun y => a.borne m fun P hP => let ⟨_, _, z⟩ := b P hP; h _ _ _ _ _ _ y z) _

end E2E.SC
