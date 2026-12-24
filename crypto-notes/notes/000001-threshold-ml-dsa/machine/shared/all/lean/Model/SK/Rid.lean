import Model.SK.Tab
import Model.SK.Eff
namespace E2E.SK.N
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.L
variable {K : Kem1} {U : Setup} {named : Bool} {s t : RWorld K}

theorem wake_eq (s : RWorld K) (q : RCmd K) : ∃ l, l ⊆ s.idle ∧ s.wake q = { s with idle := l } := by
  cases q <;> first | exact ⟨_, List.filter_sublist.subset, rfl⟩ | exact ⟨_, List.Subset.refl _, rfl⟩
theorem wake_procs (s : RWorld K) (q : RCmd K) : (s.wake q).procs = s.procs := by obtain ⟨_, _, e⟩ := wake_eq s q; rw [e]

def RidOk (U : Setup) (b : ISt K) (P : RProc K) : Prop := ∀ rid, P.rid = some rid →
  ∃ ns : Id → Y, Tab b (.rid P.hd P.name ((U.par P.hd).places.map ns)) rid ∧ ns P.i = P.nonce
def Own (b : ISt K) (P : RProc K) (per : Nat) (seed : Y) : Prop :=
  ∃ e, Non b (.der (.hedge P.p) (.draw P.hd.byte (decide (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc)) per seed)) e per P.nonce
theorem Own.aft {b b' : ISt K} {P per seed} (o : Own b P per seed) (h : Aft b b') : Own b' P per seed :=
  let ⟨e, x, a, c⟩ := o; ⟨e, x, h.priv _ _ a, c⟩
theorem RidOk.aft {b b' : ISt K} {P} (o : RidOk U b P) (h : Aft b b') : RidOk U b' P := fun rid e =>
  let ⟨ns, a, c⟩ := o rid e; ⟨ns, h.tab _ _ a, c⟩
theorem RidOk.fix {b : ISt K} {P P' : RProc K} (o : RidOk U b P) (f : L.Fix P P') (r : P'.rid = P.rid) : RidOk U b P' := by
  obtain ⟨_, a, c, d, e⟩ := f
  unfold RidOk; rw [a, c, d, e, r]; exact o

theorem eff_procs {q : RCmd K} (h : Eff U named q s t) {j : Nat} {X : RProc K} (m : t.procs[j]? = some X) :
    (∃ P ∈ s.procs, L.Fix P X ∧ X.rid = P.rid) ∨ (∃ ns cts rc P, q = .first j ns cts rc ∧ s.procs[j]? = some P ∧ P.rid = none ∧ L.Fix P X) ∨
    ∃ per seed, q = .task X.p X.hd X.name per seed ∧ t.procs = s.procs ++ [X] ∧ X.rid = none := by
  have mm := List.mem_of_getElem? m
  have same : t.procs = s.procs → ∃ P ∈ s.procs, L.Fix P X ∧ X.rid = P.rid := fun a => ⟨X, a ▸ mm, .refl X, rfl⟩
  have set : ∀ {h P P'}, s.procs[h]? = some P → L.Fix P P' → P'.rid = P.rid → t.procs = s.procs.set h P' →
      ∃ P ∈ s.procs, L.Fix P X ∧ X.rid = P.rid := fun hP fx r a =>
    (List.mem_or_eq_of_mem_set (a ▸ mm)).elim (fun x => ⟨X, x, .refl X, rfl⟩) fun x => ⟨_, List.mem_of_getElem? hP, x ▸ fx, x ▸ r⟩
  cases h with
  | same a => exact .inl (same a)
  | approve _ _ _ _ a => exact .inl (same a)
  | copy h P _ hP a =>
    exact .inl ((List.mem_append.1 (a ▸ mm)).elim (fun x => ⟨X, x, .refl X, rfl⟩) fun x =>
      ⟨P, List.mem_of_getElem? hP, List.mem_singleton.1 x ▸ .refl P, by rw [List.mem_singleton.1 x]⟩)
  | task P per seed e _ _ _ r _ _ a =>
    rcases List.mem_append.1 (a ▸ mm) with x | x
    · exact .inl ⟨X, x, .refl X, rfl⟩
    · cases List.mem_singleton.1 x; exact .inr (.inr ⟨per, seed, e, a, r⟩)
  | put _ _ _ hP sm a => exact .inl (set hP sm.fix sm.rid a)
  | first h P P' ns cts rc e hP r fx _ _ _ _ a =>
    by_cases c : h = j
    · subst c
      rw [a, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1] at m; cases m
      exact .inr (.inl ⟨ns, cts, rc, P, e, hP, r, fx⟩)
    · rw [a, List.getElem?_set_ne c] at m; exact .inl ⟨X, List.mem_of_getElem? m, .refl X, rfl⟩
  | emit _ _ _ _ _ _ _ hP _ fx r _ _ _ _ _ a => exact .inl (set hP fx r a)
  | fail _ _ _ _ _ hP _ sm _ _ _ a => exact .inl (set hP sm.fix sm.rid a)
  | begin _ _ _ _ _ _ _ _ _ _ hP _ fx r _ _ _ _ _ _ _ _ _ _ a => exact .inl (set hP fx r a)

section
variable {cd : Codec} {nk cm : Nat} {kem real : Bool} {σ : (boxISys K cd nk cm kem real).σ} {b : ISt K}
local notation "ST" => Sys.step (boxISys K cd nk cm kem real)
theorem bind_assoc' {Q A α β γ : Type} (T : Prog Q A α) (k : α → Prog Q A β) (l : β → Prog Q A γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  induction T with
  | ret a => rfl
  | ask q f ih => simp only [Prog.bind, ih]
  | coin d f ih => simp only [Prog.bind, ih]
theorem hello_hr (h : Aft b σ.1) (s : RWorld K) (p hd name per seed) :
    Hr ST (fun r u => Aft b u.1 ∧ ∀ P, r.2.procs = s.procs ++ [P] → Own u.1 P per seed) (rhello U s p hd name per seed) σ := by
  unfold rhello
  refine (lift (All.triv _) h).bind fun e u1 ⟨_, h1⟩ => ?_
  rw [← bind_assoc']
  refine (draw_hr h1 p _ _ _ _).bind fun dr u4 ⟨h4, a4⟩ => (lift (All.triv _) (Aft.refl h4.inv)).bind fun sv u5 ⟨_, h5⟩ =>
    (lift (All.triv _) h5).bind fun cts u7 ⟨_, h7⟩ =>
    (nonce_hr h7 (a4.aft h7) e _).bind fun z u8 ⟨h8, a8⟩ => ⟨h4.trans h8, fun P x => ?_⟩
  cases List.cons.inj (List.append_cancel_left x) with
  | intro y _ => subst y; exact ⟨e, a8⟩
theorem keys_hr (cap : Caps) (h : Aft b σ.1) (s : RWorld K) (P : RProc K) (ns cts rc) :
    Hr ST (fun o u => Aft b u.1 ∧ ∀ rid th pk rk, o = some (rid, th, pk, rk) →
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
    (ns cts rc) : Hr ST (fun r u => Aft b u.1 ∧ ∀ X, r.2.procs[j]? = some X → RidOk U u.1 X) (rfirst U cap s j P ns cts rc) σ := by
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
def Left (U : Setup) (l : List (RProc K)) (q : RCmd K) (l' : List (RProc K)) (u : ISt K) : Prop :=
  (∀ P p hd name per seed, q = .task p hd name per seed → l' = l ++ [P] → Own u P per seed) ∧
    ∀ j ns cts rc P X, q = .first j ns cts rc → l[j]? = some P → P.rid = none → l'[j]? = some X → RidOk U u X
theorem Left.task {l l' : List (RProc K)} {u : ISt K} {p hd name per seed} (h : ∀ P, l' = l ++ [P] → Own u P per seed) :
    Left U l (.task p hd name per seed) l' u := ⟨fun P _ _ _ _ _ y z => by cases y; exact h P z, fun _ _ _ _ _ _ e => nomatch e⟩
theorem Left.first {l l' : List (RProc K)} {u : ISt K} {j ns cts rc} (h : ∀ P X, l[j]? = some P → P.rid = none → l'[j]? = some X → RidOk U u X) :
    Left U l (.first j ns cts rc) l' u := ⟨fun _ _ _ _ _ _ e => (nomatch e), fun _ _ _ _ P X e => by cases e; exact h P X⟩
attribute [local irreducible] rhello rfirst Left in
theorem ctrl_hr (cap : Caps) (E : Env) (np : Nat) (h : Inv σ.1) (s₀ : RWorld K) (q : RCmd K) :
    Hr ST (fun r u => Aft σ.1 u.1 ∧ Left U s₀.procs q r.2.procs u.1) (rctrl U cap E np named s₀ q) σ := by
  unfold rctrl
  rw [← wake_procs s₀ q]
  generalize s₀.wake q = s
  have no : ∀ P : RProc K, s.procs ≠ s.procs ++ [P] := fun P e => by have := congrArg List.length e; simp at this
  by_cases c : ∃ p hd name per seed, q = .task p hd name per seed
  · obtain ⟨p, hd, name, per, seed, rfl⟩ := c
    have go : ∀ s' : RWorld K, s'.procs = s.procs → Hr ST (fun r u => Aft σ.1 u.1 ∧ Left U s.procs (.task p hd name per seed) r.2.procs u.1)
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

def J (U : Setup) (s : RWorld K) (b : ISt K) : Prop := Inv b ∧ ∀ P ∈ s.procs, RidOk U b P
attribute [local irreducible] rctrl in
theorem step_hr (cap : Caps) (E : Env) (np : Nat) (s : RWorld K) (h : J U s σ.1) (q : RCmd K) :
    Hr ST (fun r u => Eff U named q (s.wake q) r.2 ∧ Aft σ.1 u.1 ∧ J U r.2 u.1 ∧
      ∀ P p hd name per seed, q = .task p hd name per seed → r.2.procs = s.procs ++ [P] → Own u.1 P per seed)
      (rctrl U cap E np named s q) σ :=
  (Hr.and_all (rctrl_all U cap E np named s q) (ctrl_hr cap E np h.1 s q)).mono fun r u ⟨ef, af, ow, fi⟩ =>
    ⟨ef, af, ⟨af.inv, fun X m => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 m
      rcases eff_procs ef hj with ⟨P, a, f, e⟩ | ⟨ns, cts, rc, P, e, a, z, _⟩ | ⟨_, _, _, _, z⟩
      · exact ((h.2 P (wake_procs s q ▸ a)).aft af).fix f e
      · exact fi j ns cts rc P X e (wake_procs s q ▸ a) z hj
      · exact fun rid e => absurd (z.symm.trans e) nofun⟩, ow⟩
end

end E2E.SK.N
