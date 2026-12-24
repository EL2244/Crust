import LargeTables.Proof.Engine.Shift.Apart

/-! What a shift of the table keeps. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Program
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {z : Pub G} {τ : Log G} {rid : G.Dg} {Pr : G.Program}

/-- A map that is one to one keeps the uniform distribution. -/
theorem mean_inj {Ω : Type} [Fintype Ω] [Nonempty Ω] {Φ : Ω → Ω} (h : Injective Φ) (g : Ω → ℝ≥0∞) : mean (unif Ω) (fun ω => g (Φ ω)) = mean (unif Ω) g :=
  mean_unif_equiv (Equiv.ofBijective Φ (Finite.injective_iff_bijective.1 h)) g

/-- The data of a shift on a name with a run. -/
structure Shifted (C C' : Finset G.H) (X : G.Profile) (η : ℝ) (z : Pub G) (τ : Log G) (rid : G.Dg) (Pr : G.Program) (a b : Bool) (t s : G.Table)
    (B : G.H → G.Drafts) (e : G.H → Givens G) (δ : G.H → G.Priv) (l₁ : G.H) : Prop where
  given : Given G C C' X η
  facts : Facts C X z τ
  kept : Tests.Kept C z τ
  named : ∃ j, ∃ p ∈ z.past rid j, p.L.prog = Pr
  honest : l₁ ∉ C
  base : Ground C C' Pr ((z.last rid Pr).points C C' a t) B e δ
  modes : Modes C' z rid e a b δ
  hidden : s.Hidden C C'
  meets : Meets z rid s (shiftOf C C' z rid Pr ((z.last rid Pr).points C C' a t) B e δ l₁)

section
variable {a b : Bool} {t s : G.Table} {B : G.H → G.Drafts} {e : G.H → Givens G} {δ : G.H → G.Priv} {l₁ : G.H}
theorem rules_of (g : Given G C C' X η) (F : Facts C X z τ) (named : ∃ j, ∃ p ∈ z.past rid j, p.L.prog = Pr) : Pr.Good ∧ Pr.Shifts C' := by
  obtain ⟨j, p, hp, rfl⟩ := named
  obtain ⟨n, a, -, -, ok, -⟩ := Tests.past_ok F hp
  obtain ⟨x, y, hx, e, -⟩ := ok.named.2
  exact e ▸ ⟨(g.profile x y hx).1, (g.profile x y hx).2.1⟩
/-- The streams that the shift adds under the name. -/
theorem shiftOf_deal (g : Given G C C' X η) (F : Facts C X z τ) (named : ∃ j, ∃ p ∈ z.past rid j, p.L.prog = Pr) {y} (h : Ground C C' Pr y B e δ) :
    let u := (shiftOf C C' z rid Pr y B e δ l₁).deal rid
    (∀ k, ¬ Disjoint (G.members k) C' → u k = 0) ∧ ∀ j, Pr.list rid j (u, δ j) = 0 ∧ Pr.Agree (Pr.draft rid j (u, δ j)) (full C C' z rid Pr y B e j) := by
  simp only [shiftOf, Pi.single_eq_same]
  exact epsilon_spec ((rules_of g F named).2 rid _ δ (fun j hj => ⟨full_zero h hj, (h.zero j hj).2.1⟩) (full_words g.ok g.card (rules_of g F named).1 h))
/-- The shift on one name is hidden, meets itself, and is zero on the labels of other names. -/
theorem shiftOf_hidden (g : Given G C C' X η) (F : Facts C X z τ) (named : ∃ j, ∃ p ∈ z.past rid j, p.L.prog = Pr) {y} (h : Ground C C' Pr y B e δ) (hl : l₁ ∉ C) :
    (shiftOf C C' z rid Pr y B e δ l₁).Hidden C C' where
  deal r k hk := by
    by_cases c : r = rid
    · subst c; exact (shiftOf_deal g F named h).1 k hk
    · simp only [shiftOf, Pi.single_eq_of_ne c, Pi.zero_apply]
  mac _ _ _ _ _ := rfl
  list _ _ _ _ _ := rfl
  pad r x hx := by
    refine ⟨?_, funext fun i => solve_quiet (spare_honest hl _ _ _) _ hx, solve_quiet (spare_honest hl _ _ _) _ hx⟩
    by_cases c : r = rid
    · subst c; simp only [shiftOf, Pi.single_eq_same]; exact solve_quiet hl _ hx
    · simp only [shiftOf, Pi.single_eq_of_ne c, Pi.zero_apply]
theorem shiftOf_meets {y} : Meets z rid (shiftOf C C' z rid Pr y B e δ l₁) (shiftOf C C' z rid Pr y B e δ l₁) := ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
theorem shiftOf_apart (F : Facts C X z τ) {y} {rid' : G.Dg} (ne : rid' ≠ rid) : Meets z rid' (shiftOf C C' z rid Pr y B e δ l₁) 0 := by
  refine ⟨Pi.single_eq_of_ne ne _, Pi.single_eq_of_ne ne _, ⟨rfl, rfl⟩, fun j p hp i _ => ?_⟩
  have no (k i' l) : ¬ z.Sent rid k i' (p.digest i) l := fun ⟨p', hp', _, e⟩ => ne (F.digest_rid hp hp' e.symm)
  exact ⟨funext₂ fun x i' => solve_zero _ (fun l _ => if_neg (no _ _ l)) x, funext fun x => solve_zero _ (fun l _ => if_neg (no _ _ l)) x⟩
/-- A sum of shifts, one for each name. -/
theorem sum_meets {f : G.Dg → G.Table} (h : ∀ r r', r' ≠ r → Meets z r' (f r) 0) (m : ∀ r, (f r).mac = 0 ∧ (f r).list = 0) (rid : G.Dg) :
    Meets z rid (∑ r, f r) (f rid) := by
  obtain ⟨a, b, c, d, l, k⟩ := Table.sum_parts univ f
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun j p hp i hi => ⟨?_, ?_⟩⟩
  · rw [a, Finset.sum_apply, sum_eq_single rid (fun r _ ne => (h r rid ne.symm).deal) (by simp)]
  · rw [d, Finset.sum_apply, sum_eq_single rid (fun r _ ne => (h r rid ne.symm).pad) (by simp)]
  · rw [b]; exact sum_eq_zero fun r _ => (m r).1
  · rw [c]; exact sum_eq_zero fun r _ => (m r).2
  · rw [l, Finset.sum_apply, sum_eq_single rid (fun r _ ne => ((h r rid ne.symm).late j p hp i hi).1) (by simp)]
  · rw [k, Finset.sum_apply, sum_eq_single rid (fun r _ ne => ((h r rid ne.symm).late j p hp i hi).2) (by simp)]
theorem sum_hidden {f : G.Dg → G.Table} (h : ∀ r, (f r).Hidden C C') : (∑ r, f r).Hidden C C' := by
  obtain ⟨a, b, c, d, l, k⟩ := Table.sum_parts univ f
  refine ⟨fun g x hx => ?_, fun u g i j hx => ?_, fun u g i j hx => ?_, fun g x hx => ⟨?_, ?_, ?_⟩⟩
  · simp only [a, Finset.sum_apply]; exact sum_eq_zero fun r _ => (h r).deal g x hx
  · simp only [b, Finset.sum_apply]; exact sum_eq_zero fun r _ => (h r).mac u g i j hx
  · rw [c, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]; exact sum_eq_zero fun r _ => (h r).list u g i j hx
  · rw [d, Finset.sum_apply, Finset.sum_apply]; exact sum_eq_zero fun r _ => ((h r).pad g x hx).1
  · rw [l, Finset.sum_apply, Finset.sum_apply]; exact sum_eq_zero fun r _ => ((h r).pad g x hx).2.1
  · rw [k, Finset.sum_apply, Finset.sum_apply]; exact sum_eq_zero fun r _ => ((h r).pad g x hx).2.2
/-- A change that is zero on the labels of a name moves no answer there. -/
theorem answer_apart (F : Facts C X z τ) (m : Meets z rid s 0) (fake moved : Bool) {ω : Omega G} {r : G.Dg → G.Ver} (hr : r rid = ω.2 rid)
    {q : Peek G} {j p} (hq : (Tests.snapOf q).runs j = some p) (hp : p.L.rid = rid) (before : (Tests.snapOf q).Before z rid)
    (who : ∀ j p S, q.who = some (j, p, S) → S.runs j = some p ∧ p.L.rid = rid) : answer C C' fake moved (ω.1 + s, r) q = answer C C' fake moved ω q := by
  have pts (a) := Snap.Before.points (C' := C') F before m.deal a ω.1
  have near {j p S} (w : q.who = some (j, p, S)) (e : Tests.snapOf q = S) :
      Near (S.table C C' (ω.1 + s)) (S.table C C' ω.1) (p.as C' fake j).rid (p.as C' fake j).now := by
    obtain ⟨p', hp', le, e', -⟩ := before j p (e ▸ (who j p S w).1)
    rw [as_rid, as_now, (who j p S w).2, e']
    exact m.near F hp' le _ _
  cases q with
  | send j p S =>
    have n := near rfl rfl
    simp only [Tests.snapOf] at pts
    simp only [answer, message, n.message, Snap.values, pts, (who j p S rfl).2, hr]
  | test j p S e => simp only [answer, (near rfl rfl).tests]
  | first Pr S y =>
    simp only [Tests.snapOf] at pts
    have v (a) : S.vectors C C' a (ω.1 + s) = S.vectors C C' a ω.1 := by unfold Snap.vectors; rw [pts]
    have u : S.shift C C' (ω.1 + s) Pr = S.shift C C' ω.1 Pr := by unfold Snap.shift; rw [pts]
    simp only [answer, v, u]
  | result j p S y =>
    have n := (near rfl rfl).deal
    rw [as_rid] at n
    have : p.L.outs (S.table C C' (ω.1 + s)) j = p.L.outs (S.table C C' ω.1) j := by funext ρ x; simp only [Live.outs, points_near n]
    simp only [answer, this]

variable (h : Shifted C C' X η z τ rid Pr a b t s B e δ l₁)
include h
theorem Shifted.good : Pr.Good := (rules_of h.given h.facts h.named).1
theorem Shifted.prog_eq {j p} (hp : z.past rid j = some p) : p.L.prog = Pr := let ⟨_, _, hq, e⟩ := h.named; (h.facts.one rid _ _ _ _ hp hq).trans e
theorem Shifted.table : (z.last rid Pr).table C C' (t + s) = (z.last rid Pr).table C C' t + s := Table.mix_add h.hidden _ _
theorem Shifted.deal (j : G.H) : Pr.list rid j (s.deal rid, δ j) = 0 ∧
    Pr.Agree (Pr.draft rid j (s.deal rid, δ j)) (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j) := by
  rw [h.meets.deal]; exact (shiftOf_deal h.given h.facts h.named h.base).2 j
/-- The streams and private values of a run after the shift. -/
theorem Shifted.input {j p} (hp : z.past rid j = some p) (k : ℕ) :
    (((z.last rid Pr).table C C' (t + s)).deal rid, ((p.upto k).as C' b j).priv) =
      (((z.last rid Pr).table C C' t).deal rid, ((p.upto k).as C' a j).priv) + (s.deal rid, δ j) := by
  have m := (h.modes j p hp).1
  rw [h.table]
  refine Prod.ext rfl ?_
  cases a <;> cases b <;> exact m
theorem Shifted.drafts {j p} (hp : z.past rid j = some p) (k : ℕ) : ((p.upto k).as C' b j).drafts ((z.last rid Pr).table C C' (t + s)) j =
    ((p.upto k).as C' a j).drafts ((z.last rid Pr).table C C' t) j + Pr.draft rid j (s.deal rid, δ j) := by
  obtain ⟨-, -, -, -, -, r⟩ := Tests.past_ok h.facts hp
  have e1 : (p.upto k).L.prog = Pr := (h.prog_eq hp :)
  have e2 : (p.upto k).L.rid = rid := r
  simp only [Live.drafts, as_prog, as_rid, e1, e2, h.input hp k, map_add]
/-- The whole change of drafts consists of words that vanish on C'. -/
theorem Shifted.words : (∀ j ∈ C', full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j = 0) ∧
    Pr.Words (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e) δ :=
  ⟨fun _ hj => full_zero h.base hj, full_words h.given.ok h.given.card h.good h.base⟩
/-- The change of points fits, and vanishes on C'. -/
theorem Shifted.fit : let D := full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e
    Fit (Pr.Stands Pr.depth) univ (fun j => Pr.moved (D j) (e j)) (slid Pr e D) ∧ ∀ j ∈ C', Pr.moved (D j) (e j) = 0 :=
  ⟨full_fit h.given.ok h.given.card h.good h.base, fun j hj => by rw [full_zero h.base hj, (h.base.zero j hj).2.2, moved_zero]⟩
/-- The new points, at any earlier state of a run. -/
theorem Shifted.points {j p} (hp : z.past rid j = some p) (k : ℕ) : Pr.Same (((p.upto k).as C' b j).points ((z.last rid Pr).table C C' (t + s)) j)
    (((p.upto k).as C' a j).points ((z.last rid Pr).table C C' t) j + Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j) (e j)) := by
  have e1 : (p.upto k).L.prog = Pr := (h.prog_eq hp :)
  have m : ((p.upto k).as C' b j).given = ((p.upto k).as C' a j).given + e j := by
    have := (h.modes j p hp).2
    cases a <;> cases b <;> exact this
  simp only [Live.points, h.drafts hp k, as_prog, as_slices, e1, m, points_add]
  exact (Same.refl _).add (moved_agree h.good (h.deal j).2 _)
/-- The same at the last state. -/
theorem Shifted.last_points {j} (hj : (z.past rid j).isSome) : Pr.Same ((z.last rid Pr).points C C' b (t + s) j)
    ((z.last rid Pr).points C C' a t j + Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j) (e j)) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨n, st, -, -, ok, -⟩ := Tests.past_ok h.facts hp
  have := h.points hp p.L.taken
  rw [← ok.shape.1] at this
  have r (c u) : (z.last rid Pr).points C C' c u j = (p.as C' c j).points ((z.last rid Pr).table C C' u) j := by
    simp only [Snap.points, Pub.last, hp, Option.map_some, Option.getD_some]
  rw [r b, r a]; exact this
/-- The new values, where all honest parties have runs. -/
theorem Shifted.values (all : ∀ l ∉ C, (z.past rid l).isSome) (σ : G.σ) : Pr.Same ((z.last rid Pr).values C C' b (t + s) σ)
    (((z.last rid Pr).values C C' a t + slid Pr e (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e)) σ) := by
  intro ρ x u
  have f := h.fit.1 ρ x (h.good.stands_of_used u)
  simp only [Snap.values, through, Pi.add_apply]
  rw [← f.extend (subset_univ Cᶜ) (Tests.honest_lt h.given) σ, ← Ring.extend_add]
  exact Ring.extend_congr (fun l hl => h.last_points (all l (mem_compl.1 hl)) ρ x u) _
end

/-- With one base change, equal new points give equal shifts. -/
theorem shiftOf_congr (g : Pr.Good) {y y' : G.H → G.Pts} {B e δ l₁} (clean : ∀ j ρ, (∀ i n t, (B j).1 ρ (.level i n t) = 0) ∧ ∀ t, (B j).1 ρ (.form t) = 0)
    (h : ∀ l ∉ C, y l = y' l ∨ Pr.Same (y l + Pr.moved (full C C' z rid Pr y B e l) (e l)) (y' l + Pr.moved (full C C' z rid Pr y' B e l) (e l))) :
    full C C' z rid Pr y B e = full C C' z rid Pr y' B e ∧ shiftOf C C' z rid Pr y B e δ l₁ = shiftOf C C' z rid Pr y' B e δ l₁ := by
  have gap (l) (hl : l ∉ C) (v i ρ m) : levelGap Pr y e B v i l ρ m = levelGap Pr y' e B v i l ρ m := by
    rcases h l hl with c | c
    · simp only [levelGap, c]
    have key (u : G.Pts) : (Pr.levelTerm l (u + Pr.moved (B l) (e l)) v i ρ m).getD 0 - (Pr.levelTerm l u v i ρ m).getD 0 =
        (Pr.levelTerm l (u - latePart u + Pr.moved (B l) (e l)) v i ρ m).getD 0 - (Pr.levelTerm l (u - latePart u) v i ρ m).getD 0 := by
      have a := (late_latePart u).levelTerm (P := Pr) (ρ := ρ) l (u - latePart u + Pr.moved (B l) (e l)) v i m
      have b := (late_latePart u).levelTerm (P := Pr) (ρ := ρ) l (u - latePart u) v i m
      rw [sub_add_cancel] at b
      rw [add_right_comm, sub_add_cancel] at a
      rw [a, b]; abel
    have agree : On Pr.Checked (y l - latePart (y l)) (y' l - latePart (y' l)) := fun ρ x u => by
      have a := c ρ x (used_of_stands u.1)
      cases x with
      | level => simp [latePart]
      | form t => exact absurd rfl (u.2 t)
      | _ =>
        simp only [Pi.add_apply] at a
        rw [moved_full_other l (by nofun) (by nofun), moved_full_other l (by nofun) (by nofun), add_left_inj] at a
        simp only [Pi.sub_apply, latePart, a]
    rw [levelGap, levelGap, key, key (y' l), levelTerm_congr g agree, levelTerm_congr g (y := y l - latePart (y l) + Pr.moved (B l) (e l))
      (y' := y' l - latePart (y' l) + Pr.moved (B l) (e l)) fun ρ x u => by simp only [Pi.add_apply, agree ρ x u]]
  have m : masked C C' z rid Pr y B e = masked C C' z rid Pr y' B e := by
    funext j; refine Prod.ext (funext₂ fun ρ x => ?_) rfl
    cases x with
    | level i n t => simp only [masked, sum_congr rfl fun l hl => gap l (mem_compl.1 hl) _ _ _ _]
    | _ => rfl
  have f : full C C' z rid Pr y B e = full C C' z rid Pr y' B e := by funext j; simp only [full, m]
  have same (l) (hl : l ∉ C) : Pr.Same (y l) (y' l) := by
    rcases h l hl with c | c
    · rw [c]; exact .refl _
    · intro ρ x u; have := c ρ x u; rw [f] at this; exact add_right_cancel this
  refine ⟨f, Table.ext' ?_ rfl rfl ?_ ?_ ?_⟩
  · simp only [shiftOf, f]
  · simp only [shiftOf, f]
    refine congrArg _ (solve_congr _ fun l hl => funext₂ fun ρ v => ?_)
    simp only [valueGap, fun r => valued_congr g (((same l hl).add (.refl (Pr.moved (full C C' z rid Pr y' B e l) (e l)))).stands (r - 1))
      (Agree.refl (full C C' z rid Pr y' B e l)) l, fun r => valued_congr g ((same l hl).stands (r - 1)) (Agree.refl 0) l]
  · funext a x i; simp only [shiftOf, f]
    refine congrFun (solve_congr _ fun l hl => ?_) x
    split_ifs
    · funext ρ n; simp only [levelGap, levelTerm_congr g (same l hl).checked, levelTerm_congr g ((same l hl).add (.refl _)).checked]
    · rfl
  · funext a; simp only [shiftOf, f]
    refine solve_congr _ fun l hl => ?_
    split_ifs
    · funext ρ; simp only [blindGap]; split_ifs with c
      exacts [by rw [blindTerm_congr g (same l hl).checked c, blindTerm_congr g ((same l hl).add (.refl _)).checked c], rfl]
    · rfl
/-- A base change of the wires of the check alone, with the values d: x₀, y₀, β in its domain and μ_* in slot 1. -/
def checkBase (C' : Finset G.H) (Pr : G.Program) (d : G.Slotted) (j : G.H) : G.Drafts := (fun ρ x => match x with
  | .x₀ _ | .y₀ _ | .blind _ | .last _ => (G.kind ρ).fill (Pr.held x).used C' (d · ρ x) 0 j
  | _ => 0, 0)
theorem checkBase_aside (d : G.Slotted) (j : G.H) : Aside (Pr.moved (checkBase C' Pr d j) 0) :=
  ⟨fun ρ x => (moved_congr (P := Pr) (D := checkBase C' Pr d j) (D' := 0) 0 (fun _ _ => rfl) (fun _ _ => rfl) (x := .prog x) rfl).trans
    (congrFun₂ moved_zero ρ _), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem fill_values (ok : G.Ok) (card : #C' = G.f) {ρ : G.Rg} (h : (G.kind ρ).Shape) (m : G.σ → G.P ρ) :
    (G.kind ρ).Fits univ (h.deg G.f) ((G.kind ρ).fill h.used C' m 0) ∧
      h.values univ ((G.kind ρ).fill h.used C' m 0) = fun s => if s ∈ h.used then m s else 0 := by
  rw [Ring.fill_congr (m' := fun s => if s ∈ h.used then m s else 0) (y' := 0) (fun s hs => (if_pos hs).symm) fun _ _ => rfl]
  exact Ring.fill_shape h card (deg_lt ok h) 0 fun s hs => if_neg hs
theorem checkBase_base (g : Given G C C' X η) (good : Pr.Good) {d : G.Slotted} (y : G.H → G.Pts)
    (hβ : ∀ ρ t, ∃ a : G.V ρ, ∀ σ, d σ ρ (.blind t) = algebraMap _ _ a) : Ground C C' Pr y (checkBase C' Pr d) 0 0 := by
  have ex {ρ : G.Rg} (S : Finset G.H) (a : G.P ρ) : (G.kind ρ).extend S (fun _ => 0) a = 0 := Ring.extend_zero ..
  have vz {ρ : G.Rg} (h : (G.kind ρ).Shape) : h.values univ (fun _ => 0) = 0 := funext fun s => by simp [Ring.Shape.values, ex]
  refine ⟨fun j hj => ⟨Prod.ext (funext₂ fun ρ x => ?_) rfl, rfl, rfl⟩, fun ρ => ⟨fun x _ => ?_, fun x feed _ => ?_, fun v u l _ _ => ?_, fun l _ s => ?_,
    fun l _ s => ?_, fun _ t s => ex ..⟩, fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ => (Ring.Has.zero _ _ _).fits,
    fun j _ r => ?_, fun j _ r => ?_, sum_eq_zero fun j _ => ?_⟩
  · cases x <;> first | rfl | exact Ring.fill_mem _ _ _ hj
  · cases x with
    | x₀ | y₀ | last => exact ⟨(fill_values g.ok g.card _ _).1, whole_domain _ fun s hs => if_neg hs⟩
    | blind t =>
      refine ⟨(fill_values g.ok g.card _ _).1, ?_⟩
      obtain ⟨a, ha⟩ := hβ ρ t
      have p := (g.ok.shapes ρ).2
      refine (p.2 _).2 ⟨a, fun s => ?_⟩
      exact (congrFun (fill_values g.ok g.card (G.plain ρ) (d · ρ (.blind t))).2 s).trans ((if_pos (p.1 ▸ mem_univ s)).trans (ha s))
    | _ => exact ⟨(Ring.Has.zero _ _ _).fits, (vz _).symm ▸ zero_mem _⟩
  · exact (vz _).trans (by simp)
  · simp [checkBase, slotsOf, ex]
  · simp [checkBase, slotsOf, ex]
  · simp [checkBase, slotsOf, ex]
  · funext ρ t; simp only [veiled, Pi.zero_apply, (checkBase_aside d j).form]; rfl
  · funext ρ t; simp only [lifted, Pi.zero_apply, (checkBase_aside d j).form, Pi.add_apply, (checkBase_aside d j).seed, add_zero]; rfl
  · funext ρ v
    have : ∀ r, Pr.valued j (checkBase C' Pr d j) (y j + Pr.moved (checkBase C' Pr d j) 0) r ρ v = Pr.valued j 0 (y j) r ρ v := fun r => by
      simp only [valued, (checkBase_aside d j).form]; rfl
    simp only [valueGap, Pi.zero_apply, this, sub_self]
    cases Pr.value ρ v <;> rfl
theorem modes_same (a : Bool) : Modes C' z rid 0 a a 0 := fun _ _ _ => by simp

end LargeTables.Engine
