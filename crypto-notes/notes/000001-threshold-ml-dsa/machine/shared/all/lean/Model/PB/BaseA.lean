import Model.PB.BaseAct
import Model.PB.HistF
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel Skel.Dist

attribute [local irreducible] form hidK hidB hk liveOf stored

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g g' : G2} {q : VQ} {a : VA}

theorem dpr_join {R : Par} {ω t t' lt i} (e : t'.join i = t.join i) : dpr R ω t' lt i = dpr R ω t lt i := by
  unfold dpr; rw [viewAt_join e, viewAt_join e]
theorem true_congr {n i} (hout : g'.s.v.out n i = g.s.v.out n i) (hkey : g'.s.v.key n i = g.s.v.key n i)
    (hrun : (g'.s.runs[n]?).map (fun r => (r.1, r.2.1, r.2.2.1.join i, r.2.2.2)) =
      (g.s.runs[n]?).map fun r => (r.1, r.2.1, r.2.2.1.join i, r.2.2.2))
    (hlin : n ∈ g'.s.lin ↔ n ∈ g.s.lin) (hw : n ∈ g.s.lin → g'.w = g.w) (hd : g'.d n = g.d n) (hx : g'.xk n = g.xk n)
    (hl : g'.lt n = g.lt n) :
    g'.tout k n i = g.tout k n i ∧ g'.tkey k n i = g.tkey k n i ∧ ∀ w, g'.entry E k n i w = g.entry E k n i w := by
  unfold G2.entry G2.tout G2.tkey G2.hid
  rw [hout, hkey, hd, hx, hl]
  cases e : g.s.runs[n]? with
  | none =>
    cases e' : g'.s.runs[n]? with
    | none => exact ⟨rfl, rfl, fun _ => rfl⟩
    | some r => rw [e, e'] at hrun; cases hrun
  | some r =>
    cases e' : g'.s.runs[n]? with
    | none => rw [e, e'] at hrun; cases hrun
    | some r' =>
      obtain ⟨R, ω, t, fx⟩ := r; obtain ⟨R', ω', t', fx'⟩ := r'
      rw [e, e'] at hrun
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, hj, rfl⟩ := hrun
      cases fx' with
      | none => exact ⟨rfl, rfl, fun _ => rfl⟩
      | some z =>
        by_cases c : n ∈ g.s.lin
        · simp only [c, hlin.2 c, if_true, hw c, dpr_join hj, implies_true, and_self]
        · simp only [c, mt hlin.1 c, if_false, implies_true, and_self]
theorem entry_congr {n i} (w : What) (hout : g'.s.v.out n i = g.s.v.out n i) (hkey : g'.s.v.key n i = g.s.v.key n i)
    (hrun : (g'.s.runs[n]?).map (fun r => (r.1, r.2.1, r.2.2.1.join i, r.2.2.2)) =
      (g.s.runs[n]?).map fun r => (r.1, r.2.1, r.2.2.1.join i, r.2.2.2))
    (hlin : n ∈ g'.s.lin ↔ n ∈ g.s.lin) (hw : n ∈ g.s.lin → g'.w = g.w) (hd : g'.d n = g.d n) (hx : g'.xk n = g.xk n)
    (hl : g'.lt n = g.lt n) : g'.entry E k n i w = g.entry E k n i w := (true_congr hout hkey hrun hlin hw hd hx hl).2.2 w

namespace Base
variable (B : Base E cap k j h g)
include B
theorem run_par {n : Nat} {R ω t fx} (e : g.s.runs[n]? = some (R, ω, t, fx)) : h.pars[n]? = some R := by
  rw [← B.pars, List.getElem?_map, e]; rfl
theorem par_run {n : Nat} {R} (e : h.pars[n]? = some R) : ∃ ω t fx, g.s.runs[n]? = some (R, ω, t, fx) := by
  rw [← B.pars, List.getElem?_map] at e
  cases c : g.s.runs[n]? with
  | none => rw [c] at e; cases e
  | some r => rw [c] at e; cases e; exact ⟨_, _, _, rfl⟩
theorem len : g.s.runs.length = h.pars.length := by rw [← B.pars, List.length_map]
theorem passed_all {n : Nat} {R ω t fx i cs} (e : g.s.runs[n]? = some (R, ω, t, fx)) (c : h.Passed n i cs) :
    ∀ i' ∈ R.hon R.places, (t.join i').isSome ∧ t.tr i' ≠ [] :=
  (B.eng n R ω t fx e).all i ((B.pass n R ω t fx e i cs).1 c).2.1.2
    (by have := ((B.pass n R ω t fx e i cs).1 c).2.2.1; have := stop_ge R i; omega)
theorem join_not_passed {n i l kn src} (L : Legal E h cap (.join n i l kn src)) (i' cs) : ¬ h.Passed n i' cs := by
  obtain ⟨R, c1, c2, c3, c4, _⟩ := L.2.2.2
  obtain ⟨ω, t, fx, e⟩ := B.par_run c1
  intro c
  obtain ⟨s, z⟩ := ((B.join n R ω t fx e i).1).1 (B.passed_all e c i (mem_hon.2 ⟨c2, c3⟩)).1
  exact c4 s z
theorem stored_passed {m i p k' d} (c : h.Stored m i p k' d) : ∃ cs, h.Passed m i cs :=
  let ⟨_, cs, _, c, _⟩ := stored_facts B.legal c; ⟨cs, c⟩
theorem formed_passed {n i w v} (c : h.Formed n i w v) : ∃ cs, h.Passed n i cs :=
  let ⟨_, _, cs, hs, _, c, _⟩ := formed_facts B.legal c; ⟨cs, passed_mono hs c⟩
theorem lin_same (L : Legal E h cap q) (hq : ∀ n i l k s, q ≠ .join n i l k s)
    (e : (VH.firsts ((q, a) :: h) .keygen)[j]? = (h.firsts .keygen)[j]?) (n : Nat) :
    n ∈ g.s.lin ↔ ∃ n0, (VH.firsts ((q, a) :: h) .keygen)[j]? = some n0 ∧ VH.Root ((q, a) :: h) n n0 := by
  rw [B.lin n, e]
  constructor <;> rintro ⟨n0, c1, c2⟩
  · exact ⟨n0, c1, root_mono (List.suffix_cons _ _) c2⟩
  · exact ⟨n0, c1, root_cons_of (E := E) (cap := cap) ⟨L, B.legal⟩ hq (firsts_lt B.legal (List.mem_of_getElem? c1)) c2⟩
end Base

theorem joined_of (hq : ∀ n i l k s, q ≠ .join n i l k s) {n i s} : VH.Joined ((q, a) :: h) n i s ↔ h.Joined n i s :=
  ⟨fun c => (joined_cons.1 c).elim (fun ⟨_, _, e⟩ => absurd e (hq _ _ _ _ _)) id, joined_mono (List.suffix_cons _ _)⟩
theorem stored_of (hq : ∀ n i p k d, q ≠ .store n i p k d) {n i p k' d} : VH.Stored ((q, a) :: h) n i p k' d ↔ h.Stored n i p k' d :=
  ⟨fun c => (stored_cons.1 c).elim (fun e => absurd e (hq _ _ _ _ _)) id, stored_mono (List.suffix_cons _ _)⟩
theorem passed_of (hp : passOf (q, a) = none) {n i cs} : VH.Passed ((q, a) :: h) n i cs ↔ h.Passed n i cs :=
  ⟨fun c => (passed_cons.1 c).elim (fun ⟨_, _, _, e, e'⟩ => by subst e e'; cases hp) id, passed_mono (List.suffix_cons _ _)⟩
theorem formed_of (hq : ∀ n i w, q ≠ .form n i w) {n i w v} : VH.Formed ((q, a) :: h) n i w v ↔ h.Formed n i w v :=
  ⟨fun c => (formed_cons.1 c).elim (fun e => absurd e.1 (hq _ _ _)) id, formed_mono (List.suffix_cons _ _)⟩

theorem base_quiet (B : Base E cap k j h g) (L : Legal E h cap q) (h1 : ∀ R, q ≠ .new R) (h2 : ∀ n i l k s, q ≠ .join n i l k s)
    (h3 : ∀ n i p k d, q ≠ .store n i p k d) (h4 : passOf (q, a) = none)
    (h5 : ∀ n i w v, q = .form n i w → a = .vec v → v = g.entry E k n i w) : Base E cap k j ((q, a) :: h) g := by
  have P : VH.pars ((q, a) :: h) = h.pars := pars_cons_of h1
  have F := firsts_cons_none B.legal h4 .keygen
  refine ⟨⟨L, B.legal⟩, P ▸ B.pars, P ▸ B.kinds, P ▸ B.ok, B.eng, ?_, ?_, ?_, ?_, ?_, ?_, F ▸ B.nk,
    B.lin_same L h2 (by rw [F]), ?_, ?_, ?_, ?_⟩
  · simp only [joined_of h2]; exact B.join
  · simp only [joined_of h2]; exact B.key
  · simp only [passed_of h4]; exact B.pass
  · simp only [passed_of h4, P]; exact B.passRun
  · simp only [passed_of h4]; exact B.fix
  · simp only [passed_of h4]; exact B.out0
  · simp only [stored_of h3]; exact B.disks
  · simp only [stored_of h3, P]; exact B.store
  · simp only [stored_of h3]; exact B.disk0
  · intro n i w v c
    rcases formed_cons.1 c with c | c
    · exact h5 n i w v c.1 c.2
    · exact B.form n i w v c

theorem base_new (B : Base E cap k j h g) {R : Par} (L : Legal E h cap (.new R)) (ω : Om) :
    Base E cap k j ((.new R, .out .quiet) :: h) { g with s := { g.s with
      v := { g.s.v with kinds := g.s.v.kinds ++ [R.kind] }, runs := g.s.runs ++ [(R, ω, .init, none)] } } := by
  have P : VH.pars ((.new R, .out .quiet) :: h) = h.pars ++ [R] := pars_cons_new R
  have h2 : ∀ n i l k s, VQ.new R ≠ .join n i l k s := fun _ _ _ _ _ z => by cases z
  have h3 : ∀ n i p k d, VQ.new R ≠ .store n i p k d := fun _ _ _ _ _ z => by cases z
  have h4 : passOf (.new R, .out .quiet) = none := rfl
  have F := firsts_cons_none B.legal h4 .keygen
  have run : ∀ (n : Nat) r, (g.s.runs ++ [(R, ω, RunSt.init, (none : Option Fix))])[n]? = some r →
      g.s.runs[n]? = some r ∨ (n = h.pars.length ∧ r = (R, ω, .init, none)) := fun n r e => by
    by_cases c : n < g.s.runs.length
    · rw [List.getElem?_append_left c] at e; exact .inl e
    · have := (List.getElem?_eq_some_iff.1 e).1
      simp only [List.length_append, List.length_singleton] at this
      have z : n = g.s.runs.length := by omega
      subst z; simp at e; exact .inr ⟨B.len, e.symm⟩
  have np : ∀ i cs, ¬ h.Passed h.pars.length i cs := fun i cs c => Nat.lt_irrefl _ (B.passRun _ i cs c)
  refine ⟨⟨L, B.legal⟩, by rw [P, ← B.pars]; simp, by rw [P]; simp [B.kinds], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, F ▸ B.nk,
    B.lin_same L h2 (by rw [F]), ?_, ?_, ?_, ?_⟩
  · intro R' c
    rcases List.mem_append.1 (P ▸ c) with c | c
    · exact B.ok R' c
    · rw [List.mem_singleton.1 c]; exact L.2.2.2
  · intro n R' ω' t fx e
    rcases run n _ e with e | ⟨_, e⟩
    · exact B.eng n R' ω' t fx e
    · cases e; exact engOk_init _
  · simp only [joined_of h2]
    intro n R' ω' t fx e
    rcases run n _ e with e | ⟨rfl, e'⟩
    · exact B.join n R' ω' t fx e
    · cases e'
      refine fun i => ⟨⟨fun z => (by cases z), fun ⟨s, z⟩ => ?_⟩, fun J z => by cases z⟩
      obtain ⟨_, z, _⟩ := joined_facts B.legal z
      exact absurd (List.getElem?_eq_some_iff.1 z).1 (Nat.lt_irrefl _)
  · simp only [joined_of h2]; exact B.key
  · simp only [passed_of h4]
    intro n R' ω' t fx e
    rcases run n _ e with e | ⟨rfl, e'⟩
    · exact B.pass n R' ω' t fx e
    · cases e'; exact fun i cs => ⟨fun z => absurd z (np i cs), fun z => by cases z.1⟩
  · simp only [passed_of h4, P]
    intro n i cs c; have := B.passRun n i cs c; simp; omega
  · simp only [passed_of h4]
    intro n R' ω' t fx e
    rcases run n _ e with e | ⟨rfl, e'⟩
    · exact B.fix n R' ω' t fx e
    · cases e'; exact ⟨fun _ => rfl, fun _ => ⟨fun z => (by cases z), fun ⟨i, cs, z⟩ => absurd z (np i cs)⟩, fun _ z => by cases z⟩
  · simp only [passed_of h4]; exact B.out0
  · simp only [stored_of h3]; exact B.disks
  · simp only [stored_of h3]
    intro m i p k' d c
    obtain ⟨R', c1, c2⟩ := B.store m i p k' d c
    exact ⟨R', pars_mono (List.suffix_cons _ _) c1, c2⟩
  · simp only [stored_of h3]; exact B.disk0
  · intro n i w v c
    rw [formed_of fun _ _ _ z => by cases z] at c
    obtain ⟨cs, c'⟩ := B.formed_passed c
    rw [B.form n i w v c]
    refine Eq.symm (entry_congr (g := g) w (by rfl) (by rfl) ?_ (by rfl) (fun _ => by rfl) (by rfl) (by rfl) (by rfl))
    show ((g.s.runs ++ _)[n]?).map _ = _
    rw [List.getElem?_append_left (B.len ▸ B.passRun n i cs c')]

theorem base_store (B : Base E cap k j h g) {n i p k' d} (L : Legal E h cap (.store n i p k' d)) :
    Base E cap k j ((.store n i p k' d, a) :: h) { g with s := storeS g.s n i p d } := by
  have P : VH.pars ((.store n i p k' d, a) :: h) = h.pars := pars_cons_of fun _ z => by cases z
  have h2 : ∀ n' i' l k s, VQ.store n i p k' d ≠ .join n' i' l k s := fun _ _ _ _ _ z => by cases z
  have h4 : passOf (.store n i p k' d, a) = none := rfl
  have F := firsts_cons_none B.legal h4 .keygen
  obtain ⟨R, cs, c1, c2, no, _⟩ := L.2.2.2
  have ne : ∀ {m i' p' k'' d'}, h.Stored m i' p' k'' d' → p' ≠ p := fun c e => no _ _ _ _ (e ▸ c)
  refine ⟨⟨L, B.legal⟩, P ▸ B.pars, P ▸ B.kinds, P ▸ B.ok, B.eng, ?_, ?_, ?_, ?_, ?_, ?_, F ▸ B.nk,
    B.lin_same L h2 (by rw [F]), ?_, ?_, ?_, ?_⟩
  · simp only [joined_of h2]; exact B.join
  · simp only [joined_of h2]
    refine fun n' i' => ⟨fun p' c => ?_, (B.key n' i').2⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, s, _⟩ := joined_src B.legal c
    exact ((B.key n' i').1 p' c).trans (upd_ne _ _ (ne s)).symm
  · simp only [passed_of h4]; exact B.pass
  · simp only [passed_of h4, P]; exact B.passRun
  · simp only [passed_of h4]; exact B.fix
  · simp only [passed_of h4]; exact B.out0
  · intro p'
    show p' ∈ (if n ∈ g.s.lin then p :: g.s.disks else g.s.disks) ↔ ∃ m i' k'' d', _ ∧ m ∈ g.s.lin
    constructor
    · intro c
      have old : p' ∈ g.s.disks → ∃ m i' k'' d', VH.Stored ((.store n i p k' d, a) :: h) m i' p' k'' d' ∧ m ∈ g.s.lin := fun c =>
        let ⟨m, i', k'', d', s, l⟩ := (B.disks p').1 c; ⟨m, i', k'', d', stored_mono (List.suffix_cons _ _) s, l⟩
      split at c
      · rename_i l
        rcases List.mem_cons.1 c with rfl | c
        · exact ⟨n, i, k', d, stored_cons.2 (.inl rfl), l⟩
        · exact old c
      · exact old c
    · rintro ⟨m, i', k'', d', s, l⟩
      rcases stored_cons.1 s with e | s
      · cases e; rw [if_pos l]; exact List.mem_cons_self
      · have := (B.disks p').2 ⟨m, i', k'', d', s, l⟩
        split
        · exact List.mem_cons_of_mem _ this
        · exact this
  · intro m i' p' k'' d' s
    rw [P]
    rcases stored_cons.1 s with e | s
    · cases e
      obtain ⟨ω, t, fx, e⟩ := B.par_run c1
      refine ⟨R, c1, ?_, ?_⟩
      · show E2E.upd _ _ _ _ = _
        rw [upd_self, e]; rfl
      · show E2E.upd _ _ _ _ = _
        rw [upd_self, B.kinds, List.getD_eq_getElem?_getD, List.getElem?_map, c1]; rfl
    · obtain ⟨R', d1, d2, d3⟩ := B.store m i' p' k'' d' s
      exact ⟨R', d1, (upd_ne _ _ (ne s)).trans d2, (upd_ne _ _ (ne s)).trans d3⟩
  · intro p' c
    have e : p' ≠ p := fun e => c ⟨n, i, k', d, e ▸ stored_cons.2 (.inl rfl)⟩
    exact (upd_ne _ _ e).trans (B.disk0 p' fun ⟨m, i', k'', d', s⟩ => c ⟨m, i', k'', d', stored_mono (List.suffix_cons _ _) s⟩)
  · intro n' i' w v c
    rw [formed_of fun _ _ _ z => by cases z] at c
    rw [B.form n' i' w v c]
    exact Eq.symm (entry_congr (g := g) w (by rfl) (by rfl) (by rfl) (by rfl) (fun _ => by rfl) (by rfl) (by rfl) (by rfl))

end E2E.PB
