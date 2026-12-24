import Model.PE.FactsReplay
import Model.PE.FactsLazy
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.sendKB Par.conv Par.testKB view Par.test Par.Form
  Par.out Par.falseTags secOf FitS Par.step Par.outAt
variable {R : Par} {Φ : Type} {nw : Nw Φ}

abbrev H := Skel.Hist RunIn RunOut
def IsPass (a : RunOut) : Prop := ∃ o cs f, a = .pass o cs f
def Clean (l : H) : Prop := ∀ x ∈ l, ¬ IsPass x.2

theorem split_hist (l : H) : Clean l ∨ ∃ l2 x l1, l = l2 ++ x :: l1 ∧ IsPass x.2 ∧ Clean l1 := by
  induction l with
  | nil => exact .inl fun _ x => nomatch x
  | cons x l ih =>
    rcases ih with c | ⟨l2, y, l1, rfl, a, b⟩
    · by_cases p : IsPass x.2
      · exact .inr ⟨[], x, l, rfl, p, c⟩
      · exact .inl fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact p; exact c y hy
    · exact .inr ⟨x :: l2, y, l1, rfl, a, b⟩

def Ag (R : Par) (ω : Om) : H → Prop
  | [] => True
  | x :: l => Ag R ω l ∧ ¬ bad R ω ((mach R).st ω l) x.1 ∧ (R.step ω ((mach R).st ω l) x.1).1 = x.2
theorem ag_of {ω : Om} {l : H} (e : ((mach R).guard (bad R)).Agrees ω l) : Ag R ω l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 e
    simp only [PMach.at', Option.bind_eq_some_iff, Mach.guard_step] at e
    obtain ⟨s0, e0, r, e1, e2⟩ := e
    have := (mach R).at'_toP ((mach R).at'_guard e0); subst this
    split at e1
    · cases e1
    · rename_i c; cases e1; split at e2
      · rename_i z; exact ⟨ih (by unfold PMach.Agrees; rw [e0]; rfl), c, z⟩
      · cases e2
theorem Ag.tail {ω : Om} {l2 l : H} (a : Ag R ω (l2 ++ l)) : Ag R ω l := by
  induction l2 with
  | nil => exact a
  | cons x l2 ih => exact ih a.1
theorem st_cons (ω : Om) (x) (l : H) : (mach R).st ω (x :: l) = (R.step ω ((mach R).st ω l) x.1).2 := rfl
theorem Ag.st_eq {ω ω' : Om} {l : H} (a : Ag R ω l) (b : Ag R ω' l) : (mach R).st ω l = (mach R).st ω' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e := ih a.1 b.1
    rw [st_cons, st_cons, ← e]
    exact step_state _ (by rw [a.2.2, e, b.2.2])
theorem Ag.noPass [Plain R] (k : R.kind ≠ .reshare) {ω : Om} {l : H} (a : Ag R ω l) (c : Clean l) : NoPass R ((mach R).st ω l) := by
  induction l with
  | nil => exact fun _ => Nat.succ_pos _
  | cons x l ih =>
    exact (ih a.1 fun y hy => c y (List.mem_cons_of_mem _ hy)).step k fun o cs f e =>
      c x List.mem_cons_self ⟨o, cs, f, a.2.2 ▸ e⟩

theorem ideal_plain (w : Om × Φ) (t fx x) (p : ¬ IsPass (R.step w.1 t x).1) :
    (ideal R nw).step w (t, fx) x = some ((R.step w.1 t x).1, (R.step w.1 t x).2, fx) := by
  simp only [ideal]
  generalize R.step w.1 t x = r at p
  obtain ⟨o, u⟩ := r
  cases o <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ p
theorem at_cons {w : Om × Φ} {l : H} {s x s'} (e : (ideal R nw).at' w l = some s)
    (e' : (ideal R nw).step w s x.1 = some (x.2, s')) : (ideal R nw).at' w (x :: l) = some s' := by
  simp only [PMach.at', e, e', Option.bind_some, if_true]

theorem at_clean {ω : Om} {w : Om × Φ} {l : H} (a : Ag R ω l) (c : Clean l)
    (same : ∀ l2 x l1, l = l2 ++ x :: l1 → ¬ IsPass x.2 → Ag R ω (x :: l1) →
      R.step w.1 ((mach R).st ω l1) x.1 = R.step ω ((mach R).st ω l1) x.1) :
    (ideal R nw).at' w l = some ((mach R).st ω l, none) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have p := c x List.mem_cons_self
    have e := same [] x l rfl p a
    refine at_cons (ih a.1 (fun y hy => c y (List.mem_cons_of_mem _ hy)) fun l2 y l1 z => same (x :: l2) y l1 (by rw [z]; rfl)) ?_
    rw [ideal_plain _ _ _ _ (by rw [e, a.2.2]; exact p), e, a.2.2]; rfl

section
variable (h : R.Ok) [Plain R] (k : R.kind ≠ .reshare) {t₁ : RunSt} {c0 : List Common} (s : Struct R t₁ c0) {Ψ : Om × Φ → Om × Φ}
  (m : MoveAt R nw t₁ c0 Ψ) {w : Om × Φ} (g : Good R w.1 t₁ c0)
noncomputable def fixOf (R : Par) (nw : Nw Φ) (t₁ : RunSt) (c0 : List Common) (v : Om × Φ) : Fix :=
  let a := secOf (R.hon R.S) (R.outAt v.1 t₁ c0); let d := nw v.1 t₁ c0 a v.2
  ⟨c0, d.1.sub a, d.2.1, d.2.2⟩
include h k s m g
theorem pass_step {t : RunSt} (hi : Inv R w.1 t) {x : RunIn} (le : Le (R.step w.1 t x).2 t₁ ∨ Le t₁ t)
    (le' : Le t₁ (R.step w.1 t x).2) (p : IsPass (R.step w.1 t x).1) :
    ∃ o cs f, R.step (Ψ w).1 t x = (.pass o cs f, (R.step w.1 t x).2) ∧ cs.take (R.k + 6) = c0 ∧
      R.moved (Ψ w).1 (R.step w.1 t x).2 (fixOf R nw t₁ c0 (Ψ w)) (Par.actor x) cs f = (R.step w.1 t x).1 := by
  obtain ⟨o, cs, f, e⟩ := p
  have q : ∃ o' f', (R.step (Ψ w).1 t x).1 = .pass o' cs f' ∧ (R.step (Ψ w).1 t x).2 = (R.step w.1 t x).2 := by
    rcases step_same h k s hi (m.send w g) (m.peek w g) x le with z | ⟨o1, f1, o', f', cs', z1, z2, z3⟩
    · exact ⟨o, f, by rw [z, e], by rw [z]⟩
    · rw [e] at z1; cases z1; exact ⟨o', f', z2, z3⟩
  obtain ⟨o', f', e', e2⟩ := q
  have iS := (first_pass h k hi e).2.2
  have c : cs.take (R.k + 6) = c0 := by
    have a := (first_pass h k hi e).1.coms _ iS
    rw [← a, ← s.coms _ iS, ← List.map_take, ← List.map_take, take_prefix (le'.tr _) (s.long iS)]
  obtain ⟨i, y, J, rfl, _, _, _, _, a5, a6⟩ := pass_shape k e
  obtain ⟨i', y', J', z, _, _, _, _, b5, b6⟩ := pass_shape k e'
  cases z
  refine ⟨o', cs, f', Prod.ext e' e2, c, ?_⟩
  rw [e2] at b5 b6
  have l1 := later_eq h k s le' iS w.1; have l2 := later_eq h k s le' iS (Ψ w).1
  simp only [Par.actor] at l1 l2 iS ⊢
  rw [e, a6, b6, a5, c, l1.1, l1.2, l2.1, l2.2, ← m.out w g i iS cs]
  unfold Par.moved fixOf; rw [l2.2, (later_eq h k s le' iS (_, (Ψ w).1.2)).1]
end

theorem replay (h : R.Ok) [Plain R] (k : R.kind ≠ .reshare) : StReplay R := by
  intro Φ _ nw mv
  refine PMach.dom_of_inj _ _ fun l => ?_
  have ag : ∀ w : Om × Φ, (((mach R).guard (bad R)).ignore Φ).Agrees w l → Ag R w.1 l := fun w e =>
    ag_of (by unfold PMach.Agrees at e ⊢; rwa [PMach.at'_ignore] at e)
  rcases split_hist l with c | ⟨l2, x, l1, rfl, ⟨o, cs, f, p⟩, c⟩
  · exact ⟨id, fun w e => by unfold PMach.Agrees; rw [id, at_clean (ag w e) c fun _ _ _ _ _ _ => rfl]; rfl, fun _ _ _ _ e => e⟩
  by_cases ex : ∃ w0 : Om, Ag R w0 (x :: l1)
  case neg => exact ⟨id, fun w e => absurd ⟨w.1, (ag w e).tail⟩ ex, fun _ _ _ _ e => e⟩
  obtain ⟨w0, a0⟩ := ex
  have s := (first_pass h k (inv_st R w0 l1) (a0.2.2.trans p)).1
  rw [← st_cons] at s
  obtain ⟨Ψ, m⟩ := mv _ _ s
  have gd : ∀ ω, Ag R ω (x :: l1) → Good R ω ((mach R).st w0 (x :: l1)) (cs.take (R.k + 6)) := fun ω a => by
    rw [a0.st_eq a]
    exact Classical.not_not.1 fun n => a.2.1 ⟨o, cs, f, a.2.2.trans p, a.1.noPass k c, n⟩
  refine ⟨Ψ, fun w e => ?_, fun a b ha hb => m.inj a b (gd _ (ag a ha).tail) (gd _ (ag b hb).tail)⟩
  have a := ag w e; have a1 := a.tail; have g := gd _ a1
  rw [a0.st_eq a1] at s m g
  have fin : (ideal R nw).at' (Ψ w) (l2 ++ x :: l1) = some ((mach R).st w.1 (l2 ++ x :: l1),
      some (fixOf R nw ((mach R).st w.1 (x :: l1)) (cs.take (R.k + 6)) (Ψ w))) := by
    clear e ag
    induction l2 with
    | nil =>
      have b := at_clean (nw := nw) (w := Ψ w) a1.1 c fun l2 y l0 z py ay => by
        have le : Le (R.step w.1 ((mach R).st w.1 l0) y.1).2 ((mach R).st w.1 (x :: l1)) := by
          rw [z]; exact st_le R w.1 (x :: l2) (y :: l0)
        rcases step_same h k s (inv_st R w.1 l0) (m.send w g) (m.peek w g) y.1 (.inl le) with q | ⟨_, _, _, _, _, q, _⟩
        · exact q
        · exact absurd ⟨_, _, _, ay.2.2 ▸ q⟩ py
      obtain ⟨o', cs', f', q1, q2, q3⟩ := pass_step h k s m g (inv_st R w.1 l1) (x := x.1) (.inl (.refl _)) (.refl _)
        ⟨o, cs, f, a1.2.2.trans p⟩
      refine at_cons b ?_
      have ft := m.fit w g
      simp only [ideal, q1, q2]
      rw [st_cons] at ft
      rw [if_pos ft, ← a1.2.2, ← q3]; rfl
    | cons y l2 ih =>
      have le := st_le R w.1 l2 (x :: l1)
      have hi := inv_st R w.1 (l2 ++ x :: l1)
      have ay : (R.step w.1 ((mach R).st w.1 (l2 ++ x :: l1)) y.1).1 = y.2 := a.2.2
      refine at_cons (ih a.1) ?_
      by_cases py : IsPass y.2
      · obtain ⟨o', cs', f', q1, q2, q3⟩ := pass_step h k s m g hi (x := y.1) (.inr le) (le.trans (step_le hi _ _))
          (ay ▸ py)
        simp only [ideal, q1]
        rw [if_pos (by exact q2), q3, ay]; rfl
      · have q : R.step (Ψ w).1 ((mach R).st w.1 (l2 ++ x :: l1)) y.1 = R.step w.1 ((mach R).st w.1 (l2 ++ x :: l1)) y.1 := by
          rcases step_same h k s hi (m.send w g) (m.peek w g) y.1 (.inr le) with q | ⟨_, _, _, _, _, q, _⟩
          · exact q
          · exact absurd ⟨_, _, _, ay ▸ q⟩ py
        rw [ideal_plain _ _ _ _ (by rw [q, ay]; exact py), q, ay]; rfl
  unfold PMach.Agrees; rw [fin]; rfl

end E2E.PE
