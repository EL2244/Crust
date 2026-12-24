import Sylvanite.Witness.Quantum.Zero
/-!
An entry of the inner list that no superposition query reads stays empty, so a measurement of the list finds there only what
classical reads and writes have put. A program that returns `false` after all such outcomes returns `false` on the two lists.
-/
open ENNReal Function Matrix
namespace Sylvanite.Witness
open Quantum
open Sylvanite.Comp hiding pure

theorem Tr.simE {Q Q' α σ γ γ' : Type} {R : Q → Type} {R' : Q' → Type} {pre : Q → γ → Prop} {step} {P : α → γ → Prop}
    {pre' : Q' → γ' → Prop} {step'} {I : σ → γ → γ' → Prop} {h : ∀ q, σ → Comp Q' R' (Option (R q × σ))}
    (hI : ∀ q s g g₁, pre q g → I s g g₁ →
      Tr pre' step' (fun o g₂ => ∀ a ∈ o, ∃ g', step q a.1 g g' ∧ I a.2 g' g₂) (h q s) g₁)
    {c : Comp Q R α} {g} (hc : Tr pre step P c g) {s g₁} (hs : I s g g₁) :
    Tr pre' step' (fun o g₂ => ∀ a ∈ o, ∃ g', P a.1 g' ∧ I a.2 g' g₂) (c.simE h s) g₁ := by
  induction c generalizing s g g₁ with
  | pure a => rintro _ ⟨⟩; exact ⟨g, hc, hs⟩
  | sample p k ih => exact fun b m => ih b (hc b m) hs
  | query q k ih =>
    refine (hI q s g g₁ hc.1 hs).bind fun o g₂ e => ?_
    rcases o with _ | a
    · exact nofun
    · obtain ⟨g', e, i⟩ := e a rfl
      exact ih _ (hc.2 _ g' e) i

namespace QZero
variable {Q Q₂ Y α β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}

/-- The vector vanishes outside `G`. -/
def Supp {W : Type} (G : W → Prop) (ψ : W → ℂ) : Prop := ∀ w, ψ w ≠ 0 → G w

section register
variable {M : Reg Q} (G : M.W → Prop)

/-- The operation maps vectors on `G` to vectors on `G`. -/
def keeps : Op R M ⊕ Y → Unit → Prop
  | .inl (.act I), _ => ∀ j ψ, Supp G ψ → Supp G (I.K j *ᵥ ψ)
  | .inl (.query q), _ => ∀ H w, G w → G (q.σ H w)
  | .inr _, _ => True

/-- The outcome is possible for a vector on `G`. -/
def occurs : ∀ x : Op R M ⊕ Y, SumR OpR RY x → Unit → Unit → Prop
  | .inl (.act I), j, _, _ => ∃ ψ, Supp G ψ ∧ I.K j *ᵥ ψ ≠ 0
  | _, _, _, _ => True

/-- The program stays on `G`, and its result meets `P` after all outcomes that are possible there. -/
abbrev On (P : α → Prop) (c : Prog R M Y RY α) : Prop := Tr (keeps G) (occurs G) (fun a _ => P a) c ()

variable {G}

theorem On.sim [DecidableEq Q] [∀ q, Nonempty (R q)] {P : α → Prop} {c : Prog R M Y RY α} (h : On G P c) (hash)
    {ψ : Ket M.W} (s : Supp G ψ.1) : Always (fun o => P o.1) (c.sim (step hash) ψ) := by
  induction c generalizing ψ with
  | pure a => exact h
  | sample p k ih => exact fun b m => ih b (h b m) s
  | query x k ih =>
    refine Always.bind (P := fun o => occurs G x o.1 () () ∧ Supp G o.2.1) ?_ fun o e => ih _ (h.2 _ () e.1) e.2
    rcases x with (I | q) | y
    · intro o m
      obtain ⟨j, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      have : ∑ w, ‖(I.K j *ᵥ ψ.1) w‖ ^ 2 ≠ 0 := fun e => m' ((congrArg ENNReal.ofReal e).trans ENNReal.ofReal_zero)
      refine ⟨⟨_, s, fun e => this (by simp [e])⟩, fun w e => h.1 j _ s w fun z => e ?_⟩
      exact (congrFun (congrArg Subtype.val (dif_neg this)) w).trans (by simp [z])
    · exact (any _).map fun H _ => ⟨trivial, fun w e => by simpa using h.1 H _ (s _ e)⟩
    · exact (any _).map fun _ _ => ⟨trivial, s⟩

theorem On.perform {γ : Type} [Fintype γ] {K : γ → Lin M.W} {h} {P : γ → Prop}
    (k : ∀ i ψ, Supp G ψ → Supp G (K i ψ)) (p : ∀ i ψ, Supp G ψ → K i ψ ≠ 0 → P i) :
    On G P (perform K h : Prog R M Y RY γ) :=
  ⟨fun j ψ s => by simpa [Instr.ofLin] using k _ ψ s, fun j _ ⟨ψ, s, e⟩ => p _ ψ s (by simpa [Instr.ofLin] using e)⟩
end register

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)] {K : Type} [LinearOrder K]

section list
variable {M : Reg Q} {D₂ : Finset Q₂} {κ : M.D ↪ K} {n : ℕ} (G : M.W → Prop) (Z : Q → Prop)

/-- The operation keeps `G` on the register and adds no entry in `Z` to the list. -/
def keepsC : COp β R R₂ M D₂ ⊕ Y → Unit → Prop
  | .inl (.act I), _ => ∀ j ψ, Supp G ψ → Supp G (I.K j *ᵥ ψ)
  | .inl (.swap _ m), _ => ∀ w x, m.any.at' w = some x → ¬ Z x
  | .inl (.ctrl _ m), _ => ∀ H w, G w → G (m.any.σ H w)
  | .inl (.oracle _ m), _ => ∀ H H' w, G w → G ((m.q H).σ H' w)
  | _, _ => True

def occursC : ∀ x : COp β R R₂ M D₂ ⊕ Y, SumR COpR RY x → Unit → Unit → Prop
  | .inl (.act I), j, _, _ => ∃ ψ, Supp G ψ ∧ I.K j *ᵥ ψ ≠ 0
  | .inl (.meas g L), b, _, _ => ∃ db : Db R M, (∀ x : M.D, Z x → db x = none) ∧ b = g (view L db)
  | _, _, _, _ => True

/-- The basis states with the register in `G` and no entry in `Z`. -/
def Clear (b : SBas R κ n) : Prop := G b.1 ∧ ∀ x : M.D, Z x → b.2.db x = none

variable {G Z}

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem db_set_ne (s : SDb R κ n) {x z : M.D} (h : z ≠ x) (o) : (s.set x o).db z = s.db z := by
  by_cases e : (setAt κ s.1 x o).length ≤ n
  · exact (congrArg (SDb.db · z) (dif_pos e)).trans ((congrFun (s.2.1.toDb_setAt x o) z).trans (update_of_ne h ..))
  · exact congrArg (SDb.db · z) (dif_neg e)

omit [∀ q, Nonempty (R q)] in
theorem sswap_ne {tg} {φ : Vec (SBas R κ n)} {b} (h : sswap tg φ b ≠ 0) :
    φ b ≠ 0 ∨ ∃ x o, tg b.1 = some x ∧ φ (b.1, b.2.set x o) ≠ 0 := by
  by_contra c
  push Not at c
  refine h ?_
  simp only [sswap, LinearMap.coe_mk, AddHom.coe_mk]
  cases e : tg b.1 with
  | none => exact c.1
  | some x => simp [c.1, c.2 x _ e]

theorem runS_on {P : α → Prop} {c : CProg β R R₂ M D₂ Y RY α} (h : Tr (keepsC G Z) (occursC G Z) (fun a _ => P a) c ()) :
    On (M := Reg.withList R κ n D₂) (Clear G Z) P (c.runS κ n) := by
  refine (Tr.subst (I := fun _ _ => True) (fun x _ _ k _ => ?_) h trivial).mono fun _ _ ⟨_, e, _⟩ => e
  refine Tr.mono (P := fun r _ => occursC G Z x r () ()) ?_ fun _ _ e => ⟨(), e, trivial⟩
  rcases x with (I | ⟨L, m⟩ | ⟨L, m⟩ | ⟨L, m⟩ | x | ⟨g, L⟩) | y
  · have row : ∀ {ψ : Vec (SBas R κ n)}, Supp (Clear G Z) ψ → ∀ s, Supp G fun w => ψ (w, s) := fun e s w z => (e _ z).1
    refine On.perform (fun j ψ s b e => ⟨k j _ (row s b.2) b.1 e, ?_⟩) fun j ψ s e => ?_
    · obtain ⟨w, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
      exact (s _ (right_ne_zero_of_mul z)).2
    · obtain ⟨b, z⟩ := ne_iff.1 e
      exact ⟨_, row s b.2, ne_iff.2 ⟨b.1, z⟩⟩
  · refine On.perform (fun _ ψ s b e => ?_) fun _ _ _ _ => trivial
    rcases sswap_ne e with e | ⟨x, o, t, e⟩
    · exact s b e
    refine ⟨(s _ e).1, fun z hz => (db_set_ne b.2 ?_ o).symm.trans ((s _ e).2 z hz)⟩
    rintro rfl
    unfold target at t
    split at t
    · rename_i c a; split_ifs at t; cases t; exact k _ _ a hz
    · cases t
  · exact On.perform (fun _ ψ s b e => ⟨by simpa using k (view L b.2.db).total _ (s _ e).1, (s _ e).2⟩) fun _ _ _ _ => trivial
  · exact ⟨fun H b e => ⟨k _ _ _ e.1, e.2⟩, fun _ _ _ => trivial⟩
  · refine On.perform (fun o ψ s b e => ?_) fun _ _ _ _ => trivial
    simp only [LinearMap.comp_apply, stake, LinearMap.coe_mk, AddHom.coe_mk, ne_eq, ite_eq_right_iff, not_forall] at e
    obtain ⟨⟨a, -⟩, e⟩ := e
    have : G b.1 ∧ ∀ z : M.D, z ≠ x → Z z → b.2.db z = none := by
      rcases sswap_ne e with e | ⟨_, o', ⟨⟩, e⟩
      · exact ⟨(s _ e).1, fun z d hz => (db_set_ne b.2 d o).symm.trans ((s _ e).2 z hz)⟩
      · exact ⟨(s _ e).1, fun z d hz => ((db_set_ne _ d o').trans (db_set_ne b.2 d o)).symm.trans ((s _ e).2 z hz)⟩
    refine ⟨this.1, fun z hz => ?_⟩
    by_cases d : z = x
    exacts [d ▸ Option.isNone_iff_eq_none.1 a, this.2 z d hz]
  · refine Tr.map (On.perform (P := fun i => occursC G Z (RY := RY) (.inl (.meas g L)) i.1 () ())
      (fun i ψ s b e => s b fun z => e (by simp [proj, z])) fun i ψ s e => ?_) fun _ _ e => e
    obtain ⟨b, z⟩ := ne_iff.1 e
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ne_eq, ite_eq_right_iff, not_forall] at z
    exact ⟨_, (s b z.2).2, z.1.symm⟩
  · exact ⟨trivial, fun _ _ _ => trivial⟩

theorem init_clear (h : Supp G M.init.1) : Supp (Clear G Z) (Reg.withList R κ n D₂).init.1 := fun b e => by
  simp only [res, start, ne_eq, ite_eq_right_iff, not_forall] at e
  exact ⟨h _ e.2, fun x _ => congrFun e.1 x⟩

theorem ask_ok (q : Q) (L) : Tr (keepsC G Z) (occursC G Z) (fun o _ => ∀ a ∈ o, a.2 = L ∨ a.2 = ⟨q, a.1⟩ :: L)
    (AP.compile (.ask q) L : CProg β R R₂ M D₂ Y RY _) () := by
  simp only [AP.compile]
  split
  · rintro _ ⟨⟩; exact .inl rfl
  refine Tr.map (P := fun _ _ => True) ?_ fun o _ _ => by
    cases o; exacts [nofun, by rintro _ ⟨⟩; exact .inr rfl]
  split
  exacts [⟨trivial, fun _ _ _ => trivial⟩, fun _ _ => trivial]

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem query_ok {q : Query R M} (z : ∀ w x, q.at' w = some x → ¬ Z x) (k : ∀ H w, G w → G (q.σ H w)) (L) :
    Tr (keepsC G Z) (occursC G Z) (fun _ _ => True) ((Mixed.ofQuery q).compile L : CProg β R R₂ M D₂ Y RY _) () := by
  refine Tr.bind (P := fun _ _ => True) ⟨z, fun _ _ _ => trivial⟩ fun _ _ _ => ?_
  dsimp only
  split
  · exact ⟨k, fun _ _ _ => ⟨z, fun _ _ _ => trivial⟩⟩
  · exact ⟨fun _ => k, fun _ _ _ => ⟨z, fun _ _ _ => trivial⟩⟩

/-- The outer list does not move the register off `G`. -/
theorem free_on {c : Prog R M (Q ⊕ Y) (SumR R RY) Bool} (h : On G (· = false) c) (i : Supp G M.init.1) (L) :
    Always (· = false) (Algo.den (freeS κ n c L false)) := by
  refine (On.sim (G := Clear G fun _ => False) (P := (· = false)) ?_ _ (init_clear i)).map fun _ e => e
  refine Tr.map (runS_on (P := fun o => ∀ a ∈ o, a = false) ?_) fun o _ e => by cases o; exacts [rfl, e _ rfl]
  refine Tr.map (Tr.simE (I := fun _ _ _ => True) (pre := fun | .inl (.inl (.inl o)), _ => keeps G (Y := Y) (.inl o) () | _, _ => True)
    (step := fun | .inl (.inl (.inl o)), r, _, _ => occurs G (RY := RY) (.inl o) r () () | _, _, _, _ => True)
    (P := fun a _ => a = false) (g := ()) ?_ ?_ trivial) fun o _ e => by
      rcases o with _ | a
      exacts [nofun, by rintro _ ⟨⟩; exact (e a rfl).choose_spec.1]
  · rintro ((((I | q) | x) | g) | y) L _ _ k -
    · exact ⟨k, fun j _ e => by rintro _ ⟨⟩; exact ⟨(), e, trivial⟩⟩
    · exact (query_ok (fun _ _ _ => id) k L).map fun _ _ _ _ _ => ⟨(), trivial, trivial⟩
    · cases x with
      | ask q => exact (ask_ok q L).mono fun _ _ _ _ _ => ⟨(), trivial, trivial⟩
      | prog => exact fun _ _ => ⟨(), trivial, trivial⟩
    · exact ⟨trivial, fun _ _ _ _ _ => ⟨(), trivial, trivial⟩⟩
    · exact ⟨trivial, fun _ _ _ _ _ => ⟨(), trivial, trivial⟩⟩
  · refine (Tr.subst (I := fun _ _ => True) ?_ h trivial).mono fun _ _ ⟨_, e, _⟩ => e
    rintro ((I | q) | q | y) _ _ k -
    iterate 2 exact ⟨k, fun _ _ e => ⟨(), e, trivial⟩⟩
    iterate 2 exact ⟨trivial, fun _ _ _ => ⟨(), trivial, trivial⟩⟩
end list

section multi
variable [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂} {k : ℕ} {A : Type} (cls : Q → Option A)

/-- No superposition query reads an inner input that has a class. -/
def spares : MOp β R R₂ M D₂ k ⊕ Y → Set A → Prop
  | .inl (.query m), _ => ∀ H w x, (m.F H).at' w = some x → cls x = none
  | _, _ => True

/-- The set with the class of `q`, if it has one. -/
def addClass (q : Q) (g : Set A) : Set A := (cls q).elim g (insert · g)

/-- The ghost state is the set of classes that classical reads and writes have met. A measurement finds nothing in the others. -/
def marks : ∀ x : MOp β R R₂ M D₂ k ⊕ Y, SumR MOpR RY x → Set A → Set A → Prop
  | .inl (.ap (.ask q)), _, g, g' | .inl (.ap (.prog q _)), _, g, g' | .inl (.peek q), _, g, g' => g' = addClass cls q g
  | .inl (.meas f), b, g, g' => g' = g ∧ ∃ v : Part R, (∀ x a, cls x = some a → a ∉ g → v x = none) ∧ b = f v
  | _, _, g, g' => g' = g

variable {cls}

theorem multi_marked {K₂ : Type} [LinearOrder K₂] (κ₁ : M.D ↪ K) (κ₂ : D₂ ↪ K₂) (n₁ n₂)
    {c : MProg β R R₂ M D₂ k (Q₂ ⊕ Y) (SumR R₂ RY) Bool} (h : Tr (spares cls) (marks cls) (fun a _ => a = false) c ∅) (L) :
    Always (· = false) (Algo.den (c.algo κ₁ κ₂ n₁ n₂ L)) := by
  refine free_on (G := Clear (M := M.held R₂ D₂ k) (fun _ => True) (cls · ≠ none)) (Tr.map (runS_on
    (P := fun o => ∀ a ∈ o, a.1 = false) ((Tr.simE (I := fun L g _ => ∀ x a, cls x = some a → a ∉ g → L.get x = none) ?_ h
      fun _ _ _ _ => rfl).mono fun _ _ e a m => (e a m).choose_spec.1)) fun o _ e => by cases o; exacts [rfl, e _ rfl])
    (init_clear fun _ _ => trivial) L
  have put : ∀ {L : Log Q R} {g q}, (∀ x a, cls x = some a → a ∉ g → L.get x = none) → ∀ {L'}, (L' = L ∨ ∃ r, L' = ⟨q, r⟩ :: L) →
      ∀ x a, cls x = some a → a ∉ addClass cls q g → L'.get x = none := fun {L g q} i L' e x a c m => by
    have : x ≠ q ∧ a ∉ g := by
      unfold addClass at m
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [← d, c] at m; exact m (.inl rfl)
      · cases e : cls q <;> rw [e] at m; exacts [m d, m (.inr d)]
    rcases e with rfl | ⟨r, rfl⟩
    exacts [i x a c this.2, (Log.get_cons_ne this.1 ..).trans (i x a c this.2)]
  rintro ((I | m | (q | ⟨q, r⟩) | q | f) | y) L g _ s i
  · exact ⟨fun _ _ _ _ _ => trivial, fun _ _ _ => by rintro _ ⟨⟩; exact ⟨g, rfl, i⟩⟩
  · have loads : ∀ l, Tr (keepsC (fun _ => True) (cls · ≠ none)) (occursC (fun _ => True) (cls · ≠ none)) (fun _ _ => True)
        (m.loads (β := β) (Y := Q₂ ⊕ Y) (RY := SumR R₂ RY) L l) () := fun l => by
      induction l with
      | nil => trivial
      | cons j l ih => exact ⟨fun _ _ _ _ => trivial, fun _ _ _ => ih⟩
    exact (loads _).bind fun _ _ _ => (query_ok (q := m.fed) (fun w x e n => n (s _ _ x e)) (fun _ _ _ => trivial) L).bind
      fun _ _ _ => (loads _).map fun _ _ _ => by rintro _ ⟨⟩; exact ⟨g, rfl, i⟩
  · exact (ask_ok q L).mono fun _ _ e a m => ⟨_, rfl, put i ((e a m).imp_right fun e => ⟨_, e⟩)⟩
  · rintro _ ⟨⟩; exact ⟨_, rfl, put i (.inr ⟨_, rfl⟩)⟩
  · refine (ask_ok q L).map fun o _ e => ?_
    rintro _ ⟨⟩
    rcases o with _ | a
    exacts [⟨_, rfl, put i (.inl rfl)⟩, ⟨_, rfl, put i ((e a rfl).imp_right fun e => ⟨_, e⟩)⟩]
  · refine ⟨trivial, fun b _ ⟨db, z, e⟩ => ?_⟩
    rintro _ ⟨⟩
    refine ⟨g, ⟨rfl, _, fun x a c m => ?_, e⟩, i⟩
    simp only [view, i x a c m, Option.none_or]
    split; exacts [z _ (by simp [c]), rfl]
  · exact ⟨trivial, fun _ _ _ => by rintro _ ⟨⟩; exact ⟨g, rfl, i⟩⟩
end multi

end QZero
end Sylvanite.Witness
