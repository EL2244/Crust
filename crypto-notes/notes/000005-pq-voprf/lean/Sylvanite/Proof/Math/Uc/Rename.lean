import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Sampler.Basic
/-! Filing the output parts of a random oracle's answers under other names. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q A O N Rest β : Type} [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]

theorem rom_run_hon {R : Q → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (c : Comp Q R β) :
    (rom Q R).run (hon c) = (c.run (ro (unif R)) []).map Prod.fst :=
  (PMF.pure_bind ..).trans (congrArg _ (run_hon (M := rom Q R) c _))

section two
variable [DecidableEq N] [∀ q : Q ⊕ N, Fintype (SumR (fun _ => A) (fun _ => O) q)]
  [∀ q : Q ⊕ N, Nonempty (SumR (fun _ => A) (fun _ => O) q)]

theorem rom_two (c : Comp (Q ⊕ N) (SumR (fun _ => A) fun _ => O) β) :
    (rom (Q ⊕ N) _).run (hon c) =
      (c.run (prodH (ro (unif fun _ : Q => A)) (ro (unif fun _ : N => O))) ([], [])).map Prod.fst := by
  have := run_ro_split (unif (SumR (fun _ : Q => A) fun _ : N => O)) c []
  have e1 : (fun q : Q => unif (SumR (fun _ : Q => A) fun _ : N => O) (.inl q)) = unif fun _ : Q => A :=
    funext fun q => congrArg (@PMF.uniformOfFintype A · _) (Subsingleton.elim ..)
  have e2 : (fun q : N => unif (SumR (fun _ : Q => A) fun _ : N => O) (.inr q)) = unif fun _ : N => O :=
    funext fun q => congrArg (@PMF.uniformOfFintype O · _) (Subsingleton.elim ..)
  rw [e1, e2] at this
  rw [rom_run_hon]
  exact Eq.trans (by rw [PMF.map_comp]; rfl) (congrArg (PMF.map Prod.fst) this)

/-- The second oracle may be a table that the program fills from its own coins. -/
theorem rom_inside (c : Comp (Q ⊕ N) (SumR (fun _ => A) fun _ => O) β) :
    (rom (Q ⊕ N) _).run (hon c) =
      (Rom Q A).run (hon (Prod.fst <$> c.sim (keepL (ro (unif fun _ : N => O))) [])) := by
  rw [rom_two, rom_run_hon, run_map, run_keepL, PMF.map_comp, PMF.map_comp]; rfl
end two

/-- A uniform answer with a fresh output in place of its own is uniform. -/
theorem unif_patch (split : A ≃ O × Rest) :
    ((PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype O).map (a, ·)).map
      (fun p => split.symm (p.2, (split p.1).2)) = PMF.uniformOfFintype A := by
  have : Fintype Rest := Fintype.ofInjective
    (fun r => split.symm (Classical.arbitrary O, r)) fun a b e => by simpa using e
  have : Nonempty Rest := ⟨(split (Classical.arbitrary A)).2⟩
  rw [← uniform_map_equiv split.symm, uniform_prod]
  simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp, Function.comp_def,
    Equiv.apply_symm_apply, PMF.bind_const]
  exact PMF.bind_comm ..

theorem unif_fst (split : A ≃ O × Rest) :
    (PMF.uniformOfFintype A).map (fun a => (split a).1) = PMF.uniformOfFintype O := by
  have : Fintype Rest := Fintype.ofInjective
    (fun r => split.symm (Classical.arbitrary O, r)) fun a b e => by simpa using e
  have : Nonempty Rest := ⟨(split (Classical.arbitrary A)).2⟩
  rw [← uniform_map_equiv split.symm, uniform_prod]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Equiv.apply_symm_apply]
  exact (congrArg _ (funext fun a => PMF.map_const ..)).trans (PMF.bind_pure _)

variable [DecidableEq N] (split : A ≃ O × Rest)

omit [DecidableEq Q] [DecidableEq N] in
theorem Clash.cons {u : List (RQ Q N)} (h : Clash u) (x) : Clash (x :: u) :=
  h.imp (fun ⟨q, n, a, b⟩ => ⟨q, n, .tail _ a, .tail _ b⟩)
    fun ⟨q, n, q', n', a, b, c⟩ => ⟨q, n, q', n', .tail _ a, .tail _ b, c⟩

namespace Rename
abbrev LA (Q A : Type) := Log Q fun _ => A

noncomputable def hA (x : RQ Q N) (s : List (RQ Q N) × LA Q A) : PMF (A × List (RQ Q N) × LA Q A) :=
  (x.semA.run (ro (unif fun _ => A)) s.2).map fun o => (o.1, x :: s.1, o.2)

noncomputable def hB (x : RQ Q N) (s : List (RQ Q N) × LA Q A × LA N O) :
    PMF (A × List (RQ Q N) × LA Q A × LA N O) :=
  ((x.semB split).run (prodH (ro (unif fun _ => A)) (ro (unif fun _ => O))) s.2).map
    fun o => (o.1, x :: s.1, o.2)

structure Rel (s : List (RQ Q N) × LA Q A) (t : List (RQ Q N) × LA Q A × LA N O) : Prop where
  trace : s.1 = t.1
  plain : ∀ q, .plain q ∈ s.1 → ∃ a, s.2.get q = some a ∧ t.2.1.get q = some a
  named : ∀ q n, .named q n ∈ s.1 → ∃ a y, t.2.1.get q = some a ∧ t.2.2.get n = some y ∧
    s.2.get q = some (split.symm (y, (split a).2))
  new : ∀ q, .plain q ∉ s.1 → (∀ n, .named q n ∉ s.1) → s.2.get q = none ∧ t.2.1.get q = none
  newName : ∀ n, (∀ q, .named q n ∉ s.1) → t.2.2.get n = none

theorem step (x : RQ Q N) {s t} (h : Rel split s t) (hc : ¬ Clash (x :: s.1)) :
    ∃ (γ : Type) (μ : PMF γ) (f : γ → _) (g : γ → _), hA x s = μ.map f ∧ hB split x t = μ.map g ∧
      ∀ c, (f c).1 = (g c).1 ∧ Rel split (f c).2 (g c).2 := by
  obtain ⟨u, L⟩ := s
  obtain ⟨_, L', G⟩ := t
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h
  simp only [Clash, not_or, not_exists, not_and, not_not] at hc h1 h2 h3 h4
  simp only [List.mem_cons] at hc
  have old : x ∈ u → Rel split (x :: u, L) (x :: u, L', G) := fun hx =>
    have e : ∀ y, y ∈ x :: u ↔ y ∈ u := fun y => by simp +contextual [or_imp, iff_def, hx]
    ⟨rfl, by simpa only [e] using h1, by simpa only [e] using h2, by simpa only [e] using h3,
      by simpa only [e] using h4⟩
  cases x with
  | plain q =>
    by_cases hq : RQ.plain q ∈ u
    · obtain ⟨a, e, e'⟩ := h1 q hq
      exact ⟨Unit, .pure (), fun _ => (a, .plain q :: u, L), fun _ => (a, .plain q :: u, L', G),
        by simp [hA, RQ.semA, ro_of_some _ e, PMF.pure_map],
        by simp [hB, RQ.semB, prodH, ro_of_some _ e', PMF.pure_map], fun _ => ⟨rfl, old hq⟩⟩
    · have hn : ∀ n, RQ.named q n ∉ u := fun n e => hc.1 q n (.inl rfl) (.inr e)
      obtain ⟨e, e'⟩ := h3 q hq hn
      refine ⟨A, .uniformOfFintype A, fun a => (a, .plain q :: u, ⟨q, a⟩ :: L),
        fun a => (a, .plain q :: u, ⟨q, a⟩ :: L', G),
        by simp [hA, RQ.semA, ro_of_none _ e, PMF.map_comp, Function.comp_def],
        by simp [hB, RQ.semB, prodH, ro_of_none _ e', PMF.map_comp, Function.comp_def],
        fun a => ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
      · rintro q' (_ | ⟨_, m⟩)
        · simp
        · obtain ⟨b, x, y⟩ := h1 q' m
          exact ⟨b, Log.Le.cons e a _ _ x, Log.Le.cons e' a _ _ y⟩
      · rintro q' n (_ | ⟨_, m⟩)
        obtain ⟨b, y, x1, x2, x3⟩ := h2 q' n m
        exact ⟨b, y, Log.Le.cons e' a _ _ x1, x2, Log.Le.cons e a _ _ x3⟩
      · intro q' m m'
        simp only [List.mem_cons, not_or, RQ.plain.injEq, reduceCtorEq, not_false_eq_true, true_and] at m m'
        simpa only [Log.get_cons_ne m.1] using h3 q' m.2 m'
      · exact fun n m => h4 n fun q' x => m q' (.tail _ x)
  | named q n =>
    by_cases hq : RQ.named q n ∈ u
    · obtain ⟨a, y, e, e', e''⟩ := h2 q n hq
      exact ⟨Unit, .pure (), fun _ => (split.symm (y, (split a).2), .named q n :: u, L),
        fun _ => (split.symm (y, (split a).2), .named q n :: u, L', G),
        by simp [hA, RQ.semA, ro_of_some _ e'', PMF.pure_map],
        by simp [hB, RQ.semB, prodH, ro_of_some _ e, ro_of_some _ e', PMF.pure_map],
        fun _ => ⟨rfl, old hq⟩⟩
    · obtain ⟨e, e'⟩ := h3 q (fun x => hc.1 q n (.inr x) (.inl rfl)) fun n' x =>
        hq (((hc.2 q n q n' (.inl rfl) (.inr x)).1 rfl) ▸ x)
      have e'' := h4 n fun q' x => hq (((hc.2 q n q' n (.inl rfl) (.inr x)).2 rfl) ▸ x)
      refine ⟨A × O, (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype O).map (a, ·),
        fun p => (split.symm (p.2, (split p.1).2), .named q n :: u,
          ⟨q, split.symm (p.2, (split p.1).2)⟩ :: L),
        fun p => (split.symm (p.2, (split p.1).2), .named q n :: u, ⟨q, p.1⟩ :: L', ⟨n, p.2⟩ :: G),
        ?_, ?_,
        fun p => ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
      · simp only [hA, RQ.semA, run_ask, ro_of_none _ e, unif]
        conv_lhs => rw [← unif_patch split, PMF.map_comp, PMF.map_comp]
        rfl
      · simp [hB, RQ.semB, prodH, ro_of_none _ e', ro_of_none _ e'', PMF.map_comp, PMF.map_bind,
          PMF.bind_map, Function.comp_def, PMF.pure_map]
        rfl
      · rintro q' (_ | ⟨_, m⟩)
        obtain ⟨b, x, y⟩ := h1 q' m
        exact ⟨b, Log.Le.cons e _ _ _ x, Log.Le.cons e' _ _ _ y⟩
      · rintro q' n' (_ | ⟨_, m⟩)
        · exact ⟨p.1, p.2, by simp, by simp, by simp⟩
        · obtain ⟨b, y, x1, x2, x3⟩ := h2 q' n' m
          exact ⟨b, y, Log.Le.cons e' _ _ _ x1, Log.Le.cons e'' _ _ _ x2, Log.Le.cons e _ _ _ x3⟩
      · intro q' m m'
        have ne : q' ≠ q := by rintro rfl; exact m' n (.head _)
        simpa only [Log.get_cons_ne ne] using
          h3 q' (fun x => m (.tail _ x)) fun n x => m' n (.tail _ x)
      · intro n' m
        have ne : n' ≠ n := by rintro rfl; exact m q (.head _)
        simpa only [Log.get_cons_ne ne] using h4 n' fun q x => m q (.tail _ x)

omit [DecidableEq N] in
theorem hA_trace {x : RQ Q N} {s} : ∀ o ∈ (hA (A := A) x s).support, o.2.1 = x :: s.1 := by
  intro o ho
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  rfl

omit [DecidableEq Q] [Fintype A] [Nonempty A] [DecidableEq N] in
theorem run_traced {Y σ : Type} {RY : Y → Type} (g : RQ Q N → Comp Y RY A)
    (h : ∀ y, σ → PMF (RY y × σ)) (c : RProg Q N A β) (s : σ) :
    (((traced c).subst g).run h s).map Prod.fst =
      (c.run (fun x (t : List (RQ Q N) × σ) => ((g x).run h t.2).map fun o => (o.1, x :: t.1, o.2))
        ([], s)).map fun o => (o.1, o.2.1) := by
  rw [run_subst, traced, run_sim, PMF.map_comp]
  congr 2
  funext x t
  simp [compose, PMF.map_comp, Function.comp_def]
end Rename
open Rename

/-- **Renaming.** Until queries and names clash, it does not matter whether the output part of an
answer comes from the oracle or from a second oracle at the name. -/
theorem rename [∀ q : Q ⊕ N, Fintype (SumR (fun _ => A) (fun _ => O) q)]
    [∀ q : Q ⊕ N, Nonempty (SumR (fun _ => A) (fun _ => O) q)] (c : RProg Q N A β) :
    Lift (fun x y => Clash x.2 ∨ x = y) 0 ((Rom Q A).run (hon ((traced c).subst RQ.semA)))
      ((rom (Q ⊕ N) _).run (hon ((traced c).subst (RQ.semB split)))) ∧
    Lift (fun y x => Clash x.2 ∨ x = y) 0
      ((rom (Q ⊕ N) _).run (hon ((traced c).subst (RQ.semB split))))
      ((Rom Q A).run (hon ((traced c).subst RQ.semA))) := by
  rw [rom_two, rom_run_hon, run_traced, run_traced]
  have init : Rel split (([] : List (RQ Q N)), []) ([], [], []) := by constructor <;> simp
  have hb : ∀ x (s : List (RQ Q N) × LA Q A), Clash s.1 → ∀ o ∈ (hA x s).support, Clash o.2.1 :=
    fun x s h o ho => hA_trace o ho ▸ h.cons x
  constructor
  · refine Lift.map_iff ((run_until_bad (h := hA) (h' := hB split) (Rel split) (fun s => Clash s.1)
      (fun _ => False) hb (by simp) ?_ c init).mono ?_ le_rfl)
    · intro x s t h _ _
      by_cases hc : Clash (x :: s.1)
      · exact Lift.of_forall fun a ha _ _ => .inl (hA_trace a ha ▸ hc)
      · obtain ⟨γ, μ, f, g, e, e', r⟩ := step split x h hc
        rw [e, e']; exact Lift.of_map _ _ _ fun c _ => .inr (.inr (r c))
    · rintro a b (h | h | h)
      exacts [.inl h, h.elim, .inr (Prod.ext h.1 h.2.trace)]
  · refine Lift.map_iff ((run_until_bad (h := hB split) (h' := hA) (fun t s => Rel split s t)
      (fun _ => False) (fun s => Clash s.1) (by simp) hb ?_ c init).mono ?_ le_rfl)
    · intro x t s h _ _
      by_cases hc : Clash (x :: s.1)
      · exact Lift.of_forall fun _ _ a ha => .inr (.inl (hA_trace a ha ▸ hc))
      · obtain ⟨γ, μ, f, g, e, e', r⟩ := step split x h hc
        rw [e, e']; exact Lift.of_map _ _ _ fun c _ => .inr (.inr ⟨(r c).1.symm, (r c).2⟩)
    · rintro a b (h | h | h)
      exacts [h.elim, .inl h, .inr (Prod.ext h.1.symm h.2.trace)]

/-- The two forms of the first hybrid. -/
theorem hyb_rename {F Leak α : Type} [Field F] [DecidableEq F] {S : Scheme Q (fun _ => A) Leak}
    {C : S.ClientSim} {P : Shape S C O F} (U : Aux P) (bytes : O → Bytes) {free : Q → Prop}
    (v : Bool) (lim : ℕ∞) (Z : Env (Rom Q A) free Leak α) :
    Lift (fun x y => Clash x.2 ∨ x = y) 0 (hybA U bytes v lim Z) (hybB U bytes v lim Z) ∧
    Lift (fun y x => Clash x.2 ∨ x = y) 0 (hybB U bytes v lim Z) (hybA U bytes v lim Z) :=
  @rename Q A O Point P.Rest _ _ _ _ _ _ _ P.split (_) (_) _

end Sylvanite.Final.Uc
