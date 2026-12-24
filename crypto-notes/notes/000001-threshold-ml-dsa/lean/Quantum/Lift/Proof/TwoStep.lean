import Quantum.Lift.Proof.TwoStepLaw
import Quantum.Lift.Proof.Blocks
import Quantum.Lift.Proof.Degree
/-! # The chain of games from two calls to one oracle -/
noncomputable section
namespace Quantum.TwoStep
open Classical Common Function Lifting MeasureTheory
open scoped ENNReal
variable {X Y U O M C I α : Type} [Fintype Y] [Nonempty Y] [Fintype O] [Nonempty O] (T : TwoStep X Y U O M C)

/-- The cells that the answer at x may read. -/
def block : M ⊕ X × Option C → X → Bool
  | .inl m, x => T.name x = some m
  | .inr c, x => c.1 = x
omit [Fintype O] [Nonempty O] in
theorem answer_plain (π : Equiv.Perm Y) (x : X) {o : M ⊕ X × Option C → Bool} (h : ∀ c, T.block c x → o c) :
    Law.Plain o (T.answer π x) 2 := by
  unfold answer
  split
  · rename_i m e
    exact ⟨h _ (by simp [block, e]), two_pos, fun _ => ⟨h _ (by simp [block]), one_pos, fun _ => trivial⟩⟩
  · exact ⟨h _ (by simp [block]), two_pos, fun _ => trivial⟩
omit [Fintype O] [Nonempty O] in
theorem answer_long (π : Equiv.Perm Y) {x : X} {m : M} (e : T.name x = some m) : T.answer π x =
    .ask (.inl m) fun c => .ask (.inr (x, some c)) fun o => .ret (T.move π.symm o) := by rw [answer, e]; rfl
omit [Fintype O] [Nonempty O] in
theorem answer_short (P : T.Apart) (π : Equiv.Perm Y) (y : Y) : T.answer π (T.short y) = .ask (.inr (T.short y, some (T.label (π y)))) .ret := by
  rw [answer, P.none, if_pos (Set.mem_range_self y), leftInverse_invFun P.short y]
theorem answer_law (P : T.Apart) (κ : PMF C) (π : Equiv.Perm Y) (x : X) :
    lazy (laws (fun _ => κ) T.cell) (T.answer π x) (fun _ => none) = T.merged κ π x := by
  cases e : T.name x with
  | some m =>
    have long : x ∉ Set.range T.short := P.not_short (by simp [e])
    rw [T.answer_long π e, merged, if_pos (by simp [e]), PMF.map_bind, lazy_ask_none _ rfl]
    refine congrArg κ.bind (funext fun c => ?_)
    rw [lazy_ask_none _ (@update_of_ne _ _ (_) _ _ (by simp) _ _)]
    simp only [laws, cell, long, if_false]
    rfl
  | none =>
    rw [answer, merged, e, if_neg (show ¬ (none : Option M).isSome by simp), lazy_ask_none _ rfl, labelled]
    refine (PMF.bind_pure _).trans ?_
    split <;> simp only [laws, cell, *, if_true, if_false, Set.mem_range_self, and_true]
theorem pure_inj {β : Type} {a b : β} (h : PMF.pure a = PMF.pure b) : a = b :=
  (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff a a).2 rfl)
theorem via_bind {Q Q' β γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β)
    (f : β → Prog Q R γ) : (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact (congrArg (h x).bind (funext ih)).trans (Law.bind_assoc ..).symm
variable (point : α → X) (good : I → α → C → Prop)
/-- The last step of the game with one oracle. -/
def check (i : I) (r : α × C) : Prog M (fun _ => C) Prop :=
  match T.name (point r.1) with
  | some m => do pure (good i r.1 r.2 ∧ (← call m) = r.2)
  | none => pure False
variable {T} {κ : PMF C} {ε δ : ℝ}
/-- On tables inside the supports, the challenge of a long input is the value of the one oracle at its name. -/
theorem last_fixed (P : T.Apart) (N : T.Near κ ε δ) (π : Equiv.Perm Y) {g : (z : M ⊕ X × Option C) → Two (fun _ => C) (fun _ => O) z}
    (hg : ∀ z, g z ∈ (laws (fun _ => κ) T.cell z).support) (a : α) (i : I) :
    fixed g (T.close point π a >>= fun r => left (T.check point good i r)) =
      fixed g ((T.verdict point good a i).via (T.answer π)) := by
  have both {β : Type} (K : O → Prog _ (Two (fun _ => C) fun _ => O) β) (K' : O → Prog _ (Two (fun _ => C) fun _ => O) β)
      (x : X) (h : ∀ o, fixed g (T.answer π x) = .pure o → fixed g (K o) = fixed g (K' o)) :
      fixed g (T.answer π x >>= K) = fixed g (T.answer π x >>= K') := by
    rw [bind_eq, bind_eq, fixed_bind', fixed_bind']
    unfold answer at h ⊢
    split at h <;> exact (PMF.pure_bind _ _).trans ((h _ rfl).trans (PMF.pure_bind _ fun o => fixed g (K' o)).symm)
  refine (congrArg (fixed g) (Law.bind_assoc ..)).trans (both _ _ _ fun o ho => ?_)
  refine (congrArg (fixed g) (Law.bind_assoc ..)).trans (both _ _ _ fun o' ho' => ?_)
  show fixed g (left (T.check point good i (a, T.ball o'))) = .pure _
  unfold check
  cases e : T.name (point a) with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, false_and]; rfl
  | some m =>
    have long : point a ∉ Set.range T.short := P.not_short (by simp [e])
    have c1 := hg (.inr (point a, some (g (.inl m))))
    simp only [laws, cell, long, if_false] at c1
    have c2 := given_support (N.label_ne (hg (.inl m))) c1
    rw [T.answer_long π e] at ho
    obtain rfl : T.move π.symm (g (.inr (point a, some (g (.inl m))))) = o := pure_inj ho
    rw [T.answer_short P, head_move, Equiv.apply_symm_apply] at ho'
    obtain rfl : g (.inr _) = o' := pure_inj ho'
    have c3 := hg (.inr (T.short (π.symm (T.head (g (.inr (point a, some (g (.inl m))))))),
      some (T.label (T.head (g (.inr (point a, some (g (.inl m)))))))))
    simp only [laws, cell, Set.mem_range_self, if_true, and_true] at c3
    have c4 := (given_support (N.label_ball _) c3).trans c2
    show PMF.pure (_ ∧ g (.inl m) = _) = _
    simp only [c4, Option.isSome_some, and_true, true_and]
variable (ω : PMF I) (A : I → Prog X (fun _ => O) α)
variable (T) in
/-- The whole game with two calls, as one program. -/
def whole : Prog X (fun _ => O) Prop := ((fun i => (i, i)) <$> sample ω) >>= fun y => A y.1 >>= (T.verdict point good · y.2)
omit [Fintype Y] [Nonempty Y] in
theorem two_eq : T.two point ω good A = (Env.random fun _ => unif O).Pr (T.whole point good ω A) := rfl
theorem via_blocks (P : T.Apart) (π : Equiv.Perm Y) {β : Type} (p : Prog X (fun _ => O) β) :
    lazy (laws (fun _ => κ) T.cell) (p.via (T.answer π)) (fun _ => none) = lazy (T.merged κ π) p fun _ => none := by
  refine blocks T.block (fun c x x' a b => ?_) (T.answer π) 2 (fun x => T.answer_plain π x fun _ h => h) (T.answer_law P κ π) _
  rcases c with m | c
  · exact P.name x x' m (by simpa [block] using a) (by simpa [block] using b)
  · exact (by simpa [block] using a : c.1 = x).symm.trans (by simpa [block] using b)
/-- Answers the calls on the left from g. -/
def fixLeft {Q Z : Type} {R : Q → Type} {W : Z → Type} (g : (x : Q) → R x) : (y : Q ⊕ Z) → Prog Z W (Two R W y)
  | .inl x => pure (g x)
  | .inr z => call z
theorem fixed_aside {Q Z β : Type} {R : Q → Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (g : (x : Q) → R x)
    (p : Prog (Q ⊕ Z) (Two R W) β) (S) : fixed g (Prod.fst <$> p.serve (keeps ν) S) =
      lazy ν (p.via (fixLeft g)) S := by
  induction p generalizing S with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b S)
  | ask x k ih =>
    rcases x with x | z
    · exact ih (g x) S
    · show fixed g (Prod.fst <$> (keeps ν (.inr z) S).bind _) = lazy ν (.ask z _) S
      simp only [keeps, lazy]
      cases S z with
      | none => exact congrArg (ν z).bind (funext fun v => ih v _)
      | some v => exact ih v S
omit [Fintype O] [Nonempty O] in
theorem asks_fixed (π : Equiv.Perm Y) (x : X) :
    (T.asks x).via (fixLeft (R := fun _ => Y) (Sum.elim π π.symm)) = T.answer π x := by
  unfold asks answer
  split
  · rfl
  · by_cases hx : x ∈ Set.range T.short
    · rw [if_pos hx, if_pos hx]; rfl
    · rw [if_neg hx, if_neg hx]; rfl
theorem teller_eq (P : T.Apart) (π : Equiv.Perm Y) :
    (Env.fixed (R := fun _ => Y) (Sum.elim π π.symm)).Pr ((T.teller point ω good κ).run A ()) =
      (Env.random (T.merged κ π)).Pr (T.whole point good ω A) := by
  simp only [Env.Pr, law_random, law_fixed]
  rw [← via_blocks P π, Layer.run, aside, fixed_aside]
  have e : ((T.teller point ω good κ).first () >>= fun y => (A y.1).serve (T.teller point ω good κ).host y.2 >>= fun r =>
      (T.teller point ω good κ).last r.1 r.2) = (T.whole point good ω A).via T.asks := by
    refine congrArg (Prog.draw ω) (funext fun i => ?_)
    refine Eq.trans ?_ (via_bind T.asks (A i) (T.verdict point good · i)).symm
    show (A i).serve (fun x i => (·, i) <$> T.asks x) i >>= _ = _
    rw [serve_via (fun _ => T.asks) (A i) i]
    exact Law.map_bind ..
  have v {Q Q' Q'' β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (f : (x : Q) → Prog Q' R' (R x))
      (f' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R β) : (p.via f).via f' = p.via fun x => (f x).via f' := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact (via_bind f' (f x) _).trans (congrArg (Prog.bind _) (funext ih))
  rw [e, show (T.teller point ω good κ).ν = laws (fun _ => κ) T.cell from funext fun z => by cases z <;> rfl]
  exact congrArg (fun p => (lazy (laws (fun _ => κ) T.cell) p (fun _ => none) True).toReal)
    ((v T.asks _ _).trans (congrArg (fun f => (T.whole point good ω A).via f) (funext (asks_fixed π))))
variable {K : Type} [Fintype K] [Nonempty K] (E : K → Equiv.Perm Y)
theorem one_eq (P : T.Apart) (N : T.Near κ ε δ) : T.one point ω good κ ((T.merge point E).run A) =
    (∑ k, (Env.random (T.merged κ (E k))).Pr (T.whole point good ω A)) / Fintype.card K := by
  have each (k : K) : (ω.bind fun i => lazy (laws (fun _ => κ) T.cell) (((A i).serve (T.merge (I := I) point E).host k >>=
      fun r => (T.merge (I := I) point E).last r.1 r.2) >>= fun r => left (T.check point good i r)) fun _ => none) =
      lazy (T.merged κ (E k)) (T.whole point good ω A) fun _ => none := by
    let π := E k
    rw [← via_blocks P π]
    · refine congrArg ω.bind (funext fun i => eq_of_means fun φ => ?_)
      obtain ⟨Ω, _, μ, _, val, sup, law⟩ := Hiding.tables _ _ (laws (fun _ : M => κ) T.cell)
      refine ((law _ _ φ).2.trans (lintegral_congr fun g => congrArg (Common.avg · φ) ?_)).trans (law _ _ φ).2.symm
      have e : ((A i >>= (T.verdict point good · i)).via (T.answer π)) =
          (A i).via (T.answer π) >>= fun a => (T.verdict point good a i).via (T.answer π) := via_bind _ _ _
      refine Eq.trans ?_ (congrArg (fixed (val g)) e.symm)
      show fixed (val g) (((A i).serve (fun x k => (·, k) <$> T.answer (E k) x) k >>= fun r =>
        (T.merge (I := I) point E).last r.1 r.2) >>= fun r => left (T.check point good i r)) = _
      rw [serve_via (fun k => T.answer (E k)) (A i) k]
      refine (congrArg (fixed (val g)) ((Law.bind_assoc ..).trans (Law.map_bind ..))).trans ?_
      refine (fixed_bind' ..).trans (Eq.trans ?_ (fixed_bind' ..).symm)
      exact congrArg _ (funext fun a => last_fixed point good P N π (sup g) a i)
  have all : lazy (fun _ : M => κ) (sample ω >>= fun i => (T.merge point E).run A i >>= T.check point good i) (fun _ => none) =
      (unif K).bind fun k => lazy (T.merged κ (E k)) (T.whole point good ω A) fun _ => none := by
    simp only [← each]
    rw [PMF.bind_comm]
    refine congrArg ω.bind (funext fun i => ?_)
    show lazy _ ((T.merge point E).run A i >>= T.check point good i) _ = _
    rw [Layer.run, aside_eq_low, lazy_aside, beside_none]
    rfl
  simp only [Env.Pr, law_random]
  rw [← Range.avg, ← Wise.sum_unif]
  refine (congrArg (fun p : PMF Prop => (p True).toReal) ((law_random _ _).trans all)).trans ?_
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul]
theorem twoSteps : TwoSteps := by
  intro X Y U O M C I K α _ _ _ _ _ _ T E point A q d h ω good κ c L L'
  have three (x) : Law.Plain (Sum.elim (fun _ => true) fun _ => true) (T.asks x) 3 := by
    unfold asks
    split
    · exact ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩⟩
    · split
      · exact ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩
      · exact ⟨rfl, by omega, fun _ => trivial⟩
  refine ⟨fun ε δ P N => ?_, ⟨fun x k _ => ⟨_, T.answer_plain (E k) x fun c _ => by cases c <;> rfl, rfl⟩, fun i k _ => ?_⟩,
    fun x i _ => ⟨_, three x, rfl⟩, fun _ i _ => ?_⟩
  · intro D
    obtain ⟨caps, same⟩ := around_meets A (fun _ : Unit => (fun i => (i, i)) <$> sample ω) (T.verdict point good) (n₁ := 0)
      (n₂ := 2) c (fun _ _ _ => trivial) fun _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    have e (ν) : (Env.random ν).Pr (T.whole point good ω A.shadow) = (Env.random ν).Pr
        ((A.around (fun _ : Unit => (fun i => (i, i)) <$> sample ω) (T.verdict point good)).shadow ()) := by
      simp only [Env.Pr, Env.law, whole, same () _ _ _]
    have hD : (2 * (1 : ℕ) * q + (0 + h + 2 : ℕ) : ℝ) = D := by simp only [D]; push_cast; ring
    have s1 := Weights.mixed X _ _ 1 q d _ caps (T.balled κ) (fun _ => unif O) ε N.ε0 N.mix
    have s2 := Weights.tilted X _ _ 1 q d _ caps (T.balled κ) (fun x => (unif Y).bind (T.labelled x)) δ N.δ0 N.tilt_short
    have s3 := Weights.permuted X _ _ 1 q d _ caps Y ⟨T.short, P.short⟩ T.labelled fun x hx y y' => by
      simp only [labelled, show x ∉ Set.range T.short from hx, if_false]
    have s4 := Range.avg_near fun π : Equiv.Perm Y =>
      Weights.tilted X _ _ 1 q d _ caps (fun x => T.labelled x (π (invFun T.short x))) (T.merged κ π) δ N.δ0 (N.tilt_long P π)
    rw [two_eq, one_eq point good ω _ E P N]
    simp only [sprp, L', teller_eq point good ω _ P, e]
    simp only [hD, Range.avg, Embedding.coeFn_mk] at s1 s2 s3 s4
    refine le_trans ?_ (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right (neg_le_abs _) _) _) _) _)
    linarith [(abs_le.1 s1).2, (abs_le.1 s2).1, (abs_le.1 s3).2, (abs_le.1 s4).1]
  · have all (p : Prog X (fun _ => O) α) : (T.merge (I := I) point E).Mine (fun _ => true) (Sum.elim (fun _ => true) fun _ => true) p k 4 := by
      induction p with
      | ret a =>
        have two (x) : Law.Calls (Sum.elim (fun _ => true) fun _ => true) (T.answer (E k) x) 2 :=
          (T.answer_plain (E k) x fun c _ => by cases c <;> rfl).calls
        exact calls_bind_add (a := 2) (b := 2) (two _) fun _ => calls_bind_add (a := 2) (b := 0) (two _) fun _ => trivial
      | draw p k ih => exact fun b _ => ih b
      | ask x k ih => exact (if_pos rfl).mpr ih
    exact all _
  · have all (p : Prog X (fun _ => O) α) : L'.Mine (fun _ => true) (Sum.elim (fun _ => true) fun _ => true) p i 6 := by
      induction p with
      | ret a => exact calls_bind_add (a := 3) (b := 3) (three _).calls fun _ => calls_bind_add (a := 3) (b := 0) (three _).calls fun _ => trivial
      | draw p k ih => exact fun b _ => ih b
      | ask x k ih => exact (if_pos rfl).mpr ih
    exact all _
end Quantum.TwoStep
