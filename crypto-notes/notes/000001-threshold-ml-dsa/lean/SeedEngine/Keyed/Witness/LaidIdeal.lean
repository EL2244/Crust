import SeedEngine.Keyed.Main
/-! # The ideal world with pages and own lists is the functionality with a written simulator

The simulator keeps digests and pages as an oracle of its own, and its code never inverts the map from pages to the answer for a coin. -/
noncomputable section
namespace SeedEngine.Keyed.Witness.Laid
set_option linter.unusedSimpArgs false
open Common Finset Function Classical Setting Keyed.Proof
variable {G : Setting} [G.Chosen] {K : G.Keying} (X : G.Profile) (M : G.Program → G.Matching) (fill : G.Fill) (Y : G.Paging)

section General
variable {Q Q' Z σ α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- A host that hands further calls on. -/
def lift (h : (c : Q) → σ → Prog Q' R' (R c × σ)) : (c : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R V c × σ)
  | .inl c, f => (h c f).via fun z => call (R := Two R' V) (.inl z)
  | .inr r, f => (·, f) <$> call (R := Two R' V) (.inr r)

theorem swap (ν : (z : Z) → PMF (V z)) (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (B : Prog (Q ⊕ Z) (Two R V) α) (T) (f : σ) :
    (fun r => r.1.1) <$> (B.serve (keeps ν) T).serve h f = (fun r => r.1.1) <$> (B.serve (lift h) f).serve (keeps ν) T := by
  induction B using Prog.induction_do generalizing T f with
  | hp a => rfl
  | hs _ p k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc c k ih =>
    rcases c with c | r
    · simp only [serve_seq, serve_call, keeps, lift, serve_via, serve_still, via_self, bind_map_left, map_bind, ih, serve_map]
    · cases e : T r <;>
        simp only [serve_seq, serve_call, keeps, lift, e, bind_map_left, map_bind, ih, serve_map, serve_sample, serve_pure, pure_bind,
          map_pure, Functor.map_map]

theorem split (μ : (z : Q) → PMF (R z)) (ν : (z : Z) → PMF (V z)) (ρ : (z : Q ⊕ Z) → PMF (Two R V z)) (h₁ : ∀ z, ρ (.inl z) = μ z)
    (h₂ : ∀ z, ρ (.inr z) = ν z) (q : Prog (Q ⊕ Z) (Two R V) α) (T : (z : Q ⊕ Z) → Option (Two R V z)) :
    (lawWith (Env.random ρ).answer q T).map Prod.fst =
      (lawWith (Env.random μ).answer (Prod.fst <$> q.serve (keeps ν) fun r => T (.inr r)) fun z => T (.inl z)).map Prod.fst := by
  induction q generalizing T with
  | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map Prod.fst (a, fun z => T (.inl z))).symm
  | draw p k ih =>
    show (p.bind _).map _ = (p.bind _).map _
    rw [PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b T)
  | ask c k ih =>
    rcases c with z | r
    · show (((Env.random ρ).answer (.inl z) T).bind _).map _ = (((Env.random μ).answer z fun z => T (.inl z)).bind _).map _
      cases e : T (.inl z) with
      | some v =>
        simp only [Env.random, e, PMF.pure_bind]
        exact ih v T
      | none =>
        simp only [Env.random, e, PMF.bind_map, PMF.map_bind, h₁]
        refine congrArg _ (funext fun v => (ih v _).trans ?_)
        refine congrArg₂ (fun x y => (lawWith (Env.random μ).answer (Prod.fst <$> (k v).serve (keeps ν) x) y).map Prod.fst)
          (funext fun r => ?_) (funext fun y => ?_)
        · simp
        by_cases c : y = z
        · subst c; simp
        · simp [c]
    · cases e : T (.inr r) with
      | some v =>
        have : (Prog.ask (.inr r) k).serve (keeps ν) (fun r => T (.inr r)) = (k v).serve (keeps ν) (fun r => T (.inr r)) := by
          simp only [Prog.serve, keeps, e]; rfl
        rw [this, ← ih v T]
        simp only [lawWith, Env.random, e, PMF.pure_bind]
      | none =>
        have : (Prog.ask (.inr r) k).serve (keeps ν) (fun r => T (.inr r)) =
            .draw (ν r) fun v => (k v).serve (keeps ν) (update (fun r => T (.inr r)) r (some v)) := by
          simp only [Prog.serve, keeps, e]; rfl
        rw [this]
        show (((Env.random ρ).answer (.inr r) T).bind _).map _ = ((ν r).bind _).map _
        simp only [Env.random, e, PMF.bind_map, PMF.map_bind, h₂]
        refine congrArg _ (funext fun v => (ih v _).trans ?_)
        refine congrArg₂ (fun x y => (lawWith (Env.random μ).answer (Prod.fst <$> (k v).serve (keeps ν) x) y).map Prod.fst)
          (funext fun y => ?_) (funext fun r => by simp)
        by_cases c : y = r
        · subst c; simp
        · simp [c]
end General

theorem names_only {β : Type} (p : Prog G.Hash (Hash.Ans G) β) (h : p.Calls Hash.expands 0) :
    p.via Y.expand = p.via fun z => call (R := Two (Hash.Ans G) Y.Ans) (.inl z) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ p k ih => simp only [via_bind, via_sample]; exact congrArg _ (funext fun b => ih b (h b))
  | hc z k ih =>
    have e : Y.expand z = call (R := Two (Hash.Ans G) Y.Ans) (.inl z) := by
      have := h.1
      rcases z with _ | _ | ⟨_, _ | _, _⟩ | _ <;> first | rfl | exact absurd this (show ¬ 1 ≤ 0 by decide)
    simp only [via_bind, via_call, e]
    refine congrArg _ (funext fun b => ih b ?_)
    have := h.2 b
    rw [Nat.zero_sub] at this
    exact this

/-- The code of the functionality. -/
abbrev fc : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func) := fun | .inl c => user X c | .inr c => adversary M c

/-- Calls of the hash as calls of the adversary. -/
def up : (w : G.Hash ⊕ Y.Raw) → Prog (G.Both ⊕ Y.Raw) (Two (Both.Ans G) Y.Ans) (Two (Hash.Ans G) Y.Ans w)
  | .inl z => call (R := Two (Both.Ans G) Y.Ans) (.inl (.inr (.hash z)))
  | .inr r => call (R := Two (Both.Ans G) Y.Ans) (.inr r)

/-- The first coin goes through pages, and all other calls go on. -/
def turn : (c : G.Both) → Prog (G.Both ⊕ Y.Raw) (Two (Both.Ans G) Y.Ans) (Both.Ans G c)
  | .inr (.hash z) => (Y.expand z).via (up Y)
  | c => call (R := Two (Both.Ans G) Y.Ans) (.inl c)

theorem turn_step (c : G.Both) (f : G.Func) : (turn Y c).serve (lift (fc X M)) f = (fc X M c f).via Y.expand := by
  have rest (c : G.Both) (h : (fc X M c f).Calls Hash.expands 0) :
      (call (R := Two (Both.Ans G) Y.Ans) (.inl c)).serve (lift (fc X M)) f = (fc X M c f).via Y.expand := by
    rw [serve_call, names_only Y _ h]; rfl
  rcases c with c | c
  · refine rest _ ?_
    cases c with
    | draw i => simp only [user]; split_ifs; exacts [fun _ => trivial, trivial]
    | start i x priv =>
      simp only [user]
      split
      · trivial
      · split_ifs
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
    | _ => trivial
  · cases c with
    | hash z =>
      have e : (fun x s => (up Y x).serve (lift (fc X M)) s) = fun x (s : G.Func) => (·, s) <$> call x := by
        funext x s; rcases x with z | r <;> rfl
      simp only [turn, serve_via, e, serve_still, via_self, adversary, via_map, via_call]
    | enter i n e o =>
      refine rest _ ?_
      simp only [adversary]
      repeat' split
      all_goals first | trivial | exact fun _ => trivial
    | _ => exact rest _ trivial

/-- The simulator of the form with pages and own lists. -/
def simK : (c : G.Call ⊕ Y.Raw) → G.Desk × G.Sim →
    Prog (G.Both ⊕ Y.Raw) (Two (Both.Ans G) Y.Ans) (Two (Call.Ans G) Y.Ans c × G.Desk × G.Sim)
  | .inl c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> ((desk X fill c s.1).serve (front X M) s.2).via (turn Y)
  | .inr r, s => (·, s) <$> call (R := Two (Both.Ans G) Y.Ans) (.inr r)

theorem joined {α : Type} (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) (d : G.Desk) (s : G.Sim) (f : G.Func) :
    Prod.fst <$> (Prod.fst <$> A.serve (simK X M fill Y) (d, s)).serve (lift (fc X M)) f =
      Prod.fst <$> A.serve (Y.host (jointFilled X M fill)) (d, s, f) := by
  rw [serve_map, serve_serve_pair, ← serve_abs (fun u : (G.Desk × G.Sim) × G.Func => (u.1.1, u.1.2, u.2))
    (h := fun x (u : (G.Desk × G.Sim) × G.Func) => (fun r => (r.1.1, r.1.2, r.2)) <$> (simK X M fill Y x u.1).serve (lift (fc X M)) u.2)
    (fun x u => ?_) A ((d, s), f)]
  · simp only [Functor.map_map]
  · rcases x with c | r
    · simp only [simK, serve_map, serve_via, turn_step, ← via_serve, Paging.host, jointFilled, via_map, Functor.map_map]
      rw [serve_serve_pair, via_map, Functor.map_map]
      rfl
    · rfl

/-- **The ideal world with pages and own lists** is `func` with this simulator, exactly. -/
theorem ideal_is_func {α : Type} (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) :
    (Y.world (filledStart X M) (jointFilled X M fill)).law A = (func X M).law (aside (fun r => unif (Y.Ans r))
      (Prod.fst <$> A.serve (simK X M fill Y) (⟨0, fun _ _ => none⟩,
        ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩))) := by
  have one (d : G.Desk) (s : G.Sim) (f : G.Func) :
      (Y.oracle.served (Y.host (jointFilled X M fill)) (d, s, f)).law A =
        (G.oracle.served (fc X M) f).law (aside (fun r => unif (Y.Ans r)) (Prod.fst <$> A.serve (simK X M fill Y) (d, s))) := by
    rw [← Env.law_serve, ← Env.law_serve, ← joined]
    generalize Prod.fst <$> A.serve (simK X M fill Y) (d, s) = B
    have e : Prod.fst <$> (aside (fun r => unif (Y.Ans r)) B).serve (fc X M) f =
        aside (fun r => unif (Y.Ans r)) (Prod.fst <$> B.serve (lift (fc X M)) f) := by
      simp only [aside, serve_map, Functor.map_map]
      exact swap ..
    rw [e]
    simp only [Env.law, Paging.oracle, oracle]
    refine (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
    exact split (Hash.law G) (fun r => unif (Y.Ans r)) _ (fun _ => rfl) (fun _ => rfl) _ _
  simp only [Env.law, Env.served, PMF.bind_map] at one
  simp only [Env.law, Paging.world, filledStart, idealStart, ideal, Env.served, func, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
  refine congrArg _ (funext fun t => ?_)
  simp only [oracle, Env.random, PMF.pure_map, PMF.pure_bind, Paging.oracle, comp] at one ⊢
  exact one _ _ _

/-- **The same for `idealLaid`.** -/
theorem idealLaid_is_func {α : Type} (S : Finset G.Sets) (F : K.Fn) (A : K.Reader Y α) :
    idealLaid X S F fill M A = (unif K.Streams).bind fun g => (func X M).law (aside (fun r => unif (Y.Ans r))
      (Prod.fst <$> (A.via (dressPaged S F g)).serve (simK X M fill Y) (⟨0, fun _ _ => none⟩,
        ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩))) := by
  simp only [idealLaid, ideal_is_func]

end SeedEngine.Keyed.Witness.Laid
