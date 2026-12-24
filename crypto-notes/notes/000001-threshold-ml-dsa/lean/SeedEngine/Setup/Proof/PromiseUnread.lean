import SeedEngine.Setup.Proof.Promise
/-! A hidden key that no result has shown is unread: the ideal step with one draw for each name and set. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Promise
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf)
open scoped ENNReal
variable {G : Setting} {α β : Type}

section Fixed
variable {Z Q σ : Type} {V : Z → Type} {R : Q → Type}
theorem fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => simp only [Prog.bind, fixed, PMF.pure_bind]
  | draw μ k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask c k ih => exact ih _
theorem fixed_serve (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask c f ih => simp only [Prog.serve, fixed_bind, lawWith, ih]
/-- A new point of a random oracle takes a given value with its own chance at most. -/
theorem ro_point (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T : Tab V} {z : Z} (h : T z = none) (v : V z) :
    mean (lawWith (ro ν) p T) (fun r => ind (r.2 z = some v)) ≤ ν z v := by
  let Ψ (T : Tab V) : ℝ≥0∞ := if T z = none then ν z v else ind (T z = some v)
  refine (mean_mono _ fun r _ => ?_).trans ((mean_lawWith_le_potential (Ψ := Ψ) (fun x T => ?_) p T).trans_eq (if_pos h))
  · by_cases e : r.2 z = none
    · simp [e]
    · exact (if_neg e).ge
  · by_cases c : z = x
    · subst c
      cases e : T z with
      | none => simp only [ro_none ν e, mean_map, Ψ, update_self, e, if_true, reduceCtorEq, if_false, Option.some.injEq, mean_ind_eq,
          le_refl]
      | some w => rw [ro_some ν e, mean_pure]
    · exact mean_le _ fun r hr => le_of_eq (by simp only [Ψ, (mem_ro ν hr).1, update_of_ne c])
end Fixed

variable (G) in
/-- One draw for each name and set. -/
abbrev Fine := G.Dg × G.S ⊕ G.Dg × Sym2 G.H × G.X
abbrev Fine.Ans : Fine G → Type := Two (fun _ => G.K) fun z => G.Out z.2.2
instance : (z : Fine G) → Fintype z.Ans | .inl _ => G.key' | .inr z => G.out z.2.2
instance : (z : Fine G) → Nonempty z.Ans | .inl _ => ⟨(0 : G.K)⟩ | .inr z => G.out' z.2.2
instance : (z : G.Draw) → Fintype (Draw.Ans G z) | .inl _ => inferInstanceAs (Fintype (G.S → G.K)) | .inr z => G.out z.2.2
instance : (z : G.Draw) → Nonempty (Draw.Ans G z) | .inl _ => ⟨(0 : G.S → G.K)⟩ | .inr z => G.out' z.2.2
theorem law_unif : Draw.law G = fun z => unif (Draw.Ans G z) := by funext z; cases z <;> rfl

def up : ((z : Fine G) → z.Ans) ≃ ((z : G.Draw) → Draw.Ans G z) where
  toFun g | .inl n => fun U => g (.inl (n, U)) | .inr z => g (.inr z)
  invFun g | .inl y => g (.inl y.1) y.2 | .inr z => g (.inr z)
  left_inv g := by funext z; cases z <;> rfl
  right_inv g := by funext z; cases z <;> rfl
def down : (z : G.Draw) → Prog (Fine G) Fine.Ans (Draw.Ans G z)
  | .inl _ => pure 0
  | .inr z => .ask (.inr z) .ret
/-- The hidden keys that a result shows. -/
def shows (h : G.Head) : Prog (Fine G) Fine.Ans (G.S → G.K) :=
  eachOf fun U => if h.party ∈ G.members h.terms U ∧ Hidden h.terms U then .ask (.inl (h.name, U)) .ret else pure 0
def fine : (c : G.Both) → G.Func → Prog (Fine G) Fine.Ans (c.Ans × G.Func)
  | .inl (.look (.result m)), s =>
    match s.kept m with
    | some (h, keys, _) => (fun hid => (some (made h keys hid), s)) <$> shows h
    | none => pure (none, s)
  | c, s => (step c s).via down

theorem noDraw_shows (h : G.Head) : NoDraw (shows h) := noDraw_eachOf fun _ => noDraw_ite (fun _ => trivial) trivial
theorem eval_shows (g) (h : G.Head) (U) : eval g (shows h) U =
    if h.party ∈ G.members h.terms U ∧ Hidden h.terms U then g (.inl (h.name, U)) else 0 := by
  simp only [shows, eval_eachOf]; split_ifs <;> rfl
theorem asked_shows (g) (h : G.Head) (z) : z ∈ asked g (shows h) ↔
    ∃ U, (h.party ∈ G.members h.terms U ∧ Hidden h.terms U) ∧ z = .inl (h.name, U) := by
  rw [shows, mem_asked_eachOf]
  refine exists_congr fun U => ?_
  split_ifs with c <;> simp [c, asked]
theorem noDraw_step (c : G.Both) (s : G.Func) : NoDraw (step c s) := by
  rcases c with (_ | m | ⟨m, l, y⟩) | (_ | _)
  any_goals trivial
  · simp only [step]; split; exacts [fun _ => trivial, trivial]
  · simp only [step]; split
    · split_ifs; exacts [trivial, fun _ => trivial, trivial]
    · trivial
theorem noDraw_down (z : G.Draw) : NoDraw (down z) := by cases z; exacts [trivial, fun _ => trivial]

theorem fixed_fine (g) (c : G.Both) (s : G.Func) : fixed (up g) (step c s) = fixed g (fine c s) := by
  rcases c with (_ | m | ⟨m, l, y⟩) | (_ | _)
  any_goals rfl
  · simp only [step, fine]
    cases s.kept m with
    | none => rfl
    | some v =>
      dsimp only
      rw [fixed_eval g (noDraw_map _ (noDraw_shows _)), eval_map]
      refine congrArg (fun k => PMF.pure (some (Result.mk v.1 k), s)) (funext fun U => ?_)
      rw [eval_shows]
      by_cases a : v.1.party ∈ G.members v.1.terms U <;> by_cases b : Hidden v.1.terms U <;> simp [a, b, up]
  · simp only [step, fine]
    cases s.kept m with
    | none => rfl
    | some v => dsimp only; split_ifs <;> rfl

/-- The host with one draw for each name and set. -/
abbrev host₂ : (c : G.Both) → G.Func × Tab (Fine.Ans (G := G)) → PMF (c.Ans × G.Func × Tab (Fine.Ans (G := G))) := under (ro fun z => unif z.Ans) fine

theorem law_fine (P : G.Uses Prop) : G.func.law P True = mean (lawWith host₂ P ((first G).1, fun _ => none)) fun r => ind r.1 := by
  rw [law_eq, ← mean_ind_true, mean_map]
  refine (mean_lawWith_serve _ step P _ _ fun r => ind r.1.1).symm.trans
    (Eq.trans ?_ (mean_lawWith_serve _ fine P _ _ fun r => ind r.1.1))
  rw [law_unif, ro_eager (φ := fun a : Prop × _ => ind a.1), ro_eager (φ := fun a : Prop × _ => ind a.1)]
  refine (mean_congr _ fun u _ => ?_).trans (@mean_unif_congr _ _ (_) (_) (_) (_) up.symm _)
  obtain ⟨g, rfl⟩ := up.surjective u
  simp only [fill_none, fixed_serve, fixed_fine, Equiv.symm_apply_apply]

/-- Each key that is drawn was shown by a result in the list. -/
def Shown (w : List G.Result) (u : G.Func × Tab (Fine.Ans (G := G))) : Prop :=
  ∀ n U, u.2 (.inl (n, U)) ≠ none → ∃ b ∈ w, b.name = n ∧ b.keys U ≠ none

theorem shown_step (c : G.Both) (w u) (i : Shown w u) : ∀ r ∈ (lawWith host₂ (logged c w) u).support, Shown r.1.2 r.2 := by
  have other (c : G.Both) (e : fine c u.1 = (step c u.1).via down) (r) (hr : r ∈ (host₂ c u).support) : Shown w r.2 := fun n U h => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨g, hg⟩ := exists_fits y.2
    rw [e] at hy
    refine i n U (((run_eval _ (noDraw_via (noDraw_step ..) noDraw_down) hy hg).2 _).1 h |>.resolve_right fun k => ?_)
    obtain ⟨z, -, k⟩ := (mem_asked_via ..).1 k
    cases z <;> simp [down, asked] at k
  intro r hr
  rcases c with (_ | m | _) | _
  case inl.look.result =>
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    cases mem_lawWith_pure.1 hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    obtain ⟨g, hg⟩ := exists_fits y.2
    intro n U h
    simp only [fine] at hy
    cases e : u.1.kept m with
    | none => rw [e] at hy; cases mem_lawWith_pure.1 hy; exact i n U h
    | some v =>
      rw [e] at hy
      obtain ⟨a, b⟩ := run_eval _ (noDraw_map _ (noDraw_shows _)) hy hg
      rcases (b _).1 h with k | k
      · exact (i n U k).imp fun _ k => ⟨List.mem_append_right _ k.1, k.2⟩
      · rw [asked_map, asked_shows] at k
        obtain ⟨_, k, ⟨⟩⟩ := k
        exact ⟨_, List.mem_append_left _ (by rw [a, eval_map]; exact List.mem_singleton_self _), rfl, by simp [made, k.1]⟩
  all_goals
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    cases mem_lawWith_pure.1 hr
    exact other _ rfl x hx

theorem unguessed : Unguessed := fun G p => by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [law_fine, mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have i := lawWith_serve_inv (Inv := Shown) shown_step p (s := []) (fun _ _ h => (h rfl).elim) r hr
  obtain ⟨⟨⟨m, U, k⟩, w⟩, s, T⟩ := r
  dsimp only at i ⊢
  rw [mean_lawWith_seq, look, show lawWith host₂ (.ask (.inl (.look (.result m))) .ret) (s, T) = _ from lawWith_call ..]
  simp only [mean_lawWith_pure, under, mean_map, fine]
  cases e : s.kept m with
  | none => simp
  | some v =>
    by_cases c : T (.inl (v.1.name, U)) = none
    · refine (mean_mono _ fun y hy => ind_mono ?_).trans ((ro_point _ _ c k).trans_eq ?_)
      · obtain ⟨g, hg⟩ := exists_fits y.2
        obtain ⟨a, b⟩ := run_eval _ (noDraw_map _ (noDraw_shows _)) hy hg
        rw [a, eval_map]
        rintro ⟨_, ⟨⟩, x, z, -⟩
        simp only [made, Option.ite_none_right_eq_some, Option.some.injEq] at x z
        rw [if_pos x, eval_shows, if_pos ⟨z.1, x⟩] at z
        have n := (b (.inl (v.1.name, U))).2 (.inr (by rw [asked_map, asked_shows]; exact ⟨U, ⟨z.1, x⟩, rfl⟩))
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 n
        rw [ho, ← z.2, hg _ _ ho]
      · exact (unif_apply (α := G.K) k).trans (by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast])
    · refine le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun y hy => ?_) zero_le
      obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hy
      rintro ⟨_, ⟨⟩, -, -, z⟩
      obtain ⟨b, hb, n, q⟩ := i _ _ c
      exact q (z b hb n)

end SeedEngine.Setup.Proof.Promise
