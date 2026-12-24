import Rime.Estimates.Repair.Proof.KeyGeneration.TossWhole
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
theorem steady_via {O D A A' Y α : Type} {VO : O → Type} {r : (z : O ⊕ D × A) → Prog (O ⊕ D × A') (Tagged VO D A' Y) (Tagged VO D A Y z)}
    (h : ∀ z d, At d z → Uses (At d) (r z)) (p : Prog (O ⊕ D × A) (Tagged VO D A Y) α) :
    ∀ o o', Steady p o → (∀ e ∈ o', o = some e) → Steady (p.via r) o' := by
  induction p with
  | ret a => intros; trivial
  | draw q k ih => exact fun o o' s m b => ih b o o' (s b) m
  | ask z k ih =>
    intro o o' s m
    rcases z with z | z
    · exact steady_bind (d := o) (h (.inl z) o trivial) (leaves_true _) (fun v o'' _ m' => ih v o o'' (s v) m') o' m
    · exact steady_bind (d := some z.1) (h (.inr z) _ rfl) (leaves_true _) (fun v o'' _ m' => ih v _ o'' (s.2 v) m') o'
        fun e he => by rw [← s.1 e (m e he)]
theorem avg_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → ℝ≥0∞) :
    avg (unif (A × B)) F = avg (unif A) fun a => avg (unif B) fun b => F (a, b) := by
  rw [← PMF.bind_pure (unif (A × B)), Reprogram.unif_prod, avg_bind]
  simp only [avg_bind, avg_pure]; rfl
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Win) (B : Player T) (tl : Tools)
def apart : (z : Low₀ T) → (z' : Low₀ T ⊕ Row G) × (Two (Below T) (fun _ => Key × Dig) z' → Below T z)
  | .inr (.rho U k) => ⟨.inr (U, k), id⟩ | z => ⟨.inl z, id⟩
theorem apart_cases (z : Low₀ T) : (∃ U k, z = .inr (.rho U k)) ∨ apart z = ⟨.inl z, id⟩ ∧ ∀ d, mark d z = call (Sum.inl z) := by
  rcases z with z | z
  · exact .inr ⟨rfl, fun _ => rfl⟩
  · cases z <;> first | exact .inr ⟨rfl, fun _ => rfl⟩ | exact .inl ⟨_, _, rfl⟩
include tl in
theorem start : pr (low T) (run C' ld c B 10 init) = worth (whole C' ld c B) [] := by
  have k := keeps_of tl (ν := low T) (ν' := law T (Row G)) apart (fun z z' e => ?_) fun z => ?_
  rotate_left
  · dsimp only at e
    rcases apart_cases z with ⟨_, _, rfl⟩ | ⟨h, -⟩ <;> rcases apart_cases z' with ⟨_, _, rfl⟩ | ⟨h', -⟩ <;> simp_all [apart]
  · rcases apart_cases z with ⟨_, _, rfl⟩ | ⟨h, -⟩
    · exact PMF.map_id _
    · rw [h]; exact PMF.map_id _
  have r (d) (z : Low₀ T) (h : ok d z) : (apart z).2 <$> call (apart z).1 = (mark d z).via erase := by
    rcases apart_cases z with ⟨_, _, rfl⟩ | ⟨h, h'⟩
    · cases d
      exacts [(Bool.false_ne_true h.1).elim, rfl]
    · rw [h, h']; rfl
  have e : (run C' ld c B 10 init).via (fun z => (apart z).2 <$> call (apart z).1) = (whole C' ld c B).via erase := by
    simp only [run, whole, Common.via_bind, Common.via_serve, host, last, via_via]
    congr 2
    · funext x s; exact via_congr (answer_ok C' ld s x).1 (r _)
    · funext x; exact via_congr (uses_mono (ending_plain c _ _) (ok_plain _)) (r _)
  let t : (z : Low₀ T ⊕ Data G × Row G) → (z' : Side T) × (On T (Spot G) z' → On T (Row G) z) := fun
    | .inl z => ⟨.inl z, id⟩ | .inr (p, U, k) => if U = p.2.1 then ⟨.inr (p, .inr (k, 0)), id⟩ else ⟨.inr (p, .inl (U, k)), id⟩
  have k' := keeps_of tl (ν := law T _) (ν' := law T _) t ?_ (by
    rintro (a | ⟨p, U, k⟩)
    · exact PMF.map_id _
    · by_cases e : U = p.2.1
      · rw [show t (.inr (p, U, k)) = _ from if_pos e]; exact PMF.map_id _
      · rw [show t (.inr (p, U, k)) = _ from if_neg e]; exact PMF.map_id _)
  · rw [← k, e, pr_erase _ _ (whole_steady ..), ← k', worth]
    congr 2; funext z
    rcases z with z | ⟨p, U, k⟩
    · rfl
    · simp only [through]; by_cases e : U = p.2.1
      · rw [show t (.inr (p, U, k)) = _ from if_pos e, if_pos e]; rfl
      · rw [show t (.inr (p, U, k)) = _ from if_neg e, if_neg e]; rfl
  · rintro (a | ⟨p, U, k⟩) (b | ⟨p', U', k'⟩) e <;> simp only [t] at e <;> (try split_ifs at e) <;> simp at e <;> grind
def listed (p : Data G) : Spot G := .inr (fun j => if Honest j ∧ j ≠ G.W.h then p.2.2.1 j else 0, fun j => if Honest j then 0 else p.2.2.2 j)
def single : (z : Side T) → (z' : Low₀ T ⊕ Data G × Option (Spot G)) × (On T (Option (Spot G)) z' → On T (Spot G) z)
  | .inl z => ⟨.inl z, id⟩ | .inr (p, a) => ⟨.inr (p, if a = listed p then none else some a), id⟩
def home : (z : Low₀ T) → (z' : Low₀ T ⊕ Option (Spot G)) × (Two (Below T) (fun _ => Key × Dig) z' → Below T z)
  | .inr (.rho U k) => ⟨.inr (some (.inl (U, k))), id⟩ | .inr (.toss k d) => ⟨.inr (some (.inr (k, d))), id⟩ | z => ⟨.inl z, id⟩
theorem home_cases (z : Low₀ T) : (∃ U k, z = .inr (.rho U k)) ∨ (∃ k d, z = .inr (.toss k d)) ∨ home z = ⟨.inl z, id⟩ := by
  rcases z with z | z
  · exact .inr (.inr rfl)
  · cases z <;> first | exact .inr (.inr rfl) | exact .inl ⟨_, _, rfl⟩ | exact .inr (.inl ⟨_, _, rfl⟩)
theorem noDraw_put {Z : Type} {V : Z → Type} (z : Z) (v : V z) (z') : NoDraw (put z v z') := by
  unfold put; split
  exacts [trivial, noDraw_call _]
theorem noDraw_planted (y) (z) : NoDraw (planted (T := T) y z) := by
  rcases z with (z | z) | ⟨p, U, k⟩
  · cases z <;> try exact noDraw_call _
    simp only [planted]; split
    exacts [trivial, noDraw_call _]
  · exact noDraw_call _
  · simp only [planted]; split
    · refine noDraw_bind (noDraw_each fun j => ?_) fun d => ?_ <;> split <;> first | trivial | exact noDraw_call _
    · exact noDraw_call _
theorem eval_put_ne {Z : Type} {V : Z → Type} {z : Z} (v : V z) {z' : Z} (h : z ≠ z') (g) : Hop.eval g (put z v z') = g z' := by
  rw [put, dif_neg h]; rfl
theorem eval_put {Z : Type} {V : Z → Type} {z : Z} (v : V z) (g) : Hop.eval g (put z v z) = v := by rw [put, dif_pos rfl]; rfl
include tl in
theorem finish (hc : ∀ x, Countable (T.A x)) {L : List (Party G)} (hL : ∀ j, j ∈ L ↔ ¬ Honest j) :
    worth (whole C' ld c B) L = avg (unif (Key × Dig × Mat)) fun y => pr (low T) ((whole C' ld c B).via (planted y)) := by
  have k := keeps_of tl (ν := law T _) (ν' := law T _) single ?_ (by rintro (a | a) <;> exact PMF.map_id _)
  swap
  · rintro (a | ⟨p, a⟩) (b | ⟨p', a'⟩) e <;> simp only [single, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at e
    · rw [e]
    · obtain ⟨rfl, e⟩ := e
      split at e <;> split at e <;> simp_all
  have k' := keeps_of tl (ν := low T) (ν' := law T _) home (fun z z' e => ?_) fun z => ?_
  rotate_left
  · dsimp only at e
    rcases home_cases z with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | h <;> rcases home_cases z' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | h' <;> simp_all [home]
  · rcases home_cases z with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | h
    exacts [PMF.map_id _, PMF.map_id _, by rw [h]; exact PMF.map_id _]
  have s : Steady (((whole C' ld c B).via (through L)).via fun z => (single z).2 <$> call (single z).1) none := by
    refine steady_via ?_ _ none none (steady_via ?_ _ none none (whole_steady ..) (by simp)) (by simp)
    · rintro (z | z) d h <;> exact uses_map _ (uses_call h)
    · rintro (z | ⟨p, U, k⟩) d h
      · exact uses_call h
      · simp only [through]; split
        exacts [uses_bind (uses_digs (by exact fun _ => uses_call trivial) _) fun _ => uses_call h, uses_call h]
  rw [worth, ← k, ← pr_erase _ _ s, pr_put _ (.inr none), avg_prod]
  refine (avg_prod _).trans (congrArg _ (funext fun rho => ?_))
  rw [avg_prod]
  refine congrArg _ (funext fun sid => (pr_put _ (.inl (.inl (.a rho))) _).trans (congrArg _ (funext fun A => ?_)))
  rw [← k']
  simp only [via_via (p := whole C' ld c B)]
  have := countable_on (A := Option (Spot G)) hc
  refine pr_eval _ (whole_clean ..) (fun z => noDraw_via (noDraw_via (noDraw_via (noDraw_via (noDraw_through L z)
    fun _ => noDraw_map _ (noDraw_call _)) fun | .inl _ => fun _ => trivial | .inr _ => fun _ => trivial) (noDraw_put _ _)) (noDraw_put _ _))
    (fun z => noDraw_via (noDraw_planted _ z) fun _ => noDraw_map _ (noDraw_call _)) fun g z hz => ?_
  simp only [eval_via]
  generalize hγ : (fun z => Hop.eval (fun z => Hop.eval g (put (V := Two (Below T) fun _ : Option (Spot G) => Key × Dig)
    (Sum.inl (Sum.inl (Ora.a rho))) A z)) (put (Sum.inr none) (rho, sid) z)) = γ
  have l (z : Low₀ T) (h : z ≠ .inl (.a rho)) : γ (.inl z) = g (.inl z) := by
    rw [← hγ]; dsimp only; rw [eval_put_ne _ (by simp), eval_put_ne _ (by simpa using h.symm)]
  have r (a : Spot G) : γ (.inr (some a)) = g (.inr (some a)) := by
    rw [← hγ]; dsimp only; rw [eval_put_ne _ (by simp), eval_put_ne _ (by simp)]
  have n : γ (.inr none) = (rho, sid) := by rw [← hγ]; exact eval_put ..
  have a : γ (.inl (.inl (.a rho))) = A := by rw [← hγ]; dsimp only; rw [eval_put_ne _ (by simp), eval_put]
  rcases z with (z | z) | ⟨p, U, x⟩
  · cases z with
    | a r =>
      by_cases e : r = rho
      · subst e; simp only [planted, if_true]; exact a
      · simp only [planted, if_neg e]; exact l _ (by simpa using e)
    | _ => exact l _ (by simp)
  · cases z <;> first | exact l _ (by simp) | exact hz.elim | exact (Bool.false_ne_true hz.1).elim
  by_cases e : U = p.2.1
  · subst e
    rw [eval_through]
    simp only [planted, if_true]
    rw [eval_bind]
    generalize hd : dval _ L = d
    generalize hd' : Hop.eval _ (each G.n _) = d'
    have m : mask L x = fun j => if Honest j ∧ j ≠ G.W.h then x j else 0 := by
      funext j; rw [mask_eq]
      by_cases a : Honest j <;> by_cases b : j = G.W.h <;> simp_all [clean]
    have z (j) (h : Honest j) : d j = 0 := by rw [← hd, dval_eq, if_neg (by simpa [hL] using h)]
    obtain rfl : d = d' := by
      rw [← hd, ← hd', eval_each]; funext j; rw [dval_eq]
      by_cases a : Honest j
      · rw [if_neg (by simpa [hL] using a), if_pos a]; rfl
      · rw [if_pos ((hL j).2 a), if_neg a]; exact l _ (by simp)
    have q : (Sum.inr (mask L x, d) = listed p) ↔ ∀ j, if Honest j then j ≠ G.W.h → x j = p.2.2.1 j else d j = p.2.2.2 j := by
      simp only [m, listed, Sum.inr.injEq, Prod.mk.injEq, funext_iff, ← forall_and]
      refine forall_congr' fun j => ?_
      by_cases a : Honest j <;> by_cases b : j = G.W.h <;> simp_all
    show γ (.inr (if Sum.inr (mask L x, d) = listed p then none else some (.inr (mask L x, d)))) = _
    by_cases w : Sum.inr (mask L x, d) = listed p
    · rw [if_pos w, if_pos (q.1 w)]; exact n
    · rw [if_neg w, if_neg (mt q.2 w), r, m]; rfl
  · simp only [through, planted, if_neg e]; exact r _
end Rime.Estimates.Repair.Still.Keygen.Toss
