import Ogive.Proof.Plan.Adaptive
import Ogive.Proof.Adaptive.Tools
import Ogive.Proof.Shared.Eval
/-! # Recast points, the goals, and tables that agree on what a party reads -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
variable {f : Form} {Γ : Setting} {α : Type} (u v : Γ.Party)

theorem Use.recast_back (x : Use Γ) : Use.recast (Γ := Γ.beside u) Γ.u (x.recast u) = x := by cases x <;> rfl
theorem Request.recast_back (x : Request Γ) : Request.recast (Γ := Γ.beside u) Γ.u (x.recast u) = x := by cases x <;> rfl
theorem Ora.recast_back (z : Ora f Γ) : Ora.recast (Γ := Γ.beside u) Γ.u (z.recast u) = z := by
  rcases z with _ | x | x <;> (try cases x) <;> (try cases ‹Use Γ›) <;> (try cases ‹Request Γ›) <;> rfl
theorem Ora.recast_injective : Injective (Ora.recast (f := f) u) := LeftInverse.injective (Ora.recast_back u)
theorem Ora.law_back (z : Ora f Γ) : (Ora.law (z.recast u)).map (z.back u) = z.law := by
  rcases z with _ | x | x <;> (try cases x) <;> (try cases ‹Use Γ›) <;> exact PMF.map_id _
theorem lazy_recast (p : Code f Γ α) : lazy Ora.law (recast u p) (fun _ => none) = lazy Ora.law p fun _ => none :=
  tables.1 _ _ _ _ _ _ _ _ (Ora.back u) p (Ora.recast_injective u) (Ora.law_back u)
theorem Entry.recast_injective : Injective (Entry.recast (f := f) u) := by
  rintro ⟨i, d, ⟨a, b, c, e, g, h⟩⟩ ⟨i', d', ⟨a', b', c', e', g', h'⟩⟩ m
  simp only [Entry.recast, Ask.recast, Entry.mk.injEq, Ask.mk.injEq] at m ⊢
  exact m
theorem Entry.recast_self (e : Entry f Γ) : e.recast Γ.u = e := rfl

namespace Adaptive
theorem goals : Goals := fun f Γ => by
  refine ⟨fun log log' msg i h ⟨e, he, m, all⟩ => h ⟨e, i e he, m, fun l c => i _ (all l c)⟩, fun log log' msg i h => ?_, fun bad log msg => ⟨?_, ?_, ?_⟩⟩
  · refine lt_of_le_of_lt (card_le_card fun j hj => ?_) h
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.imp_right fun ⟨e, he, r⟩ => ⟨e, i e he, r⟩
  · refine exists_congr fun u => and_congr_right fun _ => not_congr ⟨fun ⟨e, he, m, all⟩ => ⟨_, List.mem_map_of_mem he, m, fun l c => ?_⟩, ?_⟩
    · exact List.mem_map_of_mem (f := Entry.recast u) (all l c)
    · rintro ⟨e₀, h₀, m, all⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h₀
      refine ⟨e, he, m, fun l c => ?_⟩
      obtain ⟨e', he', r⟩ := List.mem_map.1 (all l c)
      exact Entry.recast_injective u (a₁ := e') (a₂ := ⟨e.r.S l, e.d₁, e.r⟩) r ▸ he'
  · intro T h
    have sub (u : Γ.Party) (s : Finset Γ.Party) (hs : #s < Γ.T) (c : u ∈ s) (c' : ∀ e ∈ log, e.r.msg = msg → e.i ∈ e.r.approvers → e.i ∈ s) :
        Ogive.Unapproved (Γ := Γ.beside u) (log.map (Entry.recast u)) msg := by
      refine lt_of_le_of_lt (card_le_card fun j hj => ?_) hs
      simp only [mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨e₀, h₀, hj, m, a⟩
      · exact hj ▸ c
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h₀
        exact hj ▸ c' e he m (hj ▸ a)
    have all (e) (he : e ∈ log) (m : e.r.msg = msg) (a : e.i ∈ e.r.approvers) :
      e.i ∈ ({i | i ∈ bad ∨ ∃ e ∈ log, e.i = i ∧ e.r.msg = msg ∧ i ∈ e.r.approvers} : Finset Γ.Party) := mem_filter.2 ⟨mem_univ _, .inr ⟨e, he, rfl, m, a⟩⟩
    rcases bad with _ | u
    · by_cases c : ∃ e ∈ log, e.r.msg = msg ∧ e.i ∈ e.r.approvers
      · obtain ⟨e, he, m, a⟩ := c
        exact ⟨e.i, (fun _ h => nomatch h), sub _ _ h (all e he m a) all⟩
      · exact ⟨Γ.u, (fun _ h => nomatch h), sub _ {Γ.u} (by rw [card_singleton]; omega) (mem_singleton_self _) fun e he m a => (c ⟨e, he, m, a⟩).elim⟩
    · exact ⟨u, fun _ h => (Option.some.inj h).symm, sub _ _ h (mem_filter.2 ⟨mem_univ _, .inl rfl⟩) all⟩
  · rintro u rfl h
    refine lt_of_le_of_lt (card_le_card fun j hj => ?_) h.2
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.imp (fun c => (Option.some.inj c).symm) fun ⟨e, he, r⟩ => ⟨_, List.mem_map_of_mem he, r⟩

/-! ## Tables -/
/-- The table at the recast points. -/
def pull (g : Table f (Γ.beside u)) : Table f Γ := fun z => z.back u (g (z.recast u))
theorem eval_recast (g : Table f (Γ.beside u)) (p : Code f Γ α) : eval g (recast u p) = eval (pull u g) p := by
  rw [recast, eval_via]; rfl
theorem noDraw_recast {p : Code f Γ α} (h : NoDraw p) : NoDraw (recast u p) := noDraw_via h fun _ => noDraw_map _ (noDraw_call _)
theorem fixed_recast (g : Table f (Γ.beside u)) (p : Code f Γ α) : fixed g (recast u p) = fixed (pull u g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
/-- What the party u reads from a table. -/
def view (g : Table f Γ) : Table f Γ := fun z => read z (eval g z.answer)
theorem eval_byParty (g : Table f Γ) (i : Γ.Party) (p : Code f (Γ.beside i) α) :
    eval g (byParty i p) = eval (view (pull (Γ := Γ.beside i) Γ.u g)) p := by
  refine (eval_recast (Γ := Γ.beside i) Γ.u g _).trans ?_
  rw [eval_via]; simp only [eval_map]; rfl
theorem noDraw_byParty (i : Γ.Party) {p : Code f (Γ.beside i) α} (h : NoDraw p) : NoDraw (byParty i p) :=
  noDraw_recast _ (noDraw_via h fun z => noDraw_map _ (noDraw_answer z))
theorem pull_pull (g : Table f (Γ.beside u)) : pull (Γ := Γ.beside v) Γ.u (pull u g) = pull (Γ := Γ.beside v) u g := by
  funext z
  rcases z with _ | x | x <;> (try cases x) <;> (try cases ‹Use _›) <;> (try cases ‹Request _›) <;> rfl
theorem eval_party (g : Table f (Γ.beside u)) (i : Γ.Party) (p : Code f (Γ.beside i) α) :
    eval (pull u g) (byParty i p) = eval (view (pull (Γ := Γ.beside i) u g)) p :=
  (eval_byParty _ i p).trans (congrArg (fun t => eval (view t) p) (pull_pull u i g))
theorem pull_self (g : Table f Γ) : pull Γ.u g = g := by
  funext z
  rcases z with _ | x | x <;> (try cases x) <;> (try cases ‹Use _›) <;> (try cases ‹Request _›) <;> rfl
/-- The tables agree on the hashes and on the cells whose keys the party u of Γ holds. -/
structure Agree (j : Γ.Party) (g₁ : Table f Γ) (g₂ : Table f (Γ.beside j)) : Prop where
  fips : ∀ y, g₁ (.inl y) = g₂ (.inl y)
  point : ∀ x, g₁ (.inr (.inl x)) = pull j g₂ (.inr (.inl x))
  keyed : ∀ x : Keyed Γ, x.Known → g₁ (.inr (.inr x)) = pull j g₂ (.inr (.inr x))
theorem agree_view (g : Table f (Γ.beside u)) : Agree u (view (pull u g)) g :=
  ⟨fun _ => rfl, fun _ => rfl, fun x h => by simp only [view, Ora.answer, if_pos h]; rfl⟩
/-- A party's code under the static game: the state below stays, and the value is that on its view. -/
theorem serve_here {Q σ : Type} {R : Q → Type} (h : (x : Ora f Γ ⊕ Q) → σ → Code f Γ (Two Ora.Reply R x × σ))
    (e : ∀ z s, h (.inl z) s = (·, s) <$> z.answer) (p : Code f Γ α) (s : σ) :
    (here p).serve h s = (·, s) <$> p.via fun z => read z <$> z.answer := by
  rw [here, serve_via, ← serve_still]
  congr 1; funext z s
  simp only [serve_map, serve_call, e, Functor.map_map]
theorem eval_seen (g : Table f Γ) (p : Code f Γ α) : eval g (p.via fun z => read z <$> z.answer) = eval (view g) p := by
  rw [eval_via]; simp only [eval_map]; rfl
theorem noDraw_shown (bad : Option Γ.Party) (z : Ora f Γ) : NoDraw (Adaptive.shown bad z) := by
  rcases z with y | x | x
  exacts [noDraw_fips y, noDraw_H x, noDraw_ite (noDraw_map _ (noDraw_F x)) trivial]
theorem shown_some (x : Keyed Γ) : ((∃ v ∈ some u, (x.recast v).Known) ∨ ∀ v, (x.recast v).Known) ↔ (x.recast u).Known :=
  ⟨fun h => h.elim (fun ⟨_, e, k⟩ => Option.some.inj e ▸ k) (· u), fun h => .inl ⟨u, rfl, h⟩⟩
theorem eval_shown (g : Table f (Γ.beside u)) (z : Ora f Γ) : eval (pull u g) (Adaptive.shown (some u) z) = z.seen u (eval g (z.recast u).answer) := by
  rcases z with y | x | x
  · rfl
  · cases x <;> (try cases ‹Use Γ›) <;> rfl
  · simp only [Adaptive.shown, Ora.recast, Sum.map_inr, Ora.answer, shown_some]
    split_ifs <;> cases x <;> rfl
/-- A call of an oracle through the reduction and the static game. -/
theorem serve_passed {Q σ : Type} {R : Q → Type} (h : (x : Ora f (Γ.beside u) ⊕ Q) → σ → Code f (Γ.beside u) (Two Ora.Reply R x × σ))
    (e : ∀ z s, h (.inl z) s = (·, s) <$> z.answer) {bad : Option Γ.Party} (hb : bad = none ∨ bad = some u) (z : Ora f Γ) (s : σ) (g : Table f (Γ.beside u)) :
    NoDraw ((passed u bad.isSome z).serve h s) ∧ eval g ((passed u bad.isSome z).serve h s) = (eval (pull u g) (Adaptive.shown bad z), s) := by
  have down : NoDraw ((z.seen u <$> call (R := Two Ora.Reply R) (.inl (z.recast u))).serve h s) ∧
      eval g ((z.seen u <$> call (R := Two Ora.Reply R) (.inl (z.recast u))).serve h s) = (eval (pull u g) (Adaptive.shown (some u) z), s) := by
    rw [serve_map, serve_call, e, eval_map, eval_map, eval_shown]
    exact ⟨noDraw_map _ (noDraw_map _ (noDraw_answer _)), rfl⟩
  rcases z with y | x | x
  · exact down
  · exact down
  · rcases hb with rfl | rfl
    · by_cases all : ∀ v, (x.recast v).Known
      · rw [passed, if_pos (.inr all), Adaptive.shown, if_pos (.inr all)]
        rw [Adaptive.shown, if_pos (.inr all)] at down; exact down
      · rw [passed, if_neg (by simpa using all), Adaptive.shown, if_neg (by simpa using all)]; exact ⟨trivial, rfl⟩
    · rw [passed, if_pos (.inl rfl)]; exact down
theorem leaves_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (r : (z : Z) → Prog Z' V' (V z)) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (p := r z) (leaves_true _) fun v _ => ih v (h v)
/-- The verdicts, for a goal that holds on each part of the log. -/
theorem wins_le_wins {new : Goal f (Γ.beside u)} {new' : Goal f Γ} (g : Table f (Γ.beside u)) (pk log log' o) (h : new' log' o.1 → new log o.1) :
    fixed g (recast u (wins new' pk log' o)) true ≤ fixed g (wins new pk log o) true := by
  have e : eval (pull u g) (accepts fips 55 pk o.1 o.2) = eval g (accepts fips 55 pk o.1 o.2) := by
    simp only [accepts, verify, recompute, digest, eval_bind, eval_pure, eval_map, eval_fips, show ∀ y, pull u g (.inl y) = g (.inl y) from fun _ => rfl]
  rw [fixed_recast, fixed_eval _ (noDraw_wins _ _ _ _), fixed_eval _ (noDraw_wins _ _ _ _), eval_wins, eval_wins, e]
  by_cases c : eval g (accepts fips 55 pk o.1 o.2) ∧ new' log' o.1
  · rw [decide_eq_true c, decide_eq_true (And.intro c.1 (h c.2))]
  · rw [decide_eq_false c]; simp
theorem wins_ge_wins {new : Goal f (Γ.beside u)} {new' : Goal f Γ} (g : Table f (Γ.beside u)) (pk log log' o) (h : new log o.1 → new' log' o.1) :
    fixed g (wins new pk log o) true ≤ fixed g (recast u (wins new' pk log' o)) true := by
  have e : eval (pull u g) (accepts fips 55 pk o.1 o.2) = eval g (accepts fips 55 pk o.1 o.2) := by
    simp only [accepts, verify, recompute, digest, eval_bind, eval_pure, eval_map, eval_fips, show ∀ y, pull u g (.inl y) = g (.inl y) from fun _ => rfl]
  rw [fixed_recast, fixed_eval _ (noDraw_wins _ _ _ _), fixed_eval _ (noDraw_wins _ _ _ _), eval_wins, eval_wins, e]
  by_cases c : eval g (accepts fips 55 pk o.1 o.2) ∧ new log o.1
  · rw [decide_eq_true c, decide_eq_true (And.intro c.1 (h c.2))]
  · rw [decide_eq_false c]; simp
theorem wins_zero {new : Goal f Γ} (g : Table f (Γ.beside u)) (pk log o) (h : ¬ new log o.1) : fixed g (recast u (wins new pk log o)) true = 0 := by
  rw [fixed_recast, fixed_eval _ (noDraw_wins _ _ _ _), eval_wins, decide_eq_false fun c => h c.2]; simp
end Adaptive
end Ogive
