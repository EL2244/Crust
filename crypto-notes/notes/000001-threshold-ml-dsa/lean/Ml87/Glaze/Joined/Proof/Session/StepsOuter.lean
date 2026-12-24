import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Joined.Proof.Session.Runs
-- A copy of `Glaze.Joined.Proof.Session.StepsOuter` at the constants of ML-DSA-87.
/-! # Sessions: the real game is the control layer over the real layer -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Continuations that agree on the results that the program can give. -/
theorem same_right {ok : Q → Prop} {P : α → Prop} {p : Prog Q R α} (h : Runs ok P p) {f f' : α → Prog Q R β}
    (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := fun _ g s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (h.law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial r hr).1 _ g r.2
/-- A host may be read through a map of states that commutes with its answers on an invariant. -/
theorem same_abs {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (abs : σ → τ) {J : σ → Prop}
    (keep : ∀ x s, J s → Runs (fun _ => True) (fun r => J r.2) (h x s))
    (e : ∀ x s, J s → ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s))) (p : Prog Q R α) {s : σ} (hs : J s) :
    ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]; exact .right _ fun b => ih b hs
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind]
    refine (same_right (keep x s hs) fun r hr => ih r.1 hr).trans (.trans (.of_eq ?_) ((e x s hs).left _))
    rw [bind_map_left]
end General

variable {Γ : Setting} (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public)
/-- The calls of the control layer: only parties outside `U` act, and only parties of `U` call the check in their own name. -/
def Inner.Fair : Inner Γ → Prop
  | .act i _ => i ∉ U.1
  | .ask c _ => ∀ i ∈ c, i ∈ U.1
  | _ => True
/-- The log names the key, and the parties of `U` as the corrupt ones. -/
def Kept (t : Top Γ) : Prop := t.1.pub.1 = k ∧ ∀ i, t.1.Corrupt i ↔ i ∈ U.1
variable {U k} in
theorem runs_ruling (x : Move (scheme Γ)) {t : Top Γ} (h : Kept U k t) :
    Runs (Inner.Fair U) (fun r => Kept U k r.2) (ruling U Qa Qs k x t) := by
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨trivial, fun _ => h⟩
  · exact ⟨trivial, fun _ => h⟩
  · refine Runs.ite (fun c => Runs.map (Runs.mono (ok := Inner.Fair U) (P := fun _ => True)
      (Runs.via (fun y _ => Runs.call (x := Inner.act i y) c.1) (Runs.all _)) (fun _ => id) fun r _ => ⟨h.1, fun l => ?_⟩)) fun _ => h
    rw [← h.2]; simp [Log.Corrupt, Log.add]
  · exact h
  · exact Runs.ite (fun c => ⟨c, fun _ => h⟩) fun _ => h
theorem kept_top (u : Pair) : Kept U k (top₀ U k u) := ⟨rfl, fun i => by simp [top₀, Log.Corrupt]⟩
theorem runs_outer {α : Type} (B : Adversary (scheme Γ) α) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    Runs (Inner.Fair U) (fun r => Kept U k r.2) (outer U Qa Qs k B d K) :=
  (Runs.serve (fun x _ _ h => runs_ruling Qa Qs x h) (Runs.all _) (kept_top U k _)).mono (fun _ => id) fun _ h => h.2

/-- The state of the game, from the states of the two layers. -/
def whole (u : Top Γ × Real Γ) : Config (scheme Γ) := ⟨u.1.1, fun i => (k, u.1.2 i, u.2.vault i), u.2.pools⟩
/-- One step of a party on its own vault, or on the state of the real layer. -/
theorem serve_act {α : Type} (i : Party Γ.ρ) (p : Code Γ α) (s : Real Γ) :
    (p.via fun y => call (R := Inner.Ans) (.act i y)).serve (real k) s =
      (fun r => (r.1.1, ⟨update s.vault i r.1.2, r.2⟩)) <$> (p.serve (operate k i) (s.vault i)).serve (link i) s.pools := by
  have e := serve_abs (fun u : Vault Γ × Pools Γ => (⟨update s.vault i u.1, u.2⟩ : Real Γ))
    (h := fun y u => (fun r => (r.1.1, r.1.2, r.2)) <$> (operate k i y u.1).serve (link i) u.2) (h' := fun y s => real k (.act i y) s)
    (fun y u => by simp only [real, Functor.map_map, update_idem, update_self]) p (s.vault i, s.pools)
  simp only [update_eq_self] at e
  simp only [serve_via, serve_call, serve_serve_pair, Functor.map_map]
  exact e.symm
variable {U k} in
theorem same_move (x : Move (scheme Γ)) (u : Top Γ × Real Γ) (h : Kept U k u.1) :
    ((fun r => (r.1, whole k r.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$> (ruling U Qa Qs k x u.1).serve (real k) u.2).Same
      ((model Γ Qa Qs).answer x (whole k u)) := by
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · rfl
  · rw [ruling, Model.answer]
    by_cases c : i ∉ U.1 ∧ (model Γ Qa Qs).allows u.1.1 i run x ∧ (x.isLeft → ∀ t, ¬ u.1.1.Started i run t)
    · rw [if_pos c, if_pos ⟨(h.2 i).not.2 c.1, c.2⟩]
      refine .trans (.of_eq ?_) (Prog.Same.sample_pure () _).symm
      have e : (scheme Γ).link (whole k u).log.Corrupt i = link i := by funext x z; cases x <;> rfl
      rw [e, serve_map, serve_act]
      simp only [serve_map, Functor.map_map, bind_map_left, bind_pure_comp]
      refine congrArg (· <$> _) (funext fun r => congrArg (Prod.mk _) (congrArg (Config.mk _ · _) (funext fun l => ?_)))
      by_cases e : l = i
      · subst e; simp only [update_on]; rfl
      · simp only [update_off e]; rfl
    · rw [if_neg c, if_neg fun c' => c ⟨(h.2 i).not.1 c'.1, c'.2⟩]; rfl
  · rw [Model.answer, if_neg fun c => c.1]; rfl
  · rw [ruling, Model.answer]
    by_cases b : ∀ i ∈ c, i ∈ U.1
    · rw [if_pos b, if_pos (c := ∀ i ∈ c, (whole k u).log.Corrupt i) fun i hi => (h.2 i).2 (b i hi)]
      simp only [serve_map, serve_call, real, Functor.map_map]; rfl
    · rw [if_neg b, if_neg (c := ∀ i ∈ c, (whole k u).log.Corrupt i) fun b' => b fun i hi => (h.2 i).1 (b' i hi)]; rfl
/-- The adversary in the real game, from the state after a deal. -/
theorem same_outer {α : Type} (B : Adversary (scheme Γ) α) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    ((fun r => (r.1.1, whole k (r.1.2, r.2))) <$> (outer U Qa Qs k B d K).serve (real k) (real₀ k d K)).Same
      ((B (given₀ U k d K)).serve (model Γ Qa Qs).answer ⟨⟨(k, d.estimate ∅), U.1.toList.map .corrupt⟩, dealt k d K, fun _ => none⟩) := by
  have e := same_abs (whole k) (J := fun u => Kept U k u.1)
    (fun x u h => Runs.map ((Runs.serve (J := fun _ => True) (fun y s _ _ => Runs.all (real k y s))
      (runs_ruling Qa Qs x h) trivial).mono (fun _ => id) fun _ h => h.1))
    (fun x u h => same_move Qa Qs x u h) (B (given₀ U k d K)) (s := (top₀ U k (d.estimate ∅), real₀ k d K)) (kept_top U k _)
  rw [outer, serve_serve_pair, Functor.map_map]
  exact e
/-- The watch changes no answer and no state of the real layer. -/
theorem serve_watched {α : Type} (p : OnInner Γ α) (s : Real Γ × Watch Γ) :
    (fun r => (r.1, r.2.1)) <$> p.serve (watched U k) s = p.serve (real k) s.1 :=
  serve_abs Prod.fst (fun y s => by simp only [watched, Functor.map_map]; exact id_map _) p s

end Glaze.Game.Joined.Sess
