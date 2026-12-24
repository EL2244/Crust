import Pingo.Seeds.Proof.Redraw
import Common.OracleGames.Proof.CountLaw

/-! # Tools for hosts behind hosts, and rows of a table that are read only after they are named -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common

variable {Q Q' σ τ ρ α : Type} {R : Q → Type} {R' : Q' → Type}

/-- A host may be read through a map of states that commutes with its answers on an invariant. -/
lemma law_abs {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → Prop} (abs : σ → τ)
    (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map Prod.fst = (lawWith h' p (abs s)).map Prod.fst := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind, fun b => ih b hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hh x s hs r hr)

lemma law_served (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    (lawWith g (Prod.fst <$> p.serve k s) t).map Prod.fst = (lawWith (under g k) p (s, t)).map Prod.fst :=
  ext_mean fun φ => by simp only [mean_map, mean_lawWith_map, mean_lawWith_serve]

lemma calls_serve {o : Q → Bool} {o' : Q' → Bool} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : ℕ}
    (hk : ∀ x s, Law.Calls o' (k x s) ((o x).toNat * c)) {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) (s : σ) :
    Law.Calls o' (p.serve k s) (n * c) := by
  induction p generalizing s n with
  | ret _ => trivial
  | draw l f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih =>
    exact Law.calls_bind.2 (Law.spends_of_calls (hk x s) (Nat.mul_le_mul_right c hp.1) fun r m hm =>
      Law.calls_mono (ih r.1 (hp.2 r.1) r.2) (by rwa [Nat.sub_mul]))

/-- A tape in the state of a host that draws may stand outside it. -/
lemma law_tape' {Ω : Type} (h : Ω → (x : Q) → ρ → PMF (R x × ρ)) (ω : Ω) (A : Prog Q R α) (r : ρ) :
    (lawWith (σ := Ω × ρ) (fun x u => (h u.1 x u.2).map fun q => (q.1, u.1, q.2)) A (ω, r)).map Prod.fst =
      (lawWith (h ω) A r).map Prod.fst :=
  (law_abs (Inv := fun _ => True) (fun r => (ω, r)) (fun _ _ _ _ _ => trivial) (fun _ _ _ => rfl) A trivial).symm

/-- The row of a table at `v` is read only after `v` is named with some `s`. So it may be made by `P v s` from a row of another
uniform table, if this gives a uniform row. -/
lemma rows {V S X Y : Type} [Fintype V] [DecidableEq V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : (x : Q) → (V → X) → ρ → R x × ρ) (view : ρ → V → Option S) (P : V → S → Y → X) (x₀ : X)
    (hP : ∀ v s, (unif Y).map (P v s) = unif X)
    (reads : ∀ x L L' r, (∀ v, view r v ≠ none → L v = L' v) → h x L r = h x L' r)
    (grows : ∀ x L r, view (h x L r).2 = view r ∨ ∃ v s, view r v = none ∧ view (h x L r).2 = update (view r) v (some s))
    (A : Prog Q R α) : ∀ (r : ρ) (k : V → Y),
    ((unif (V → X)).bind fun L => (lawWith (fun x r' =>
      .pure (h x (fun v => (view r v).elim (L v) fun s => P v s (k v)) r')) A r).map Prod.fst) =
    (unif (V → Y)).bind fun ω => (lawWith (fun x r' =>
      .pure (h x (fun v => (view r' v).elim x₀ fun s => P v s (if view r v = none then ω v else k v)) r')) A r).map Prod.fst := by
  induction A with
  | ret a => intro r k; simp only [lawWith, PMF.pure_map, PMF.bind_const]
  | draw l f ih =>
    intro r k
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_comm (unif (V → Y))]
    exact congrArg l.bind (funext fun b => ih b r k)
  | ask x f ih =>
    intro r k
    obtain ⟨u, hu⟩ : ∃ u, h x (fun v => (view r v).elim x₀ fun s => P v s (k v)) r = u := ⟨_, rfl⟩
    have e₁ : ∀ L : V → X, h x (fun v => (view r v).elim (L v) fun s => P v s (k v)) r = u := fun L =>
      (reads _ _ _ _ fun v hv => by obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 hv; simp [e]).trans hu
    have e₂ : ∀ ω : V → Y, h x (fun v => (view r v).elim x₀ fun s => P v s (if view r v = none then ω v else k v)) r = u :=
      fun ω => (reads _ _ _ _ fun v hv => by simp [hv]).trans hu
    simp only [lawWith, PMF.pure_bind, e₁, e₂]
    rcases hu ▸ grows x _ r with g | ⟨v, s, n, g⟩
    · rw [← g]
      exact ih u.1 u.2 k
    · have a : ∀ (L : V → X) (c : Y), (fun v' => (view r v').elim (update L v (P v s c) v') fun s => P v' s (k v')) =
          fun v' => (view u.2 v').elim (L v') fun s => P v' s (update k v c v') := fun L c => funext fun v' => by
        by_cases q : v' = v
        · subst q; simp [g, n]
        · simp [g, q]
      have b : ∀ (ω : V → Y) (c : Y) (v' : V), (if view r v' = none then update ω v c v' else k v') =
          if view u.2 v' = none then ω v' else update k v c v' := fun ω c v' => by
        by_cases q : v' = v
        · subst q; simp [g, n]
        · simp [g, q]
      conv_lhs => rw [← unif_update v, ← hP v s]
      conv_rhs => rw [← unif_update v]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.map_comp, a, b]
      rw [PMF.bind_comm, PMF.bind_comm (unif (V → Y))]
      exact congrArg (unif Y).bind (funext fun c => ih u.1 u.2 (update k v c))

end Pingo.Seeds.Proof
