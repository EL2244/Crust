import KeyMoves.Proof.BlameSeen
import KeyMoves.Proof.ProgressChance

/-! # False shares of the long opening are rare, also for an environment that draws -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {D : Design T} {C : Picks T} {α β : Type} {e₁ e₂ e₃ : ℝ} {q q' : ℕ} {k : ℕ → T.V} {tr : List (State T)} {s : State T}
  {ok : Pos T → Val T → Prop}

/-- The shares of round 7 under one name lie on one polynomial. -/
def SharesTrue (D : Design T) (s : State T) : Prop := ∀ rid (old new : Com T), ∃ F : T.A → T.V, Deg old.f F ∧ ∀ p n r, (s.place p).runs n = some r →
  r.rid = rid → r.Rows old new → r.step = 8 → r.point - r.mask.1 = F ((D.rings old.setting.profile).pt r.me.index)
theorem shares_true (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k tr) (g : RunsTrue D tr) (hs : s ∈ tr) : SharesTrue D s := fun rid old new => by
  by_cases e : ∃ p n r, (s.place p).runs n = some r ∧ r.rid = rid ∧ r.Rows old new ∧ r.step = 8
  swap; · exact ⟨fun _ => 0, .const _ _, fun p n r a b c d => (e ⟨p, n, r, a, b, c, d⟩).elim⟩
  obtain ⟨p₀, n₀, r₀, run₀, rfl, rows₀, step₀⟩ := e
  have w₀ : Was tr p₀ n₀ r₀ := ⟨s, hs, run₀⟩
  obtain ⟨m, M, z⟩ := g _ _ _ _ _ w₀ rows₀ step₀.ge
  obtain ⟨key, ta, -⟩ := (h.fine w₀).rows_task (by omega) rows₀
  obtain ⟨S, R, S', ticket, iv⟩ := rows₀
  obtain ⟨F, deg, -, hF⟩ := rows_of_runs hD hC h g old R key
  refine ⟨fun x => F x - (m x).1, deg.sub (z.low.map (LinearMap.fst ..)), fun p n r run ri _ step => ?_⟩
  have w : Was tr p n r := ⟨s, hs, run⟩
  have me := (h.fine w).old (.inr step.ge)
  obtain ⟨iv', -, ta', -⟩ := h.same_rid hD.names w w₀ (by omega) (by omega) ri
  rcases tr with _ | ⟨st, tr⟩
  · cases hs
  obtain ⟨s', hs', seat, held⟩ := h.point_held w (iv'.trans iv) me (ta'.trans ta)
  rw [(hF s' (.tail _ hs') p _ seat).1 _ held, ring_eq h (.tail _ hs') seat, z.mask r.me.index r ⟨p, n, w, by omega, ri, by rw [← me]⟩]; rfl

theorem lawCalls_mono {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} (h : Law.Calls o p q) (le : q ≤ q') : Law.Calls o p q' := by
  induction p generalizing q q' with
  | ret => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb) le
  | ask x f ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
theorem lawCalls_bind {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls o p q) (hf : ∀ a, Law.Calls o (f a) q') :
    Law.Calls o (p >>= f) (q + q') := by
  show Law.Calls o (p.bind f) _
  induction p generalizing q with
  | ret a => exact lawCalls_mono (hf a) (by omega)
  | draw l g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1.trans (by omega), fun r => lawCalls_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem mean_lazy_map (f : α → β) (p : Tab T α) (φ : β → ℝ≥0∞) (S) :
    mean (lazy (fun _ => unif (Val T)) (f <$> p) S) φ = mean (lazy (fun _ => unif (Val T)) p S) fun a => φ (f a) := by
  show mean (lazy _ (p.bind fun a => .ret (f a)) S) φ = _
  induction p generalizing S with
  | ret a => simp [Prog.bind, lazy]
  | draw l g ih => simp only [Prog.bind, lazy, mean_bind, ih]
  | ask z g ih =>
    simp only [Prog.bind]
    rw [lazy, lazy]
    cases S z <;> simp only [mean_bind, ih]
theorem runs_rare_draws (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T α} (hq : Law.Calls Act.opensCoin A q) :
    chance (lazy (fun _ => unif (Val T)) (course D C A) fun _ => none) (fun b => ¬ RunsTrue D (statesOf b)) ≤ q * 128 ^ 2 * e₁ := by
  obtain ⟨A', nd, calls, le⟩ := fix_draws_then (noting (keyed (real D C))) (({}, 0), []) pure (fun b => ¬ RunsTrue D (statesOf b)) A
  simp only [bind_pure] at le
  have hG : NoDraw (course D C A') := serve_noDraw real_keyed_hosts nd _ _
  obtain ⟨I, hI⟩ := exists_cover hG
  exact le.trans ((lazy_eager hG hI _).le.trans (runs_rare hD hC nd (calls _ _ hq) hI))
/-- A recorded course holds the states before it, and it goes on from a course of the real world. -/
theorem leads_noting {A : Environment T α} {z l b} (e : Leads ok (A.serve (noting (keyed (real D C))) (z, l)) b) :
    z.1 :: l.map (·.2.1) ⊆ statesOf b ∧ (Trace D C z.2 (z.1 :: l.map (·.2.1)) → Trace D C b.2.1.2 (statesOf b)) := by
  refine leads_serve (P := fun w : (State T × (ℕ → T.V)) × List (Act T × State T × (ℕ → T.V)) => z.1 :: l.map (·.2.1) ⊆ w.1.1 :: w.2.map (·.2.1) ∧
    (Trace D C z.2 (z.1 :: l.map (·.2.1)) → Trace D C w.1.2 (w.1.1 :: w.2.map (·.2.1)))) (fun x w r ⟨a, b⟩ e => ?_) ⟨List.Subset.refl _, id⟩ e
  replace e := (leads_map ..).1 e
  obtain ⟨r, e, rfl⟩ := e
  refine ⟨List.subset_cons_of_subset _ a, fun h => ?_⟩
  rcases leads_keyed e with ⟨rfl, -⟩ | ⟨o, -, -, c, e⟩
  exacts [.stay (b h), .step ((b h).rekey c) e.can]
theorem leads_noting_on {t} {A : Environment T α} {z l b} (e : Leads (On t) (A.serve (noting (keyed (real D C))) (z, l)) b)
    (h : TraceOn D C z.2 t (z.1 :: l.map (·.2.1))) : TraceOn D C b.2.1.2 t (statesOf b) := by
  refine leads_serve (P := fun w : (State T × (ℕ → T.V)) × List (Act T × State T × (ℕ → T.V)) => TraceOn D C w.1.2 t (w.1.1 :: w.2.map (·.2.1)))
    (fun x w r b e => ?_) h e
  replace e := (leads_map ..).1 e
  obtain ⟨r, e, rfl⟩ := e
  rcases leads_keyed e with ⟨rfl, -⟩ | ⟨o, -, -, c, e⟩
  exacts [.stay b, .step (b.rekey c) ((plain_step ..).leads_on.1 e)]

end KeyMoves
