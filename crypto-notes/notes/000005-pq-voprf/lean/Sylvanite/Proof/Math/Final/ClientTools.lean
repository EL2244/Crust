import Sylvanite.Proof.Math.Final.Basic
/-! Tools for the client games: hops under a fixed function, averaged. -/
open ENNReal MeasureTheory
namespace Sylvanite.Final.Cl
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' σ σ' τ α β γ : Type} {RG : G → Type}
  {RG' : G' → Type}

theorem serve_at (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)
    (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    serve (M := M) h A s = serve (M := M.at H e t) h A s := by
  unfold serve; congr 1; funext q s; cases q <;> rfl

/-! ### Averages -/

variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok)
include hM

theorem avg_le₂ {c : M.Prog α} {c' : M.Prog β} {c'' : M.Prog γ} {E E' E''}
    (hc : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E ≤ Pr ((M.at H e t).run c') E' + Pr ((M.at H e t).run c'') E'') :
    Pr (M.run c) E ≤ Pr (M.run c') E' + Pr (M.run c'') E'' := by
  obtain ⟨a⟩ := hM
  rw [a.avg, a.avg, a.avg, ← lintegral_add_left (a.meas c' E')]
  exact lintegral_mono fun ω => hc _ (a.hok ω) _ _ _

theorem avg_le {c : M.Prog α} {c' : M.Prog β} {E E'}
    (hc : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E ≤ Pr ((M.at H e t).run c') E') :
    Pr (M.run c) E ≤ Pr (M.run c') E' := by
  simpa [Pr_false] using avg_le₂ hM (c'' := c) (E'' := fun _ => False) fun H o τ e t =>
    (hc H o τ e t).trans le_self_add

theorem avg_zero {c : M.Prog α} {E}
    (hc : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E = 0) : Pr (M.run c) E = 0 := by
  simpa [Pr_false] using avg_le hM (c' := c) (E' := fun _ => False) fun H o τ e t =>
    (hc H o τ e t).le.trans zero_le

variable {h : ∀ q, σ → Comp Q R (RG q × σ)} {h' : ∀ q, σ' → Comp Q R (RG q × σ')}

/-- Related parties, each followed by a judge. -/
theorem judge_le (Φ : (∀ q, R q) → σ → σ' → Prop)
    (step : ∀ H, ok H → ∀ q s s', Φ H s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ H o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : ∀ H, ok H → Φ H s s') {K : α × σ → Comp Q R β}
    {K' : α × σ' → Comp Q R γ} {E E'}
    (hK : ∀ H, ok H → ∀ a s s', Φ H s s' → Pr ((K (a, s)).eval H) E ≤ Pr ((K' (a, s')).eval H) E') :
    Pr (M.run (serve h A s >>= fun o => hon (K o))) E ≤
      Pr (M.run (serve h' A s' >>= fun o => hon (K' o))) E' := by
  refine avg_le hM fun H o τ e t => ?_
  rw [at_run_bind_hon, at_run_bind_hon, pr_bind_ex, pr_bind_ex, serve_at H e t h, serve_at H e t h']
  refine (serve_lift e t (Φ H) (step H o) A (hs H o) _ _ (fun _ => Pr_le_one ..) ?_).trans_eq
    (add_zero _)
  rintro ⟨a, s⟩ ⟨a', s'⟩ ⟨rfl, p⟩
  exact hK H o a s s' p

theorem map_le (Φ : (∀ q, R q) → σ → σ' → Prop)
    (step : ∀ H, ok H → ∀ q s s', Φ H s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ H o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : ∀ H, ok H → Φ H s s') {E : α × σ → Prop} {E' : α × σ' → Prop}
    (hE : ∀ H, ok H → ∀ a s s', Φ H s s' → E (a, s) → E' (a, s')) :
    Pr (M.run (serve h A s)) E ≤ Pr (M.run (serve h' A s')) E' := by
  refine avg_le hM fun H o τ e t => ?_
  rw [serve_at H e t h, serve_at H e t h']
  refine ((serve_lift e t (Φ H) (step H o) A (hs H o)).pr_le ?_).trans_eq (add_zero _)
  rintro ⟨a, s⟩ ⟨a', s'⟩ ⟨rfl, p⟩
  exact hE H o a s s' p

theorem map_eq (Φ : (∀ q, R q) → σ → σ' → Prop)
    (step : ∀ H, ok H → ∀ q s s', Φ H s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ H o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : ∀ H, ok H → Φ H s s') {f : α × σ → β} {f' : α × σ' → β}
    (hf : ∀ H, ok H → ∀ a s s', Φ H s s' → f (a, s) = f' (a, s')) :
    M.run (f <$> serve h A s) = M.run (f' <$> serve h' A s') := by
  refine close_zero (Close.of_le fun E => ?_)
  rw [run_map', run_map', Pr_map, Pr_map, add_zero]
  exact map_le hM Φ step A hs fun H o a s s' p e => hf H o a s s' p ▸ e

/-- Related until the left side goes bad, which the judge `J` notices. -/
theorem close_bad (Φ : (∀ q, R q) → σ → σ' → Prop) (bad : (∀ q, R q) → σ → Prop)
    (hb : ∀ H, ok H → ∀ q s, bad H s → ∀ o, May H (h q s) o → bad H o.2)
    (step : ∀ H, ok H → ∀ q s s', Φ H s s' → ¬ bad H s → Lift
      (fun o o' => bad H o.2 ∨ (o.1 = o'.1 ∧ Φ H o.2 o'.2)) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : ∀ H, ok H → Φ H s s') {J : α × σ → Comp Q R Bool}
    (hJ : ∀ H, ok H → ∀ o : α × σ, bad H o.2 → ∀ b, May H (J o) b → b = false) :
    Close (M.run (serve h A s >>= fun o => hon (J o)) false)
      (M.run (Prod.fst <$> serve h A s)) (M.run (Prod.fst <$> serve h' A s')) := by
  refine Close.of_le fun E => ?_
  have e : ∀ p : PMF Bool, p false = Pr p (· = false) := fun p => by
    rw [Pr_eq_tsum, tsum_eq_single false] <;> simp
  rw [e]
  refine avg_le₂ hM fun H o τ e t => ?_
  have l := serve_until_bad e t (Φ H) (bad H) (fun _ => False) (hb H o) (by simp)
    (fun q s s' a b _ => by simpa using step H o q s s' a b) A (hs H o)
  rw [← serve_at, ← serve_at] at l
  have := (l.close_bad_left (u := Prod.fst) (v := Prod.fst) (bad := fun o => bad H o.2)
    (fun a b x => by tauto) E).1
  rw [zero_add] at this
  refine ((congrArg (Pr · E) (run_map' (M := M.at H e t) ..)).trans_le this).trans ?_
  refine add_le_add (congrArg (Pr · E) (run_map' (M := M.at H e t) ..)).ge ?_
  classical
  rw [at_run_bind_hon, pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun a _ => ?_
  split_ifs with c
  · exact (Pr_true _).ge.trans (Pr_mono _ fun b hb _ => hJ H o a c b hb)
  · exact zero_le

/-- An invariant under each function. -/
theorem inv_zero (I : (∀ q, R q) → σ → Prop)
    (hI : ∀ H, ok H → ∀ q s, I H s → ∀ o, May H (h q s) o → I H o.2) (A : M.Adv G RG α) {s}
    (hs : ∀ H, ok H → I H s) {E : α × σ → Prop} (hE : ∀ H, ok H → ∀ o, I H o.2 → ¬ E o) :
    Pr (M.run (serve h A s)) E = 0 :=
  avg_zero hM fun H o _ e t =>
    pr_eq_zero fun a ha => hE H o a (serve_inv e t (I H) (hI H o) A (hs H o) a (serve_at H e t h A s ▸ ha))

end Sylvanite.Final.Cl
