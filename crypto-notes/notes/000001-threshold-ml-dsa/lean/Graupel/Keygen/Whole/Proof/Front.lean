import Graupel.Keygen.Whole.Proof.Plan
import Common.Hops.Proof.Basic
/-! # Key generation: all draws may be made before the run -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
namespace Early

/-! ## General steps -/
section
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind_on {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (hp : Leaves P p) (e : ∀ a, P a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a hp
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
theorem map_on {P : α → Prop} {p : Prog Q R α} {f g : α → β} (hp : Leaves P p) (e : ∀ a, P a → f a = g a) : f <$> p = g <$> p :=
  bind_on hp fun a h => congrArg Prog.ret (e a h)
theorem maps_on {γ γ' : Type} {P : α → Prop} {p : Prog Q R α} {f : γ → β} {g : α → γ} {f' : γ' → β} {g' : α → γ'} (hp : Leaves P p)
    (e : ∀ a, P a → f (g a) = f' (g' a)) : f <$> g <$> p = f' <$> g' <$> p :=
  (Functor.map_map ..).trans ((map_on hp e).trans (Functor.map_map ..).symm)
theorem maps_pure {α' γ γ' : Type} {p : Prog Q R α} {p' : Prog Q R α'} {a a'} {f : γ → β} {g : α → γ} {f' : γ' → β} {g' : α' → γ'}
    (e : p = pure a) (e' : p' = pure a') (h : f (g a) = f' (g' a')) : f <$> g <$> p = f' <$> g' <$> p' := by
  rw [e, e']; exact congrArg Prog.ret h
theorem maps_ite {α' : Type} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p q : Prog Q R α} {p' q' : Prog Q R α'} {f : α → β}
    {f' : α' → β} (e : c ↔ c') (h : c → f <$> p = f' <$> p') (h' : ¬ c → f <$> q = f' <$> q') : f <$> ite c p q = f' <$> ite c' p' q' := by
  by_cases u : c
  · rw [if_pos u, if_pos (e.1 u), h u]
  · rw [if_neg u, if_neg (u ∘ e.2), h' u]
theorem leaves_ite {P : β → Prop} {c : Prop} {_ : Decidable c} {p q : Prog Q R α} {f : α → β} (h : Leaves P (f <$> p))
    (h' : Leaves P (f <$> q)) : Leaves P (f <$> ite c p q) := by split_ifs <;> assumption
/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem serve_abs_on (abs : σ → τ) {Inv : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, Inv s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : Inv s) : (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih _ s hs]
  | hc x k ih =>
    simp only [serve_seq, serve_call, ← e x s hs, bind_map_left, _root_.map_bind]
    exact bind_on (keep x s hs) fun r hr => ih r.1 r.2 hr
theorem mean_indep_update [Fintype ι] [DecidableEq ι] (p : ι → PMF β) (i : ι) (g : (ι → β) → ℝ≥0∞) :
    mean (indep p) g = mean (p i) fun a => mean (indep p) fun v => g (update v i a) := by
  simp only [indep, mean_map]
  rw [mean_each_update _ (Fintype.equivFin ι i), Equiv.symm_apply_apply]
  refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg g ?_))
  convert update_comp_eq_of_injective v (Fintype.equivFin ι).injective i a
theorem mean_unif_add [Fintype β] [AddGroup β] (c : β) (g : β → ℝ≥0∞) : mean (unif β) g = mean (unif β) fun a => g (a + c) :=
  (mean_unif_equiv (Equiv.addRight c) g).symm
theorem reorder {a b c d e f g : Type} (A : PMF a) (B : PMF b) (C : PMF c) (D : PMF d) (E : PMF e) (F : PMF f) (G : PMF g)
    (φ : a → b → c → d → e → f → g → ℝ≥0∞) :
    (mean A fun a => mean B fun b => mean C fun c => mean D fun d => mean E fun e => mean F fun f => mean G fun g => φ a b c d e f g) =
      mean E fun e => mean A fun a => mean G fun g => mean B fun b => mean C fun c => mean D fun d => mean F fun f => φ a b c d e f g := by
  simp only [mean_comm _ G]
  simp only [mean_comm A E, mean_comm B E, mean_comm C E, mean_comm D E]
end

/-! ## The engine's draw -/
section
variable (N : ℕ) (C : Finset Party) {α β τ : Type} (H : Host α)
/-- The game's answers for a given sum w of all shares. -/
def known (w : Held) : (x : H.Q ⊕ Names) → Bool × H.S → Prog H.Z H.V (Tamper.Named H.R Names x × Bool × H.S)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> H.answer x s.2
  | .inr σ, s => if s.1 then pure ((), s) else (fun u => ((), true, u)) <$> H.enter (handed N C σ w) s.2
theorem serve_named (w : Held) (p : Prog (H.Q ⊕ Names) (Tamper.Named H.R Names) β) (s : H.S) :
    p.serve (H.ideal N C) (true, s) = p.serve (known N C H w) (true, s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, ih]
  | hc x k ih =>
    rcases x with x | σ
    · simp only [serve_seq, serve_call, Host.ideal, known, bind_map_left, ih]
    · exact ih () s
theorem serve_early (g : (z : H.Z) → τ → PMF (H.V z × τ)) (φ : (β × Bool × H.S) × τ → ℝ≥0∞)
    (p : Prog (H.Q ⊕ Names) (Tamper.Named H.R Names) β) (s : H.S) (t : τ) :
    mean (lawWith g (p.serve (H.ideal N C) (false, s)) t) φ =
      mean Drawn.law fun d => mean (lawWith g (p.serve (known N C H d.whole) (false, s)) t) φ := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact (mean_const _ _).symm
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
    exact mean_comm ..
  | hc x k ih =>
    rcases x with x | σ
    · simp only [serve_seq, serve_call, Host.ideal, known, bind_map_left, mean_lawWith_seq, ih]
      exact mean_comm ..
    · refine (mean_lawWith_sample_seq g φ Drawn.law _ t).trans (congrArg _ (funext fun d => congrArg (fun q => mean (lawWith g q t) φ) ?_))
      exact (Law.bind_assoc (H.enter _ s) _ _).trans ((congrArg (Prog.bind _) (funext fun u => serve_named N C H d.whole (k ()) u)).trans
        (Law.bind_assoc (H.enter _ s) (fun u => .ret ((), true, u)) fun r => (k r.1).serve (known N C H d.whole) r.2).symm)
end

/-! ## The state with the shares taken out -/
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
def shown (w : Held) (u : Stage T N F) : Bool × (host T N C loads F).S :=
  (u.1.isSome, { u.2.1 with held := u.1.elim 0 (handed N C · w) }, u.2.2)
/-- No party moves before the shares are named. -/
def Waits (u : Stage T N F) : Prop := u.1 = none → ∀ j, u.2.1.round j = 21
theorem step_held (s : Run) (i r) : Leaves (fun y => y.2.held = s.held) (s.step T N C loads i r) := by
  have note : (s.note i r).held = s.held := by cases r <;> rfl
  unfold Run.step
  dsimp only
  split
  · rfl
  · refine leaves_bind (leaves_true _) fun v _ => ?_
    split_ifs
    exacts [note, fun _ => note, rfl]
theorem step_waits {s : Run} {i} (h : s.round i = 21) (r) : s.step T N C loads i r = pure (none, s) := by
  unfold Run.step
  dsimp only
  rw [h]
  cases r <;> rfl
theorem fixed_waits (w lift x u) (hu : Waits T N F u) : Leaves (fun r => Waits T N F r.2) (fixed T N C loads F w lift x u) := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (x | z | ⟨i, r⟩) | σ
  · exact leaves_ite (leaves_bind (leaves_map (P := fun r : _ × Run × _ => r.2.1 = s) _ fun _ => rfl) fun r e h => e ▸ hu h) hu
  · exact fun _ => hu
  · show Leaves _ (ite _ _ _)
    split_ifs
    · rcases n with _ | σ
      · rw [step_waits T N C loads (s := s.holding N C none w) (hu rfl i)]; exact hu
      · exact leaves_map _ fun _ => nofun
    · exact hu
  · rcases n with _ | σ <;> exact nofun
theorem fixed_shown (w x u) (hu : Waits T N F u) : (fun r => (r.1, shown T N C loads F w r.2)) <$> fixed T N C loads F w 0 x u =
    known N C (host T N C loads F) w x (shown T N C loads F w u) := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (x | z | ⟨i, r⟩) | σ
  · refine (Functor.map_map ..).trans (maps_ite (by cases x <;> rfl) (fun _ => maps_on (leaves_true _) fun _ _ => rfl) fun _ => rfl)
  · rfl
  · refine maps_ite Iff.rfl (fun _ => rfl) fun _ => ?_
    rcases n with _ | σ
    · exact maps_pure (step_waits T N C loads (s := s.holding N C none w) (hu rfl i) r)
        (step_waits T N C loads (s := { s with held := 0 }) (hu rfl i) r) rfl
    · refine maps_on (step_held T N C loads (s.holding N C (some σ) w) i r) ?_
      rintro ⟨_ | m | p, _, _, _, _, _, _, _, _, _, _⟩ e <;> cases e
      · rfl
      · rfl
      · exact congrArg (fun z => (none, true, _, (⟨_, update g.state i ⟨{ p with share := z }, _, _⟩, ()⟩ : Config (scheme F T N)), l))
          (add_zero p.share)
  · rcases n with _ | σ <;> rfl

/-! ## All draws first -/
variable (A : Adversary T N C loads F)
def opening (f : Party → Draw) (x : Party → Party → Point) (K : Party × Party → Key) : Run :=
  ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩
/-- The chance of a win for the sum w of all shares and the first state s. -/
def wins (w : Held) (s : Run) : ℝ≥0∞ := mean (lawWith (ro dist) (program T N C loads F A w s 0) fun _ => none) fun r => ind r.1.1
theorem forge_eq : .ofReal (forge T N C loads F A) = mean (indep fun _ => Draw.law) fun f => mean (unif _) fun x =>
    mean (unif _) fun K => mean Drawn.law fun d => wins T N C loads F A d.whole (opening f x K) := by
  have same : (host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  rw [forge, Host.chance, Env.ofReal_pr, Env.law_true, same]
  refine (mean_pure ..).trans ?_
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i f x K
  refine (mean_lawWith_seq _ _ ((A ()).serve ((host T N C loads F).ideal N C) (false, opening f x K, firstConfig T N C F, [])) _ _).trans ?_
  refine (serve_early N C (host T N C loads F) _ _ _ _ _).trans (congrArg _ (funext fun d => ?_))
  have := serve_abs_on (shown T N C loads F d.whole) (fixed_shown T N C loads F d.whole) (fixed_waits T N C loads F d.whole 0) (A ())
    (none, opening f x K, firstConfig T N C F, []) fun _ _ => rfl
  refine (congrArg (fun p => mean (lawWith _ p _) _) this.symm).trans ((mean_lawWith_map ..).trans ?_)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (mean_lawWith_seq ..).symm
  exact (mean_lawWith_map _ (fun r : (Prop × Run) × _ => ind r.1.1) (fun a => (a, _)) ((host T N C loads F).last r.1.1 r.1.2.2) r.2).symm
theorem whole_eq (κ f ω) (R : Others) :
    (real κ f).whole ω R = Drawn.whole ⟨κ, R.bare + fun x => (f.own (.bare x) : Moulin.Fp), ω, R.key, R.small⟩ :=
  congrArg (fun z : Cell → Moulin.Fp => ((z, (R.key, fun c => z c • R.key), ω,
    fun k r => (R.small k r, fun a => ω k r a • R.small k r)) : Held)) (funext fun c => by cases c <;> simp only [Drawn.value, real, Pi.add_apply])
theorem start_eq (κ f) (R : Others) : (real κ f).start N C R = opening (update R.draws (lead N C) f)
    (R.streams + Pi.single (lead N C) fun j => Tamper.away C j • f.dealt) R.keys := by
  refine congrArg (opening _ · _) (funext fun i => ?_)
  by_cases h : i = lead N C
  · subst h; rw [update_self, Pi.add_apply, Pi.single_eq_same]; rfl
  · rw [update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
end Early
open Early
theorem front : Front := fun T N C loads E F A _ => by
  have run (κ f ω R) : mean (outcome T N C loads F A (fun _ => none) (real κ f) ω R 0) (fun r => ind r.1) =
      wins T N C loads F A ((real κ f).whole ω R) ((real κ f).start N C R) := mean_map ..
  rw [forge_eq, overall, mean_indep_update _ (lead N C)]
  simp only [run, whole_eq, start_eq, Drawn.law, Others.law, mean_bind', mean_pure']
  refine Eq.trans (congrArg _ (funext fun f => congrArg _ (funext fun _ => ?_))) (reorder ..)
  refine (mean_unif_add (Pi.single (lead N C) fun j => Tamper.away C j • f.dealt) _).trans ?_
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_unif_add ..)))
end Graupel.Keygen.Whole
