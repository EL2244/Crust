import Common.Tools.Same
import Common.Tools.OracleTable
import Common.Tools.Calls
/-! # General tools for the proof of the whole

Results that a served program can leave, hosts read through a map of states on an invariant, hosts beside a further family
of calls, closed programs, and a value of a host's state that is drawn when first read or before the run. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common
open scoped ENNReal
variable {Q Q' O O' Z α β γ σ τ V : Type} {R : Q → Type} {R' : Q' → Type} {RO : O → Type} {RO' : O' → Type} {RZ : Z → Type}

/-! ## What a program leaves -/
theorem leaves_all {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_map {P : β → Prop} {p : Prog Q R α} (f : α → β) (hp : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind (f := fun a => pure (f a)) hp fun _ h => h
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  simpa using leaves_bind (f := pure) (P' := P') hp h
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) (g x)) fun r _ => ih r (hp r)
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (hp : Leaves P p)
    (e : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
/-- An invariant with a budget of marked calls holds at the end of a served run. -/
theorem leaves_serve_calls {o : Q → Bool} {Inv : ℕ → σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s m, (o x).toNat ≤ m → Inv m s → Leaves (fun r => Inv (m - (o x).toNat) r.2) (h x s))
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) {s : σ} (hs : Inv m s) : Leaves (fun r => ∃ m', Inv m' r.2) (p.serve h s) := by
  induction p generalizing s m with
  | ret a => exact ⟨m, hs⟩
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact leaves_bind (hh x s m hp.1 hs) fun r hr => ih r.1 (hp.2 r.1) hr
theorem leaves_serve {Inv : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind (hh x s hs) fun r hr => ih r.1 hr
/-- A host may be read through a map of states that commutes with its answers on an invariant. -/
theorem serve_abs_inv (abs : σ → τ) {Inv : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x s, Inv s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (hh : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih _ hs]
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, ← e x s hs, bind_map_left]
    exact bind_congr_leaves (hh x s hs) fun r hr => ih r.1 hr
theorem bind0 {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o 0) :
    (p >>= f).Calls o 0 := hp.bind hf
/-- The same for a program that makes no call of a class, when the map commutes with the answers outside the class. -/
theorem serve_abs_clear (abs : σ → τ) {Inv : σ → Prop} {o : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, o x = false → Inv s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (hh : ∀ x s, o x = false → Inv s → Leaves (fun r => Inv r.2) (h x s)) {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} (hs : Inv s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]
    exact congrArg _ (funext fun b => ih b (hp b) hs)
  | hc x k ih =>
    have hx : o x = false := by simpa using hp.1
    simp only [serve_seq, serve_call, map_bind, ← e x s hx hs, bind_map_left]
    exact bind_congr_leaves (hh x s hx hs) fun r hr => ih r.1 ((hp.2 r.1).mono (Nat.sub_le _ _)) hr
theorem below_leaves {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R Prop} (hp : Leaves P p)
    (e : ∀ a, P a → (f a).Below (g a)) : (p >>= f).Below (p >>= g) := by
  have e1 : p >>= f = p >>= fun a => if P a then f a else g a := bind_congr_leaves hp fun a ha => by rw [if_pos ha]
  rw [e1]
  refine Prog.Below.right _ fun a => ?_
  split
  · exact e a ‹_›
  · rfl
theorem false_below (p : Prog Q R Prop) : (pure False : Prog Q R Prop).Below p := fun σ h s => by
  rw [mean_lawWith_pure]; simp
theorem below_of_leaves {p : Prog Q R Prop} {P : Prop} :
    (Leaves id p → (pure P : Prog Q R Prop).Below p) ∧ (Leaves Not p → p.Below (pure P)) :=
  ⟨fun hp σ h s => by
    rw [mean_lawWith_pure]
    exact (ind_le_one _).trans (le_mean _ fun r hr => (ind_pos (lawWith_leaves hp s r hr)).ge),
  fun hp σ h s => (mean_le _ fun r hr => (ind_neg (lawWith_leaves hp s r hr)).le).trans zero_le⟩
theorem below_true (p : Prog Q R Prop) : p.Below (pure True) := fun σ h s => by
  rw [mean_lawWith_pure, ind_true]; exact mean_ind_le_one _ _
theorem below_sample (l : PMF α) {f g : α → Prog Q R Prop} (e : ∀ a ∈ l.support, (f a).Below (g a)) :
    (sample l >>= f).Below (sample l >>= g) := fun σ h s => by
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  exact mean_mono _ fun a ha => e a ha σ h s
theorem calls_bind_leaves {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} {P : α → Prop} (hp : p.Calls o a)
    (hl : Leaves P p) (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hl).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) (hl x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (hl r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]

/-! ## A host beside a further family of calls -/
/-- The host `K` for the first family of calls, with the second family passed on. -/
def beside (K : (x : O) → σ → Prog O' RO' (RO x × σ)) : (x : O ⊕ Z) → σ → Prog (O' ⊕ Z) (Two RO' RZ) (Two RO RZ x × σ)
  | .inl y, s => (K y s).via fun z => call (R := Two RO' RZ) (.inl z)
  | .inr z, s => (·, s) <$> call (R := Two RO' RZ) (.inr z)
theorem keeps_inl (ν : (z : Z) → PMF (RZ z)) (p : Prog O RO α) (T) :
    (p.via fun z => call (R := Two RO RZ) (.inl z)).serve (keeps ν) T = (·, T) <$> p := by
  rw [serve_via]
  simp only [serve_call, keeps, serve_still, via_self]
theorem beside_inl (K : (x : O) → σ → Prog O' RO' (RO x × σ)) (p : Prog O RO α) (s : σ) :
    (p.via fun z => call (R := Two RO RZ) (.inl z)).serve (beside K) s =
      (p.serve K s).via fun z => call (R := Two RO' RZ) (.inl z) := by
  rw [serve_via, via_serve]
  simp only [serve_call, beside]
/-- Random oracles aside commute with a host of the other calls. -/
theorem aside_serve (ν : (z : Z) → PMF (RZ z)) (K : (x : O) → σ → Prog O' RO' (RO x × σ)) (P : Prog (O ⊕ Z) (Two RO RZ) α)
    (s : σ) : (aside ν P).serve K s = aside ν (P.serve (beside K) s) := by
  unfold aside
  rw [serve_map, serve_serve_pair, serve_serve_pair]
  have e := serve_abs (h := fun x (u : ((z : Z) → Option (RZ z)) × σ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (keeps ν x u.1).serve K u.2)
    (h' := fun x (u : σ × ((z : Z) → Option (RZ z))) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (beside K x u.1).serve (keeps ν) u.2) Prod.swap ?_ P ((fun _ => none), s)
  · simp only [Prod.swap_prod_mk] at e
    rw [← e]
    simp only [Functor.map_map]
    rfl
  · rintro (y | z) ⟨T, s⟩
    · simp only [keeps, beside, serve_map, serve_call, keeps_inl, Functor.map_map]
      rfl
    · rcases hz : T z with _ | v <;> simp only [keeps, beside, serve_map, serve_call, Functor.map_map, hz,
        serve_pure, map_pure, serve_sample, Prod.swap_prod_mk]
theorem aside_map (ν : (z : Z) → PMF (RZ z)) (f : α → β) (P : Prog (O ⊕ Z) (Two RO RZ) α) :
    aside ν (f <$> P) = f <$> aside ν P := by
  simp only [aside, serve_map, Functor.map_map]
theorem aside_pure (ν : (z : Z) → PMF (RZ z)) (a : α) : aside (V := RO) ν (pure a) = pure a := rfl

/-! ## Closed programs -/
/-- A program with no calls, as a program of any family of calls. -/
def shut {U : Empty → Type} (p : Prog Empty U α) : Prog Q R α := p.via fun e => e.elim
variable {U : Empty → Type}
theorem via_eq_shut (p : Prog Empty U α) (g : (x : Empty) → Prog Q R (U x)) : p.via g = shut p :=
  congrArg (p.via ·) (funext fun e => e.elim)
theorem shut_self (p : Prog Empty U α) : shut p = p := (via_eq_shut p call).symm.trans (via_self p)
theorem shut_via (p : Prog Empty U α) (g : (x : Q) → Prog Q' R' (R x)) : (shut p).via g = shut p := by
  rw [shut, via_via, via_eq_shut]
theorem shut_serve (p : Prog Empty U α) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (shut p).serve h s = (·, s) <$> shut p := by
  rw [shut, serve_via, shut, ← serve_still]
  congr 1; funext e; exact e.elim
theorem shut_map (f : α → β) (p : Prog Empty U α) : (shut (f <$> p) : Prog Q R β) = f <$> shut p := via_map _ _ _
theorem aside_shut (ν : (z : Z) → PMF (RZ z)) (p : Prog Empty U α) (f : α → Prog (O ⊕ Z) (Two RO RZ) β) :
    aside ν (shut p >>= f) = shut p >>= fun a => aside ν (f a) := by
  simp only [aside, serve_seq, shut_serve, bind_map_left, map_bind]
theorem calls_shut (o : Q → Bool) (p : Prog Empty U α) (m : ℕ) : (shut p : Prog Q R α).Calls o m := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
/-- Random oracles as a closed host. -/
theorem pr_random (ν : (z : Z) → PMF (RZ z)) (p : Prog Z RZ Prop) :
    (Env.random ν).Pr p = Env.closed.Pr (Prod.fst <$> p.serve (fun y T => keeps ν (.inr y) T) fun _ => none) := by
  have e := lawWith_abs (h := ro ν) (fun T => (T, ()))
    (h' := under (fun (_ : Empty) (_ : Unit) => PMF.pure ((), ())) fun y T => keeps ν (.inr y) T) (fun x T => ?_) p fun _ => none
  · rw [Env.pr_eq_mean, Env.pr_eq_mean]
    congr 1
    refine (mean_pure _ _).trans (Eq.trans ?_ (mean_pure _ _).symm)
    refine Eq.trans ?_ ((mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)).symm
    exact ((congrArg (mean · fun r => ind r.1) e).symm.trans (mean_map _ _ _)).symm
  · rcases h : T x with _ | v
    · simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp, ro_none ν h]; rfl
    · simp only [under, keeps, h, lawWith_pure, PMF.pure_map, ro_some ν h]

/-! ## A value drawn when first read, or before the run -/
/-- The state of the host `h` holds a value or the law of one not yet drawn (`pend`), and `h' v` is the host that knows the
value from the start. -/
def Early (pend : σ → PMF V) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : V → (x : Q) → σ → Prog Q' R' (R x × σ)) : Prop :=
  ∀ x s (β : Type) (g : R x × σ → V → Prog Q' R' β), (h x s >>= fun r => sample (pend r.2) >>= g r).Same
    (sample (pend s) >>= fun v => h' v x s >>= fun r => g r v)
theorem Early.serve {pend : σ → PMF V} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : V → (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : Early pend h h') (p : Prog Q R α) (s : σ) (g : α × σ → V → Prog Q' R' β) :
    (p.serve h s >>= fun r => sample (pend r.2) >>= g r).Same
      (sample (pend s) >>= fun v => p.serve (h' v) s >>= fun r => g r v) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [serve_pure, pure_bind]; rfl
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc]
    exact (Prog.Same.right _ fun b => ih b s).trans (Prog.Same.sample_swap _ _ _)
  | hc x k ih =>
    simp only [serve_seq, serve_call, bind_assoc]
    exact (Prog.Same.right _ fun r : R x × σ => ih r.1 r.2).trans
      (e x s _ fun r v => (k r.1).serve (h' v) r.2 >>= fun r => g r v)
theorem Early.run {pend : σ → PMF V} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : V → (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : Early pend h h') (p : Prog Q R α) (s : σ) :
    (p.serve h s).Same (sample (pend s) >>= fun v => p.serve (h' v) s) := by
  have := e.serve p s fun r _ => pure r
  simp only [bind_pure] at this
  refine Prog.Same.trans ?_ this
  conv_lhs => rw [← bind_pure (p.serve h s)]
  exact Prog.Same.right _ fun r => (Prog.Same.sample_const _ _).symm
/-- A step that neither reads nor draws the value. -/
theorem early_apart {pend : σ → PMF V} {s : σ} {p : Prog Q' R' (α × σ)} (hp : Leaves (fun r => pend r.2 = pend s) p)
    (g : α × σ → V → Prog Q' R' β) :
    (p >>= fun r => sample (pend r.2) >>= g r).Same (sample (pend s) >>= fun v => p >>= fun r => g r v) := by
  rw [bind_congr_leaves (g := fun r => sample (pend s) >>= g r) hp fun r hr => by rw [hr]]
  exact (Prog.Same.sample_comm _ _ _).symm
end Nunatak.Whole
