import Ml87.Nilas.Proof.SplitEnds
-- A copy of `Nilas.Proof.SplitForge` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A vouch that no run made is a forgery

The forger's game runs as Nilas's game does until party `p` is corrupted, and a winner is never corrupted. The log of
`p`'s signing oracle holds the vouches of `p`'s runs and strings that are no vouch. -/
noncomputable section
namespace Nilas.Split
open Common ShortLived Classical Function Plan
open scoped ENNReal

section General
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- The left host is the image of the right one until a bad state, from which the left side gains nothing. -/
theorem until_bad {h₁ : (x : Q) → σ → PMF (R x × σ)} {h₂ : (x : Q) → τ → PMF (R x × τ)} (π : τ → σ) (Inv : τ → Prop)
    (Bad : σ → Prop) (agree : ∀ x t, Inv t → (h₁ x (π t) = (h₂ x t).map (fun r => (r.1, π r.2)) ∧
      ∀ r ∈ (h₂ x t).support, Inv r.2) ∨ ∀ r ∈ (h₁ x (π t)).support, Bad r.2)
    (stay : ∀ x s, Bad s → ∀ r ∈ (h₁ x s).support, Bad r.2) {F₁ : α × σ → ℝ≥0∞} {F₂ : α × τ → ℝ≥0∞}
    (last : ∀ a t, Inv t → F₁ (a, π t) ≤ F₂ (a, t)) (none : ∀ a s, Bad s → F₁ (a, s) = 0) (p : Prog Q R α) (t : τ)
    (ht : Inv t) : mean (lawWith h₁ p (π t)) F₁ ≤ mean (lawWith h₂ p t) F₂ := by
  induction p generalizing t with
  | ret a => simpa only [lawWith, mean_pure] using last a t ht
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b t ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases agree x t ht with ⟨e, inv⟩ | bad
    · rw [e, mean_map]; exact mean_mono _ fun r hr => ih r.1 r.2 (inv r hr)
    · exact (mean_le _ fun r hr => mean_le _ fun y hy => (none y.1 y.2 (lawWith_inv stay _ (bad r hr) y hy)).le).trans zero_le
theorem via_eq_serve {g : (x : Q) → Prog Q' R' (R x)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s, g x = Prod.fst <$> h x s) (p : Prog Q R α) (s : σ) : p.via g = Prod.fst <$> p.serve h s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun b => ih b s)
  | hc x k ih => simp only [via_bind, via_call, serve_seq, serve_call, _root_.map_bind, e x s, bind_map_left]
                 exact congrArg _ (funext fun r => ih r.1 r.2)
theorem leaves_served {X : α → Prop} {p : Prog Q R α} (hp : Leaves X p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => X r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_seq (h x s) fun r => ih r.1 (hp r.1) r.2
theorem ite_map {β : Type} {c : Prop} {d d' : Decidable c} {f : α → β} {p q : Prog Q R α} {p' q' : Prog Q R β}
    (h : p' = f <$> p) (h' : q' = f <$> q) : @ite _ c d p' q' = f <$> @ite _ c d' p q := by
  by_cases e : c
  · rw [if_pos e, if_pos e, h]
  · rw [if_neg e, if_neg e, h']
end General

variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α β : Type} {a : Rho × Mat} {p : ℕ}

/-! ## The keys in the state -/
abbrev withKeys (K : List (I.PK × I.SK)) (g : State P I) : State P I := { g with keys := K }
theorem onRun_keys (K) (ℓ : ℕ) (g : State P I) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    onRun P I ℓ (withKeys K g) f = (fun r => (r.1, withKeys K r.2)) <$> onRun P I ℓ g f := by
  simp only [onRun]
  cases g.runs ℓ with
  | none => rfl
  | some r => exact ite_map rfl (by simp only [_root_.map_bind, map_pure])
/-- Only a corruption of `p` reads the secret key of `p`. -/
theorem host_keys {K : List (I.PK × I.SK)} {g : State P I} (pub : ∀ q : ℕ, K[q]?.map (·.1) = g.keys[q]?.map (·.1))
    (same : ∀ q ≠ p, K[q]? = g.keys[q]?) (x : Move P I) (hx : x ≠ .corrupt p) :
    host P I a x (withKeys K g) = (fun r => (r.1, withKeys K r.2)) <$> host P I a x g := by
  cases x with
  | point x => simp only [host, Functor.map_map]
  | offer q L i =>
    have := pub q
    simp only [host]
    cases e : K[q]? <;> cases e' : g.keys[q]? <;> simp only [e, e', Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at this
    · rfl
    · simp only [this]
      exact ite_map (by simp only [_root_.map_bind, map_pure]) rfl
  | «open» ℓ S ds salt sum terms => exact onRun_keys ..
  | commit ℓ => simp only [host, onRun_keys, _root_.map_bind]
  | finish ℓ ops =>
    simp only [host, onRun_keys, _root_.map_bind, bind_map_left]
    refine congrArg _ (funext fun y => ?_)
    split
    · simp only [_root_.map_bind, map_pure]
    · rfl
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host, onRun_keys, _root_.map_bind, bind_map_left, map_pure]
    refine congrArg _ (funext fun y => congrArg (fun s => pure (y.1, s)) ?_)
    split <;> rfl
  | answer ℓ n ops => exact onRun_keys ..
  | other q ctx M =>
    have := pub q
    simp only [host]
    cases e : K[q]? <;> cases e' : g.keys[q]? <;> simp only [e, e', Option.map_none, Option.map_some, reduceCtorEq] at this
    · rfl
    · exact ite_map (by simp only [Functor.map_map]) rfl
  | corrupt q =>
    simp only [host, same q fun e => hx (e ▸ rfl)]
    cases g.keys[q]? <;> rfl

/-! ## The log of the signing oracle -/
variable {sk : I.SK} {K : List (I.PK × I.SK)}
/-- The program asks for no signature. -/
def Quiet (p : ℕ) (sk : I.SK) (K : List (I.PK × I.SK)) (y : Full P I α) : Prop :=
  ∀ log, Leaves (fun r => r.2 = log) (y.serve (logging P I p sk K) log)
theorem quiet_pure (x : α) : Quiet p sk K (pure x : Full P I α) := fun _ => rfl
theorem quiet_sample (l : PMF α) : Quiet p sk K (sample l : Full P I α) := fun _ _ => rfl
theorem quiet_seq {y : Full P I α} {k : α → Full P I β} (h : Quiet p sk K y) (h' : ∀ x, Quiet p sk K (k x)) :
    Quiet p sk K (y >>= k) := fun log => by
  rw [serve_seq]; exact Leaves.bind (h log) fun r hr => hr ▸ h' r.1 r.2
theorem quiet_lift (q : Code I.PK P.b α) : Quiet p sk K (lift P I q) := fun log => by
  induction q with
  | ret x => rfl
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem quiet_onRun (ℓ : ℕ) (g : State P I) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    Quiet p sk K (onRun P I ℓ g f) := by
  unfold onRun
  split
  · split_ifs
    · exact quiet_pure _
    · exact quiet_seq (quiet_lift _) fun _ => quiet_pure _
  · exact quiet_pure _
/-- The string is the vouch of a run of `p`, or no vouch of the threshold. -/
def Asked (a : Rho × Mat) (p : ℕ) (g : State P I) (m : Bytes) : Prop :=
  (∃ ℓ v, FinishedOn a g p v ℓ ∧ m = formatted vouchContext v.bytes) ∨
    ∃ ctx M, ctx.length ≤ 255 ∧ ¬ Reserved P.T ctx M ∧ m = formatted ctx M
theorem Asked.later {g g' : State P I} {m} (h : Asked a p g m) (l : g.Later g') : Asked a p g' m := by
  refine h.imp_left fun ⟨ℓ, v, ⟨r, e, hp, hv⟩, hm⟩ => ?_
  obtain ⟨r', e', l⟩ := l.runs ℓ r e
  exact ⟨ℓ, v, ⟨r', e', l.p.trans hp, l.vouch hv⟩, hm⟩
theorem signBy_log (q : ℕ) (m : Bytes) (log) : Leaves (fun r => ∀ x ∈ r.2.map Prod.fst, x ∈ log.map Prod.fst ∨ q = p ∧ x = m)
    ((signBy P I q m).serve (logging P I p sk K) log) := by
  simp only [signBy, serve_call, logging]
  refine leaves_ite (fun e => Leaves.map _ (Leaves.of_forall (fun s x hx => ?_) _)) fun _ =>
    Leaves.map _ (Leaves.of_forall (fun _ _ hx => .inl hx) _)
  exact (List.mem_cons.1 hx).symm.imp_right fun h => ⟨e, h⟩
/-- What a move adds to the log. -/
theorem host_log (x : Move P I) (g : State P I) (log) :
    Leaves (fun r => ∀ m ∈ r.2.map Prod.fst, m ∈ log.map Prod.fst ∨ Asked a p r.1.2 m)
      ((host P I a x g).serve (logging P I p sk K) log) := by
  have quiet (h : Quiet p sk K (host P I a x g)) : Leaves (fun r => ∀ m ∈ r.2.map Prod.fst, m ∈ log.map Prod.fst ∨
    Asked a p r.1.2 m) ((host P I a x g).serve (logging P I p sk K) log) := (h log).mono fun r hr m hm => .inl (hr ▸ hm)
  cases x with
  | point x => exact quiet (quiet_seq (quiet_lift _) fun _ => quiet_pure _)
  | offer q L i =>
    refine quiet ?_
    simp only [host]
    split
    · split_ifs
      · exact quiet_seq (quiet_sample _) fun _ => quiet_seq (quiet_sample _) fun _ => quiet_seq (quiet_lift _) fun _ =>
          quiet_pure _
      · exact quiet_pure _
    · exact quiet_pure _
  | «open» ℓ S ds salt sum terms => exact quiet (quiet_onRun _ _ _)
  | commit ℓ => exact quiet (quiet_seq (quiet_sample _) fun _ => quiet_seq (quiet_sample _) fun _ => quiet_onRun _ _ _)
  | reveal ℓ n salt ds sum ctx M => exact quiet (quiet_seq (quiet_onRun _ _ _) fun _ => quiet_pure _)
  | answer ℓ n ops => exact quiet (quiet_onRun _ _ _)
  | corrupt q =>
    refine quiet ?_
    simp only [host]
    split <;> exact quiet_pure _
  | other q ctx M =>
    simp only [host]
    split
    · split_ifs with c
      · rw [serve_map]
        exact Leaves.map _ ((signBy_log q _ log).mono fun r hr m hm =>
          (hr m hm).imp_right fun h => .inr ⟨ctx, M, c.2.1, c.2.2, h.2⟩)
      · exact fun _ => .inl
    · exact fun _ => .inl
  | finish ℓ ops =>
    simp only [host, serve_seq]
    refine Leaves.bind ((quiet_onRun ℓ g _ log).and (leaves_served (leaves_onRun ℓ g (keeps_finish (a := a) ops)) _ log))
      fun y ⟨hl, hy⟩ => ?_
    split
    next m hm =>
      rw [serve_seq, hl]
      refine Leaves.bind (signBy_log _ m log) fun s hs x hx => (hs x hx).imp_right fun h => ?_
      rcases hy with e | ⟨r, r', e, -, ⟨k, hv⟩, e'⟩
      · rw [e] at hm; cases hm
      · obtain ⟨v, hv, rfl⟩ := hv m hm
        refine .inl ⟨ℓ, v, ⟨r', ?_, k.1.p.trans (by simpa [e] using h.1), hv⟩, h.2⟩
        show y.1.2.runs ℓ = _
        rw [e']; exact update_self ..
    · exact fun _ hx => .inl (hl ▸ hx)

/-! ## The end -/
variable (γ : (x : Point I.PK P.b) → x.Ans)
theorem not_asked {out : Output I} {g : State P I} (F : Formed γ a out) (G : g.Good)
    (no : ¬ ∃ ℓ, FinishedOn a g p (vouchOf γ a out) ℓ) : ¬ Asked a p g (formatted vouchContext (vouchOf γ a out).bytes) := by
  rintro (⟨ℓ, v, ⟨r, e, hp, hv⟩, hm⟩ | ⟨ctx, M, hc, hr, hm⟩)
  · obtain ⟨-, o2, o3, o4, -⟩ := F.ok
    have fit : (vouchOf γ a out).Fit := ⟨by have := F.t; have := F.length; simp only [vouchOf]; omega,
      fun j hj => by have := F.places j hj; omega, by have := F.dates; simp only [vouchOf]; omega,
      by have := F.dates; simp only [vouchOf]; omega⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := Vouch.bytes_inj fit ((G ℓ r e).2.fit hv)
      (formatted_inj length_vouchContext length_vouchContext hm).2
    obtain ⟨h1, h2⟩ := Run.vouch_pk hv
    refine no ⟨ℓ, r, e, hp, hv.trans (congrArg some ?_)⟩
    obtain ⟨h, S, ⟨rho, A, t1⟩, terms⟩ := v
    simp only [vouchOf, Certificate.pk] at *
    simp only [e1, e2, e3, e4, e5, h1, h2, if_true]
  · obtain ⟨e1, e2⟩ := formatted_inj length_vouchContext hc hm
    exact hr ⟨e1.symm, _, F.length, e2⟩
variable [Inhabited I.Sig]
end Nilas.Split
