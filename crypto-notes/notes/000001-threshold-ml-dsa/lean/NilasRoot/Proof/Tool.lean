import Common.Layer
import Common.Ladder.Proof.Law
/-! # Tools: hosts under hosts, results on all paths, and lazily sampled oracles -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder
open scoped ENNReal
variable {Q Q' Q'' Z Z' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Programs -/
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (k : α → Prog Q R β) (s : σ) :
    (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    show (h x s).bind (fun r => (f r.1 >>= k).serve h r.2) = ((h x s).bind _).bind _
    simp only [ih]; exact (bind_bind ..).symm
theorem serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := serve_bind h p _ s
theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (k : α → Prog Q R β) :
    (p >>= k).via h = p.via h >>= fun a => (k a).via h := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact (congrArg _ (funext ih)).trans (bind_bind ..).symm
theorem via_map (h : (x : Q) → Prog Q' R' (R x)) (f : α → β) (p : Prog Q R α) : (f <$> p).via h = f <$> p.via h :=
  via_bind h p _
theorem via_via (h : (x : Q) → Prog Q' R' (R x)) (h' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) :
    (p.via h).via h' = p.via fun x => (h x).via h' := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact (via_bind h' (h x) _).trans (congrArg _ (funext ih))
theorem via_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) (s : σ) :
    (p.serve h s).via h' = p.serve (fun x s => (h x s).via h') s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih => exact (via_bind h' (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- A routed program under a host that answers each routed call with no change of state. -/
theorem serve_via (f : (x : Q) → Prog Q' R' (R x)) (h : (y : Q') → σ → Prog Q'' R'' (R' y × σ))
    (g : (x : Q) → Prog Q'' R'' (R x)) (s : σ) (e : ∀ x, (f x).serve h s = (·, s) <$> g x) (p : Prog Q R α) :
    (p.via f).serve h s = (·, s) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    refine (serve_bind h (f x) _ s).trans ?_
    rw [e, bind_map_left]
    exact (congrArg _ (funext ih)).trans (bind_bind ..).symm
/-- One host on both states. -/
def nest (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (x : Q) (s : σ × τ) :
    Prog Q'' R'' (R x × σ × τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve h' s.2
theorem serve_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (p : Prog Q R α)
    (s : σ) (t : τ) : (p.serve h s).serve h' t = (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (nest h h') (s, t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s t)
  | ask x f ih =>
    refine (serve_bind h' (h x s) _ t).trans ?_
    show _ = _ <$> (nest h h' x (s, t) >>= _)
    rw [nest, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih ..)
/-- A host whose state is a picture of another host's state. -/
theorem serve_image (φ : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {H : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, H x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (p : Prog Q R α) (s : σ) :
    p.serve H (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show H x (φ s) >>= _ = _ <$> (h x s >>= _)
    rw [e, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-! ## Results on all paths -/
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p)
    (g : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact g a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind h fun _ h => h
theorem leaves_all {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (f : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (p := f x) (leaves_true _) fun r _ => ih r (h r)
theorem leaves_support {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [show lawWith h (.ret a) s = PMF.pure (a, s) from rfl, PMF.support_pure] at hr; exact hr ▸ l
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) s r hb
  | ask x k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (l b.1) b.2 r hb
/-- An invariant of a host's state and of the state below it holds at the end of the run. -/
theorem serve_keeps (g : (y : Q') → τ → PMF (R' y × τ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (Inv : σ → τ → Prop)
    (step : ∀ x s t, Inv s t → ∀ r ∈ (lawWith g (h x s) t).support, Inv r.1.2 r.2) (p : Prog Q R α) :
    ∀ s t, Inv s t → ∀ r ∈ (lawWith g (p.serve h s) t).support, Inv r.1.2 r.2 := by
  induction p with
  | ret a => intro s t i r hr; rw [show lawWith g ((Prog.ret a).serve h s) t = PMF.pure ((a, s), t) from rfl,
      PMF.support_pure] at hr; exact hr ▸ i
  | draw q k ih => intro s t i r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s t i r hb
  | ask x k ih =>
    intro s t i r hr
    rw [show (Prog.ask x k).serve h s = h x s >>= fun r => (k r.1).serve h r.2 from rfl, lawWith_bind] at hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih _ _ _ (step x s t i b hb) r hr

/-! ## Lazy sampling -/
abbrev Tab (V : Z → Type) := (z : Z) → Option (V z)
variable (ν : (z : Z) → PMF (V z))
theorem upd_ne {T : Tab V} {y z : Z} (h : y ≠ z) (v) : update T z v y = T y := update_of_ne h ..
/-- The random oracles as a host on tables. -/
def ans (z : Z) (T : Tab V) : PMF (V z × Tab V) := (Env.random ν).answer z T
theorem law_ans (p : Prog Z V α) (T : Tab V) : (lawWith (ans ν) p T).map Prod.fst = lazy ν p T := lawWith_random ν p T
theorem lazy_some {z : Z} {T : Tab V} {v} (e : T z = some v) (k : V z → Prog Z V α) : lazy ν (.ask z k) T = lazy ν (k v) T := by
  rw [lazy, e]
theorem lazy_none {z : Z} {T : Tab V} (e : T z = none) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by
  rw [lazy, e]
theorem lazy_draw_comm (μ : PMF γ) (q : Prog Z V β) (k : γ → β → Prog Z V α) (T : Tab V) :
    lazy ν (q >>= fun b => .draw μ (k · b)) T = μ.bind fun c => lazy ν (q >>= k c) T := by
  simp only [← law_ans]
  rw [← PMF.map_bind]
  exact congrArg _ ((Same.sample_comm μ q k).symm _ _ T)
theorem lazy_ask_comm (z : Z) (q : Prog Z V β) (k : V z → β → Prog Z V α) (T : Tab V) :
    lazy ν (.ask z fun v => q >>= k v) T = lazy ν (q >>= fun b => .ask z (k · b)) T := by
  induction q generalizing T with
  | ret b => rfl
  | draw μ f ih =>
    show _ = μ.bind fun c => lazy ν (f c >>= fun b => .ask z (k · b)) T
    simp only [← ih]
    cases e : T z with
    | some v => simp only [lazy_some ν e]; rfl
    | none => simp only [lazy_none ν e]; exact PMF.bind_comm ..
  | ask y f ih =>
    show lazy ν (.ask z fun v => .ask y fun u => f u >>= k v) T = lazy ν (.ask y fun u => f u >>= fun b => .ask z (k · b)) T
    by_cases c : y = z
    · subst c
      cases e : T y with
      | some v => simp only [lazy_some ν e, ← ih]
      | none => simp only [lazy_none ν e, ← ih, lazy_some ν (update_self y _ T)]
    · cases e : T z with
      | some v => cases e' : T y with
        | some u => simp only [lazy_some ν e, lazy_some ν e', ← ih]
        | none =>
          simp only [lazy_some ν e, lazy_none ν e', ← ih]
          exact congrArg _ (funext fun u => (lazy_some ν (T := update T y (some u)) ((update_of_ne (Ne.symm c) ..).trans e)
            fun v => f u >>= k v).symm)
      | none => cases e' : T y with
        | some u =>
          simp only [lazy_none ν e, lazy_some ν e', ← ih]
          exact congrArg _ (funext fun v => lazy_some ν ((update_of_ne c ..).trans e') _)
        | none =>
          simp only [lazy_none ν e, lazy_none ν e', ← ih]
          have a (v) := lazy_none ν (T := update T z (some v)) ((update_of_ne c ..).trans e') (fun u => f u >>= k v)
          have b (u) := lazy_none ν (T := update T y (some u)) ((update_of_ne (Ne.symm c) ..).trans e) (fun v => f u >>= k v)
          simp only [a, b, update_comm c]
          exact PMF.bind_comm ..
/-- Two programs on random oracles may change places. -/
theorem lazy_comm (p : Prog Z V α) (q : Prog Z V β) (k : α → β → Prog Z V γ) (T : Tab V) :
    lazy ν (p >>= fun a => q >>= k a) T = lazy ν (q >>= fun b => p >>= fun a => k a b) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ f ih => exact (congrArg _ (funext fun c => ih c T)).trans (lazy_draw_comm ν μ q (fun c b => f c >>= (k · b)) T).symm
  | ask z f ih =>
    refine Eq.trans ?_ (lazy_ask_comm ν z q (fun v b => f v >>= (k · b)) T)
    show lazy ν (.ask z fun v => f v >>= fun a => q >>= k a) T = _
    cases e : T z with
    | some v => simp only [lazy_some ν e, ih]
    | none => simp only [lazy_none ν e, ih]
theorem lazy_const (q : Prog Z V β) (a : α) (T : Tab V) : lazy ν (q >>= fun _ => pure a) T = .pure a := by
  induction q generalizing T with
  | ret b => rfl
  | draw μ f ih => exact (congrArg _ (funext fun c => ih c T)).trans (PMF.bind_const ..)
  | ask z f ih =>
    show lazy ν (.ask z fun v => f v >>= fun _ => pure a) T = _
    cases e : T z with
    | some v => rw [lazy_some ν e, ih]
    | none => simp only [lazy_none ν e, ih]; exact PMF.bind_const ..
theorem lazy_congr (p : Prog Z V α) {f g : α → Prog Z V β} (e : ∀ a T, lazy ν (f a) T = lazy ν (g a) T) (T : Tab V) :
    lazy ν (p >>= f) T = lazy ν (p >>= g) T := by
  rw [← law_ans, ← law_ans, lawWith_bind, lawWith_bind, PMF.map_bind, PMF.map_bind]
  simp only [law_ans, e]
/-- A program whose result nobody reads may be dropped. -/
theorem lazy_drop (q : Prog Z V β) (p : Prog Z V α) (T : Tab V) : lazy ν (q >>= fun _ => p) T = lazy ν p T := by
  have := lazy_comm ν q p (fun _ a => pure a) T
  rw [bind_pure] at this
  rw [this, lazy_congr ν p (g := pure) fun a T => lazy_const ν q a T, bind_pure]
theorem win_lazy (p : Prog Z V Prop) (T : Tab V) : win (ans ν) p T = lazy ν p T True := congrArg (· True) (law_ans ν p T)
theorem pr_lazy (p : Prog Z V Prop) : (Env.random ν).Pr p = (win (ans ν) p fun _ => none).toReal := by
  rw [Env.Pr, law_random, win_lazy]
def laws (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z
def tabs (T : Tab V) (T' : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => T' z
/-- Private tables are further random oracles. -/
theorem lazy_keeps (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V) (T' : Tab V') :
    lazy ν (Prod.fst <$> p.serve (keeps ν') T') T =
      lazy (laws ν ν') p (tabs T T') := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw μ f ih => exact congrArg _ (funext fun c => ih c T T')
  | ask y f ih =>
    rcases y with z | z
    · show lazy ν (.ask z fun v => Prod.fst <$> (f v).serve (keeps ν') T') T = _
      cases e : T z with
      | some v => rw [lazy_some ν e, lazy_some (laws ν ν') (T := tabs T T') (z := Sum.inl z) e, ih]
      | none =>
        rw [lazy_none ν e, lazy_none (laws ν ν') (T := tabs T T') (z := Sum.inl z) e]
        refine congrArg _ (funext fun v => (ih ..).trans (congrArg _ (funext fun y => ?_)))
        rcases y with y | y
        · by_cases c : y = z
          · subst c; simp [tabs]
          · rw [upd_ne (by simpa using c)]; exact update_of_ne c ..
        · rw [upd_ne (by simp)]; rfl
    · show lazy ν (_ <$> (keeps ν' (.inr z) T' >>= _)) T = _
      cases e : T' z with
      | some v => rw [lazy_some (laws ν ν') (T := tabs T T') (z := Sum.inr z) e, ← ih]; simp only [keeps, e]; rfl
      | none =>
        rw [lazy_none (laws ν ν') (T := tabs T T') (z := Sum.inr z) e]; simp only [keeps, e]
        refine congrArg _ (funext fun v => (ih ..).trans (congrArg _ (funext fun y => ?_)))
        rcases y with y | y
        · rw [upd_ne (by simp)]; rfl
        · by_cases c : y = z
          · subst c; simp [tabs]
          · rw [upd_ne (by simpa using c)]; exact update_of_ne c ..
/-- Oracles may be read through a one-to-one map of points. -/
theorem lazy_relabel (ν' : (z : Z') → PMF (V' z)) (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (inj : Injective e)
    (law : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog Z V α) (T' : Tab V') :
    lazy ν' (p.via fun z => m z <$> call (e z)) T' = lazy ν p fun z => (T' (e z)).map (m z) := by
  induction p generalizing T' with
  | ret a => rfl
  | draw μ f ih => exact congrArg _ (funext fun c => ih c T')
  | ask z f ih =>
    show lazy ν' (.ask (e z) fun v => (f (m z v)).via _) T' = _
    cases c : T' (e z) with
    | some v => rw [lazy_some ν' c, ih, lazy_some ν (v := m z v) (by simp [c])]
    | none =>
      rw [lazy_none ν' c, lazy_none ν (by simp [c]), ← law, PMF.bind_map]
      refine congrArg _ (funext fun v => (ih ..).trans (congrArg _ (funext fun y => ?_)))
      by_cases d : y = z
      · subst d; simp
      · rw [update_of_ne d, update_of_ne (inj.ne d)]

/-! ## Tests that draw nothing give the same result again -/
/-- The table holds each value that the program reads, and the result is `a`. -/
def Decides (T : Tab V) : Prog Z V α → α → Prop
  | .ret b, a => b = a
  | .draw .., _ => False
  | .ask z k, a => ∃ v, T z = some v ∧ Decides T (k v) a
def Extends (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Decides.mono {T T' : Tab V} (e : Extends T T') {p : Prog Z V α} {a} (d : Decides T p a) : Decides T' p a := by
  induction p with
  | ret b => exact d
  | draw μ f ih => exact d
  | ask z f ih => obtain ⟨v, h, d⟩ := d; exact ⟨v, e z v h, ih v d⟩
theorem answer_support {z : Z} {T : Tab V} {r} (h : r ∈ (ans ν z T).support) :
    Extends T r.2 ∧ r.2 z = some r.1 := by
  cases e : T z with
  | some v =>
    simp only [ans, Env.random, e, PMF.support_pure] at h
    subst h; exact ⟨fun _ _ h => h, e⟩
  | none =>
    simp only [ans, Env.random, e, PMF.support_map] at h
    obtain ⟨v, -, rfl⟩ := h
    refine ⟨fun y u h => ?_, update_self z (some v) T⟩
    by_cases c : y = z
    · subst c; simp [e] at h
    · exact (update_of_ne c ..).trans h
theorem extends_run (p : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ans ν) p T).support, Extends T r.2 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [show lawWith _ (.ret a) T = PMF.pure (a, T) from rfl, PMF.support_pure] at hr
             exact hr ▸ fun _ _ h => h
  | draw μ f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b T r hb
  | ask z f ih =>
    intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact fun y u h => ih _ _ r hr y u ((answer_support ν hb).1 y u h)
theorem decides_run {p : Prog Z V α} (n : NoDraw p) (T : Tab V) :
    ∀ r ∈ (lawWith (ans ν) p T).support, Decides r.2 p r.1 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [show lawWith _ (.ret a) T = PMF.pure (a, T) from rfl, PMF.support_pure] at hr; exact hr ▸ rfl
  | draw μ f ih => exact n.elim
  | ask z f ih =>
    intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨b.1, extends_run ν _ _ r hr z _ (answer_support ν hb).2, ih _ (n _) _ r hr⟩
theorem Decides.lazy {T : Tab V} {p : Prog Z V α} {a} (d : Decides T p a) (k : α → Prog Z V β) :
    lazy ν (p >>= k) T = lazy ν (k a) T := by
  induction p with
  | ret b => exact d ▸ rfl
  | draw μ f ih => exact d.elim
  | ask z f ih => obtain ⟨v, h, d⟩ := d; exact (lazy_some ν h _).trans (ih v d)
theorem noDraw_bind {p : Prog Q R α} {f : α → Prog Q R β} (n : NoDraw p) (m : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact m a
  | draw μ k ih => exact n
  | ask x k ih => exact fun v => ih v (n v)
theorem noDraw_via {p : Prog Q R α} (n : NoDraw p) {f : (x : Q) → Prog Q' R' (R x)} (m : ∀ x, NoDraw (f x)) :
    NoDraw (p.via f) := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact n
  | ask x k ih => exact noDraw_bind (p := f x) (m x) fun v => ih v (n v)
end NilasRoot
