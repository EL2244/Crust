import Common.Hops.Main
import Common.Tools.Prog
/-! # Couplings of two programs under two hosts

The left host may have states from which nothing counts any more. -/
noncomputable section
namespace AllLive.Proof.Couple
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q Q' Z Z' σ σ' α α' β β' Y : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
abbrev Host {Q : Type} (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ)
/-- A host with states that are dead and stay so. -/
structure Side {Q : Type} (R : Q → Type) (σ : Type) where
  (run : Host R σ) (dead : σ → Prop) (stays : ∀ x s, dead s → ∀ r ∈ (run x s).support, dead r.2)
def Side.plain (h : Host R σ) : Side R σ := ⟨h, fun _ => False, fun _ _ d => d.elim⟩
theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem avg_map' (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := by
  rw [PMF.map, avg_bind']; exact congrArg _ (funext fun a => avg_pure _ _)
theorem avg_le {p : PMF β} {F : β → ℝ≥0∞} {c : ℝ≥0∞} (e : ∀ b, F b ≤ c) : avg p F ≤ c :=
  (avg_le_avg (F' := fun _ => c) fun b _ => e b).trans (Hop.avg_const ..).le
theorem le_avg {p : PMF β} {F : β → ℝ≥0∞} {c : ℝ≥0∞} (e : ∀ b, c ≤ F b) : c ≤ avg p F :=
  (Hop.avg_const ..).ge.trans (avg_le_avg (F := fun _ => c) fun b _ => e b)
theorem Side.zero (h : Side R σ) (p : Prog Q R α) {F : α × σ → ℝ≥0∞} (e : ∀ a u, h.dead u → F (a, u) = 0) :
    ∀ t, h.dead t → avg (lawWith h.run p t) F = 0 := by
  induction p with
  | ret a => exact fun t d => (avg_pure ..).trans (e a t d)
  | draw l k ih => exact fun t d => (avg_bind' ..).trans (le_antisymm (avg_le fun b => (ih b t d).le) zero_le)
  | ask x k ih =>
    exact fun t d => (avg_bind' ..).trans (le_antisymm
      ((avg_le_avg (F' := fun _ => 0) fun r hr => (ih r.1 r.2 (h.stays x t d r hr)).le).trans (Hop.avg_const ..).le) zero_le)
/-- Each mean over `p` from `t` that vanishes on dead states lies under the mean over `p'` from `t'` of a function that is
larger on related ends. -/
def Le (h : Side R σ) (h' : Host R' σ') (p : Prog Q R α) (t : σ) (p' : Prog Q' R' α') (t' : σ')
    (J : α → σ → α' → σ' → Prop) : Prop := ∀ (F : α × σ → ℝ≥0∞) (F' : α' × σ' → ℝ≥0∞), (∀ a u, h.dead u → F (a, u) = 0) →
  (∀ a u a' u', J a u a' u' → F (a, u) ≤ F' (a', u')) → avg (lawWith h.run p t) F ≤ avg (lawWith h' p' t') F'
variable {h : Side R σ} {h' : Host R' σ'} {t : σ} {t' : σ'} {J : α → σ → α' → σ' → Prop}
namespace Le
theorem dead {p : Prog Q R α} {p' : Prog Q' R' α'} (d : h.dead t) : Le h h' p t p' t' J := fun _ _ z _ =>
  (h.zero p z t d).le.trans zero_le
theorem pure {a : α} {a' : α'} (j : J a t a' t') : Le h h' (Pure.pure a) t (Pure.pure a') t' J := fun F F' _ le =>
  (avg_pure _ F).le.trans ((le _ _ _ _ j).trans (avg_pure _ F').ge)
theorem bind {p : Prog Q R α} {p' : Prog Q' R' α'} {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'}
    {J' : β → σ → β' → σ' → Prop} (l : Le h h' p t p' t' J) (k : ∀ a u a' u', J a u a' u' → Le h h' (f a) u (f' a') u' J') :
    Le h h' (p >>= f) t (p' >>= f') t' J' := fun F F' z le => by
  show avg (lawWith h.run (p.bind f) t) F ≤ avg (lawWith h' (p'.bind f') t') F'
  rw [lawWith_bind, lawWith_bind, avg_bind', avg_bind']
  exact l _ _ (fun a u d => h.zero (f a) z u d) fun a u a' u' j => k a u a' u' j F F' z le
theorem map {p : Prog Q R α} {p' : Prog Q' R' α'} {f : α → β} {f' : α' → β'} {J' : β → σ → β' → σ' → Prop}
    (l : Le h h' p t p' t' J) (k : ∀ a u a' u', J a u a' u' → J' (f a) u (f' a') u') : Le h h' (f <$> p) t (f' <$> p') t' J' :=
  l.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun a u a' u' j => .pure (k a u a' u' j)
theorem mono {p : Prog Q R α} {p' : Prog Q' R' α'} {J' : α → σ → α' → σ' → Prop} (l : Le h h' p t p' t' J)
    (k : ∀ a u a' u', J a u a' u' → J' a u a' u') : Le h h' p t p' t' J' := fun F F' z le => l F F' z fun a u a' u' j =>
  le a u a' u' (k a u a' u' j)
/-- Both sides draw from one distribution. -/
theorem draw (l : PMF β) {f : β → Prog Q R α} {f' : β → Prog Q' R' α'} (k : ∀ b, Le h h' (f b) t (f' b) t' J) :
    Le h h' (sample l >>= f) t (sample l >>= f') t' J := fun F F' z le => by
  show avg (l.bind fun b => lawWith h.run (f b) t) F ≤ avg (l.bind fun b => lawWith h' (f' b) t') F'
  rw [avg_bind', avg_bind']; exact avg_le_avg fun b _ => k b F F' z le
theorem sample (l : PMF β) : Le h h' (Common.sample l) t (Common.sample l) t' fun a u a' u' => a' = a ∧ u = t ∧ u' = t' :=
  draw l (f := Pure.pure) (f' := Pure.pure) fun _ => .pure ⟨rfl, rfl, rfl⟩
/-- One side draws alone. -/
theorem drawLeft (l : PMF β) {f : β → Prog Q R α} {p' : Prog Q' R' α'} (k : ∀ b, Le h h' (f b) t p' t' J) :
    Le h h' (Common.sample l >>= f) t p' t' J := fun F F' z le => by
  show avg (l.bind fun b => lawWith h.run (f b) t) F ≤ _
  rw [avg_bind']; exact avg_le fun b => k b F F' z le
theorem drawRight (l : PMF β) {p : Prog Q R α} {f' : β → Prog Q' R' α'} (k : ∀ b, Le h h' p t (f' b) t' J) :
    Le h h' p t (Common.sample l >>= f') t' J := fun F F' z le => by
  show _ ≤ avg (l.bind fun b => lawWith h' (f' b) t') F'
  rw [avg_bind']; exact le_avg fun b => k b F F' z le
/-- A program may be swapped for one with the same distribution. -/
theorem congr {p q : Prog Q R α} {p' q' : Prog Q' R' α'} {s : σ} {s' : σ'} (l : Le h h' q s q' s' J)
    (e : lawWith h.run p t = lawWith h.run q s) (e' : lawWith h' p' t' = lawWith h' q' s') : Le h h' p t p' t' J :=
  fun F F' z le => by rw [e, e']; exact l F F' z le
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} {I : σ → σ' → Prop}
    (k : ∀ i u u', I u u' → Le h h' (f i) u (f' i) u' fun a v a' v' => a' = a ∧ I v v') :
    ∀ t t', I t t' → Le h h' (Common.each n f) t (Common.each n f') t' fun a v a' v' => a' = a ∧ I v v' := by
  induction n with
  | zero => exact fun t t' i => .pure ⟨rfl, i⟩
  | succ n ih => exact fun t t' i => (k 0 t t' i).bind fun a u a' u' j =>
      (ih (fun i => k i.succ) u u' j.2).bind fun v w v' w' j' => .pure ⟨by rw [j.1, j'.1], j'.2⟩
theorem refl (p : Prog Q R α) (t : σ) : Le h h.run p t p t fun a u a' u' => a' = a ∧ u' = u :=
  fun _ _ _ le => avg_le_avg fun _ _ => le _ _ _ _ ⟨rfl, rfl⟩
/-- A program over calls that fit. -/
theorem along {low : (z : Z) → Prog Q R (V z)} {low' : (z : Z) → Prog Q' R' (V z)} {I : σ → σ' → Prop} {ok : Z → Bool}
    (l : ∀ z u u', ok z → I u u' → Le h h' (low z) u (low' z) u' fun a v a' v' => a' = a ∧ I v v') (p : Prog Z V α)
    (c : Law.Calls (!ok ·) p 0) : ∀ t t', I t t' → Le h h' (p.via low) t (p.via low') t' fun a v a' v' => a' = a ∧ I v v' := by
  induction p with
  | ret a => exact fun _ _ i => .pure ⟨rfl, i⟩
  | draw q k ih =>
    intro t t' i F F' z le
    show avg (q.bind _) F ≤ avg (q.bind _) F'
    rw [avg_bind', avg_bind']; exact avg_le_avg fun b hb => ih b (c b hb) t t' i F F' z le
  | ask z k ih =>
    have o : ok z := by simpa using c.1
    exact fun t t' i => bind (l z t t' o i) fun a v a' v' j => by
      rw [j.1]; exact ih a (by simpa using c.2 a) v v' j.2
end Le

/-! ## Drawn tables as hosts -/
def lazyHost (ν : (z : Z) → PMF (V z)) : Host V (Tab V) := fun z T => lazyT ν (call z) T
theorem law_lazy (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : lawWith (lazyHost ν) p T = lazyT ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask z k ih =>
    exact (congrArg (lazyT ν (call z) T).bind (funext fun r : V z × Tab V => ih r.1 r.2)).trans (lazyT_bind (call z) k T).symm
/-- A read of a cell that holds `o`: the value and `t`, or a new value `v` and `a v`. -/
def peek (μ : PMF Y) (o : Option Y) (t : σ) (a : Y → σ) : PMF (Y × σ) := o.elim (μ.map fun v => (v, a v)) fun v => .pure (v, t)
theorem lazyT_call (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    lazyT ν (call z) T = peek (ν z) (T z) T fun v => update T z (some v) := by
  cases e : T z with
  | some v => exact lazyT_ask_some _ e
  | none => exact lazyT_ask_none _ e
theorem peek_map (μ : PMF Y) (o : Option Y) (t : σ) (a : Y → σ) (f : σ → σ') :
    (peek μ o t a).map (fun r => (r.1, f r.2)) = peek μ o (f t) fun v => f (a v) := by
  cases o with
  | some v => exact PMF.pure_map ..
  | none => exact PMF.map_comp ..
theorem law_call (g : Host R σ) (x : Q) (t : σ) : lawWith g (call x) t = g x t := PMF.bind_pure _
theorem law_read (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    lawWith (lazyHost ν) (call z) T = peek (ν z) (T z) T fun v => update T z (some v) := (law_call ..).trans (lazyT_call ..)
theorem law_sample (g : Host R σ) (μ : PMF Y) (t : σ) : lawWith g (sample μ) t = peek μ none t fun _ => t := rfl
theorem Le.peek {p : Prog Q R Y} {p' : Prog Q' R' Y} {μ : PMF Y} {o : Option Y} {a : Y → σ} {a' : Y → σ'}
    {J : Y → σ → Y → σ' → Prop} (e : lawWith h.run p t = peek μ o t a) (e' : lawWith h' p' t' = peek μ o t' a')
    (old : ∀ v, J v t v t') (new : ∀ v, o = none → J v (a v) v (a' v)) : Le h h' p t p' t' J := fun F F' _ le => by
  rw [e, e']
  cases o with
  | some v => exact (avg_pure _ F).le.trans ((le _ _ _ _ (old v)).trans (avg_pure _ F').ge)
  | none =>
    simp only [Couple.peek, Option.elim, avg_map']
    exact avg_le_avg fun v _ => le _ _ _ _ (new v rfl)
theorem Le.drawn {p : Prog Q R Y} {p' : Prog Q' R' Y} {μ : PMF Y} {a : Y → σ} {a' : Y → σ'} {J : Y → σ → Y → σ' → Prop}
    (e : lawWith h.run p t = μ.map fun v => (v, a v)) (e' : lawWith h' p' t' = μ.map fun v => (v, a' v))
    (new : ∀ v, J v (a v) v (a' v)) : Le h h' p t p' t' J := fun F F' _ le => by
  rw [e, e', avg_map', avg_map']; exact avg_le_avg fun v _ => le _ _ _ _ (new v)
theorem avg_peek {μ : PMF Y} {o : Option Y} {a : Y → σ} {a' : Y → σ'} {G : Y × σ → ℝ≥0∞}
    {G' : Y × σ' → ℝ≥0∞} (old : ∀ v, G (v, t) ≤ G' (v, t')) (new : ∀ v, G (v, a v) ≤ G' (v, a' v)) :
    avg (peek μ o t a) G ≤ avg (peek μ o t' a') G' := by
  cases o with
  | some v => exact (avg_pure _ G).le.trans ((old v).trans (avg_pure _ G').ge)
  | none => simp only [peek, Option.elim, avg_map']; exact avg_le_avg fun v _ => new v
/-- The host `w` on drawn oracles, beside drawn side oracles. -/
def beneath (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (w : (x : Q) → σ → Prog Z V (R x × σ)) :
    Host (Two R V') (σ × Tab V × Tab V')
  | .inl x, u => (lazyT ν (w x u.1) u.2.1).map fun r => (r.1.1, r.1.2, r.2, u.2.2)
  | .inr z, u => (lazyT ν' (call z) u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
theorem law_beneath (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (w : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog (Q ⊕ Z') (Two R V') α) (s : σ) (T : Tab V) (T' : Tab V') : lazyT ν ((p.serve (keeps ν') T').serve w s) T =
      (lawWith (beneath ν ν' w) p (s, T, T')).map fun r => (((r.1, r.2.2.2), r.2.1), r.2.2.1) := by
  induction p generalizing s T T' with
  | ret a => simp only [lawWith, PMF.pure_map]; rfl
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s T T')).trans (PMF.map_bind ..).symm
  | ask c k ih =>
    rcases c with x | z
    · refine (lazyT_bind (w x s) (fun r => ((k r.1).serve (keeps ν') T').serve w r.2) T).trans ?_
      simp only [lawWith, beneath, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun r => ih _ _ _ _)
    · simp only [lawWith, beneath, PMF.map_bind, PMF.bind_map, Prog.serve, keeps, call]
      cases e : T' z with
      | some v => rw [lazyT_ask_some _ e, lazyT_ret, PMF.pure_bind]; exact ih v s T T'
      | none =>
        rw [lazyT_ask_none _ e, PMF.bind_bind]
        exact congrArg (ν' z).bind (funext fun v => by rw [lazyT_ret, PMF.pure_bind]; exact ih v s T _)
/-- The chance of a game is a mean under the host of its drawn oracles. -/
theorem chance_lazy {I σ₀ β : Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ₀))
    (a : (x : Q) → σ₀ → Prog Z V (R x × σ₀)) (l : β → σ₀ → Prog Z V Bool) (A : I → Prog Q R β) :
    (Game.on ν f a l).chance A = (avg (lawWith (lazyHost ν) (play f a l A) fun _ => none) fun r => indB r.1).toReal := by
  rw [chance_on, law_lazy, lazy_eq_map, ← avg_map' _ Prod.fst indB, avg_true]
theorem avg_ne_top (p : PMF α) {F : α → ℝ≥0∞} (e : ∀ a, F a ≤ 1) : avg p F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le e)
theorem indB_le_one (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
end AllLive.Proof.Couple
