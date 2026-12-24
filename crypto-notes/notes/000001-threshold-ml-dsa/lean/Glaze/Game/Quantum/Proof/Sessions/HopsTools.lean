import Glaze.Game.Quantum.Proof.Sessions.Plan
import JointTest.Quantum.Proof.Pass
import Common.OracleGames.Proof.Chains
/-! # Tools for steps between desks: means over fixed tables, kept cells, and layers into boxes -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open Common.Hop.Moment (rest chance_box)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {Q Q' Z Z' Z₀ Z₁ σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}

/-- The chance to win a box from a state. -/
def won (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (p : Prog Q R Bool) (s : σ) : ℝ≥0∞ :=
  lazy ν (rest h ok p s) (fun _ => none) true
def good (ok : σ → Prop) (b : Bool) (s : σ) : ℝ≥0∞ := ind (b ∧ ok s)
theorem won_ne_top {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {ok p s} : won ν h ok p s ≠ ⊤ := PMF.apply_ne_top _ _
theorem pure_good (ok : σ → Prop) (b : Bool) (s : σ) : PMF.pure (b && decide (ok s)) true = good ok b s := by
  by_cases h : ok s <;> cases b <;> simp [good, h]
theorem fixed_rest (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (p : Prog Q R Bool) (s : σ) :
    fixed g (rest h ok p s) true = val (fun x s => fixed g (h x s)) (good ok) p s :=
  (fixed_run g h (fun b s => pure (b && decide (ok s))) p s).trans (congrArg (val _ · p s) (funext₂ (pure_good ok)))
theorem val_le_one {h : (x : Q) → σ → PMF (R x × σ)} {ok p s} : val h (good ok) p s ≤ 1 := mean_le_one _ fun _ => ind_le_one _

/-! ## Means over fixed tables -/
/-- The value a is the mean of φ over the tables that ν draws. -/
def Averages (ν : (z : Z) → PMF (V z)) (a : ℝ≥0∞) (φ : ((z : Z) → V z) → ℝ≥0∞) : Prop :=
  ∃ p : Prog Z V Bool, lazy ν p (fun _ => none) true = a ∧ ∀ g, fixed g p true = φ g
/-- The map Φ makes of tables that ν' draws tables that ν draws. -/
def Reads (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (Φ : ((z : Z') → V' z) → (z : Z) → V z) : Prop :=
  ∀ p : Prog Z V Bool, ∃ p' : Prog Z' V' Bool, lazy ν' p' (fun _ => none) = lazy ν p (fun _ => none) ∧ ∀ g, fixed g p' = fixed (Φ g) p
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {ν₀ : (z : Z₀) → PMF (V₀ z)} {ν₁ : (z : Z₁) → PMF (V₁ z)}
theorem Averages.le [∀ z, Countable (V z)] {a a' d φ φ'} (u : Averages ν a φ) (u' : Averages ν a' φ') (l : ∀ g, φ g ≤ φ' g + d) :
    a ≤ a' + d := by
  obtain ⟨p, rfl, e⟩ := u; obtain ⟨p', rfl, e'⟩ := u'
  simpa [lazy_pure] using Hop.lazy_le ν p p' (pure false) 1 d fun g => by simpa [e, e', fixed_pure] using l g
theorem Averages.le' [∀ z, Countable (V z)] {a a' φ φ'} (u : Averages ν a φ) (u' : Averages ν a' φ') (l : ∀ g, φ g ≤ φ' g) : a ≤ a' := by
  simpa using u.le (d := 0) u' (by simpa using l)
theorem Averages.read {a φ Φ} (u : Averages ν a φ) (r : Reads ν ν' Φ) : Averages ν' a fun g => φ (Φ g) := by
  obtain ⟨p, rfl, e⟩ := u; obtain ⟨p', l, f⟩ := r p
  exact ⟨p', by rw [l], fun g => by rw [f, e]⟩
theorem averages_won (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok p s) :
    Averages ν (won ν h ok p s) fun g => val (fun x s => fixed g (h x s)) (good ok) p s := ⟨_, rfl, fun g => fixed_rest g ..⟩
theorem fixed_via {r : (z : Z) → Prog Z' V' (V z)} {g' : (z : Z') → V' z} {g : (z : Z) → V z} (e : ∀ z, fixed g' (r z) = .pure (g z))
    (p : Prog Z V β) : fixed g' (p.via r) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind g' (r z) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem Reads.trans {Φ Φ'} (r : Reads ν ν' Φ) (r' : Reads ν' ν₀ Φ') : Reads ν ν₀ fun g => Φ (Φ' g) := fun p => by
  obtain ⟨p', l, f⟩ := r p; obtain ⟨p'', l', f'⟩ := r' p'
  exact ⟨p'', l'.trans l, fun g => (f' g).trans (f _)⟩
/-- Each call is sent on through e, and its answer through m. -/
def sent (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (z : Z) : Prog Z' V' (V z) := m z <$> call (e z)
/-- A one-to-one map of points that keeps the distributions. -/
structure Embeds (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (e : Z → Z') (m : (z : Z) → V' (e z) → V z) : Prop where
  inj : Injective e
  law : ∀ z, (ν' (e z)).map (m z) = ν z
theorem Embeds.keep {e m} (u : Embeds ν ν' e m) (p : Prog Z V β) : lazy ν' (p.via (sent e m)) (fun _ => none) = lazy ν p fun _ => none :=
  tables.1 _ _ _ _ _ ν ν' e m p u.inj u.law
theorem Embeds.reads {e m} (u : Embeds ν ν' e m) : Reads ν ν' fun g z => m z (g (e z)) :=
  fun p => ⟨_, u.keep p, fun _ => fixed_via (fun _ => rfl) p⟩

/-! ## One host under another -/
theorem val_rest (H : (z : Z) → τ → PMF (V z × τ)) (ok' : τ → Prop) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (p s t) :
    val H (good ok') (rest h ok p s) t = val (Common.under H h) (good fun u => ok u.1 ∧ ok' u.2) p (s, t) := by
  show mean (lawWith H (p.serve h s >>= _) t) _ = mean _ _
  rw [mean_lawWith_seq, mean_lawWith_serve]
  refine congrArg _ (funext fun r => (mean_pure _ _).trans (ind_congr ?_))
  simp [and_assoc]
theorem rest_via (r : (z : Z) → Prog Z' V' (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (p s) :
    (rest h ok p s).via r = rest (fun x s => (h x s).via r) ok p s := by
  simp only [rest, Common.via_bind, Common.via_serve, Common.via_pure]
theorem Embeds.won {e m} (u : Embeds ν ν' e m) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok p s) :
    won ν' (fun x s => (h x s).via (sent e m)) ok p s = won ν h ok p s := by rw [Desks.won, ← rest_via, u.keep]; rfl

/-! ## Cells that a host keeps -/
/-- The cells that c marks lie in a table of the host, and the other calls go on. -/
def keepOn (c : Z → Prop) (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : Prog Z V (V z × Tab V) :=
  if c z then (T z).elim ((fun v => (v, update T z (some v))) <$> sample (ν z)) fun v => pure (v, T) else (·, T) <$> call z
theorem lazy_keepOn (c : Z → Prop) (p : Prog Z V β) (T T' : Tab V) :
    lazy ν (Prod.fst <$> p.serve (keepOn c ν) T) T' = lazy ν p fun z => if c z then T z else T' z := by
  induction p using Prog.induction_do generalizing T T' with
  | hp a => rfl
  | hs γ q k ih => exact congrArg q.bind (funext fun b => ih b T T')
  | hc z k ih =>
    rw [serve_seq, serve_call, _root_.map_bind, ← Prog.ask_eq, keepOn]
    by_cases u : c z
    · rw [if_pos u]
      cases h : T z with
      | some v => rw [lazy_ask_some k (v := v) (by simp [u, h]), ← ih]; rfl
      | none =>
        rw [lazy_ask_none k (by simp [u, h])]
        refine congrArg (ν z).bind (funext fun v => (ih v _ T').trans (congrArg _ (funext fun y => ?_)))
        by_cases e : y = z
        · subst e; simp [u]
        · simp [update_of_ne e]
    · rw [if_neg u, bind_map_left, ← Prog.ask_eq]
      cases h : T' z with
      | some v => rw [lazy_ask_some k (v := v) (by simp [u, h]), lazy_ask_some _ h, ← ih]
      | none =>
        rw [lazy_ask_none k (by simp [u, h]), lazy_ask_none _ h]
        refine congrArg (ν z).bind (funext fun v => (ih v T _).trans (congrArg _ (funext fun y => ?_)))
        by_cases e : y = z
        · subst e; simp [u]
        · simp [update_of_ne e]
/-- The answer at z when marked cells are drawn as they are read and the others come from g. -/
def half (c : Z → Prop) (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (z : Z) (T : Tab V) : PMF (V z × Tab V) := fixed g (keepOn c ν z T)
variable {c : Z → Prop} {g : (z : Z) → V z} {z : Z} {T : Tab V}
theorem half_off (u : ¬ c z) : half c ν g z T = .pure (g z, T) := by rw [half, keepOn, if_neg u]; rfl
theorem half_some {v} (u : c z) (h : T z = some v) : half c ν g z T = .pure (v, T) := by rw [half, keepOn, if_pos u, h]; rfl
theorem half_none (u : c z) (h : T z = none) : half c ν g z T = (ν z).map fun v => (v, update T z (some v)) := by
  rw [half, keepOn, if_pos u, h]; rfl
/-- Marked cells are kept by the host. The table starts from a draw of π, which fills marked cells early. -/
theorem averages_kept (c : Z → Prop) (π : PMF (Tab V)) (early : ∀ p : Prog Z V Bool, π.bind (lazy ν p) = lazy ν p fun _ => none)
    (only : ∀ T ∈ π.support, ∀ z, ¬ c z → T z = none) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok p s) :
    Averages ν (won ν h ok p s) fun g => mean π fun T => val (Common.under (half c ν g) h) (good fun u => ok u.1) p (s, T) := by
  have e (T : Tab V) : rest (keepOn c ν) (fun _ => True) (rest h ok p s) T = Prod.fst <$> (rest h ok p s).serve (keepOn c ν) T := by
    simp only [rest, decide_true, Bool.and_true]; rfl
  refine ⟨sample π >>= rest (keepOn c ν) (fun _ => True) (rest h ok p s), ?_, fun g => ?_⟩
  · rw [won, ← early (rest h ok p s)]
    refine congrArg (· true) (bind_congr_support π fun T hT => ?_)
    refine (congrArg (lazy ν · _) (e T)).trans ((lazy_keepOn ..).trans ?_)
    exact congrArg _ (funext fun z => by by_cases u : c z <;> simp [u, only T hT z])
  · refine (bind_true ..).trans (congrArg _ (funext fun T => (fixed_rest ..).trans ((val_rest ..).trans ?_)))
    simp only [and_true]; rfl
theorem averages_kept' (c : Z → Prop) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok p s) :
    Averages ν (won ν h ok p s) fun g => val (Common.under (half c ν g) h) (good fun u => ok u.1) p (s, fun _ => none) := by
  simpa using averages_kept c (.pure fun _ => none) (fun _ => PMF.pure_bind ..) (by simp +contextual) h ok p s

/-! ## A game as a layer into a box -/
/-- The code of a box, with its calls sent by r to the box below or to private oracles. -/
def layer (ν₀ : (z : Z₀) → PMF (V₀ z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop)
    (r : (z : Z) → Prog (Q' ⊕ Z₀) (Two R' V₀) (V z)) : Layer Unit R Bool Unit R' Bool :=
  ⟨σ, Z₀, V₀, ν₀, fun _ => pure ((), s), fun x s => (h x s).via r, fun b s => pure (b && decide (ok s))⟩
variable {s : σ} {h : (x : Q) → σ → Prog Z V (R x × σ)} {ok : σ → Prop} {r : (z : Z) → Prog (Q' ⊕ Z₀) (Two R' V₀) (V z)}
  {t : τ} {h' : (x : Q') → τ → Prog Z' V' (R' x × τ)} {ok' : τ → Prop}
theorem through (B : Caller R) : (box ν' t h' ok').chance ((layer ν₀ s h ok r).run B) =
    (won (laws ν₀ ν') (fun z t => (r z).serve (Hop.under V₀ h') t) ok' (rest h ok (B ()) s) t).toReal := by
  let L : Layer Unit Nothing Unit Unit R' Bool :=
    ⟨Unit, Z₀, V₀, ν₀, fun _ => pure ((), ()), fun e => e.elim, fun _ _ => (rest h ok (B ()) s).via r⟩
  have e : (layer ν₀ s h ok r).run B = L.run fun _ => pure () := funext fun _ => by
    show aside ν₀ (rest _ ok _ s) = aside ν₀ ((rest h ok (B ()) s).via r)
    rw [rest_via]; rfl
  rw [e, Hop.box, comp_on, chance_on, won, rest, ← serve_via]; rfl
/-- Where the box keeps its state, the layer's calls follow a route into a family of oracles of their own. -/
theorem through_still {e m} (u : Embeds ν₁ (laws ν₀ ν') e m) (ρ : (z : Z) → Prog Z₁ V₁ (V z))
    (still : ∀ z, (r z).serve (Hop.under V₀ h') t = (·, t) <$> (ρ z).via (sent e m)) (fine : ok' t) (B : Caller R) :
    (box ν' t h' ok').chance ((layer ν₀ s h ok r).run B) = (won ν₁ (fun x s => (h x s).via ρ) ok (B ()) s).toReal := by
  have all (p : Prog Z V Bool) : rest (fun z t => (r z).serve (Hop.under V₀ h') t) ok' p t = (p.via ρ).via (sent e m) := by
    induction p with
    | ret b => simp only [rest, Prog.serve, Prog.ret_seq, fine, decide_true, Bool.and_true]; rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask z k ih =>
      rw [Moment.rest_ask, still, bind_map_left, Prog.ask_eq, Common.via_bind, Common.via_bind, via_call]
      exact congrArg _ (funext ih)
  rw [through, won, all, u.keep, rest_via]; rfl
variable {o : Q → Bool} {o' : Q' → Bool} {a : Z → Bool}
theorem profile_layer (fw : Forwards o a h) (one : ∀ z, a z → ∃ (y : Q' ⊕ Z₀) (m : Two R' V₀ y → V z), (∀ x, y = .inl x → o' x) ∧ r z = m <$> call y) :
    (layer ν₀ s h ok r).Profile o o' (max · 1) := fun x s hx => by
  rcases fw x s hx with ⟨v, e⟩ | ⟨z, m, hz, e⟩
  · exact ⟨pure v, by simp only [layer, e]; rfl, fun _ => trivial⟩
  · obtain ⟨y, m', hy, e'⟩ := one z hz
    refine ⟨m <$> r z, by simp only [layer, e, Common.via_map, via_call]; exact (Functor.map_map m (·, s) (r z)).symm, fun k => weigh_map _ ?_⟩
    rw [e']; refine weigh_map _ ?_
    rcases y with y | y
    exacts [weigh_below (hy y rfl) (le_max_left ..), weigh_side y (le_max_right ..)]
/-- The own calls of a layer whose messages have prices. -/
theorem own_priced {L : Layer Unit R Bool Unit R' Bool} {k : Q' ⊕ L.Z → Bool} {cost : Q → ℕ} {B : Caller R} {w : ℕ}
    (first : ∃ s, L.first () = pure ((), s)) (host : ∀ x s, ¬ o x → Law.Calls k (L.host x s) (cost x))
    (last : ∀ b s, Law.Calls k (L.last b s) 0) (pay : Sess.Costs cost (B ()) w) : L.Own o k B w := by
  have all (p : Prog Q R Bool) : ∀ s n, Sess.Costs cost p n → L.Mine o k p s n := by
    induction p with
    | ret b => exact fun s n _ => Law.calls_mono (last b s) n.zero_le
    | draw q f ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x f ih =>
      intro s n u
      unfold Layer.Mine
      split_ifs with hx
      · exact fun y => Pass.mine_mono (ih y s _ (u.2 y)) (Nat.sub_le ..)
      · exact Law.spends_of_calls (host x s hx) u.1 fun y m l => Pass.mine_mono (ih y.1 y.2 _ (u.2 _)) l
  obtain ⟨s, e⟩ := first
  intro i; rw [e]; exact all _ s w pay
/-- Gains pass to the box, for a host that makes a marked call only for a price. -/
theorem bounds_layer {cost : Q → ℕ} {B : Caller R} {w : ℕ} {v : Gains} {k : Z → Bool} (fw : Forwards o a h)
    (one : ∀ z, a z → ∃ (y : Q' ⊕ Z₀) (m : Two R' V₀ y → V z), (∀ x, y = .inl x → o' x) ∧ r z = m <$> call y)
    (host : ∀ x s, ¬ o x → Law.Calls k (h x s) (cost x)) (route : ∀ z, Law.Calls (onBelow o') (r z) (k z).toNat)
    (pay : Sess.Costs cost (B ()) w) (b : v.Bounds o B) : (v.under (max · 1) w).Bounds o' ((layer ν₀ s h ok r).run B) :=
  (passes _ _ _ _ _ _ _ _ (layer ν₀ s h ok r) o o' _ (profile_layer fw one)).1 ⟨s⟩ B v w (own_priced ⟨s, rfl⟩ (fun x s hx => by
    have := calls_via (k := 1) (host x s hx) (r := r) (c' := onBelow o') (by simpa using route)
    rwa [one_mul] at this) (fun _ _ => trivial) pay) b
end Glaze.Game.Quantum.Sessions.Desks
