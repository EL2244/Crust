import Graupel.Moves.Quantum.Proof.KeyPlan
/-! # Runs on fixed tables, and one program on two families of tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {α β σ τ Q C Z Z' : Type} {R : Q → Type} {Y : C → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Fixed tables -/
section
variable {f : (x : Q) → σ → R x × σ} {f' : (x : Q) → τ → R x × τ} {φ ψ : α → σ → ℝ≥0∞} {φ' : α → τ → ℝ≥0∞}
theorem walks_mono (h : ∀ a s, φ a s ≤ ψ a s) (p : Prog Q R α) (s) : walks f φ p s ≤ walks f ψ p s := by
  induction p generalizing s with
  | ret a => exact h a s
  | draw q k ih => exact mean_mono _ fun b _ => ih b s
  | ask x k ih => exact ih ..
theorem walks_const (c : ℝ≥0∞) (p : Prog Q R α) (s) : walks f (fun _ _ => c) p s = c := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [walks, ih, mean_const]
  | ask x k ih => exact ih ..
theorem mean_walks (q : PMF β) (χ : β → α → σ → ℝ≥0∞) (p : Prog Q R α) (s) :
    mean q (fun y => walks f (χ y) p s) = walks f (fun a s => mean q (χ · a s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q' k ih => simp only [walks, ← ih]; exact mean_comm ..
  | ask x k ih => exact ih ..
/-- A bound on a set of states that all steps keep, from above and from below. -/
theorem walks_le {c : ℝ≥0∞} (W : σ → Prop) (keep : ∀ x s, W s → W (f x s).2) (h : ∀ a s, W s → φ a s ≤ c) (p : Prog Q R α) (s) (w : W s) :
    walks f φ p s ≤ c := by
  induction p generalizing s with
  | ret a => exact h a s w
  | draw q k ih => exact mean_le _ fun b _ => ih b s w
  | ask x k ih => exact ih _ _ (keep x s w)
theorem le_walks {c : ℝ≥0∞} (W : σ → Prop) (keep : ∀ x s, W s → W (f x s).2) (h : ∀ a s, W s → c ≤ φ a s) (p : Prog Q R α) (s) (w : W s) :
    c ≤ walks f φ p s := by
  induction p generalizing s with
  | ret a => exact h a s w
  | draw q k ih => exact le_mean _ fun b _ => ih b s w
  | ask x k ih => exact ih _ _ (keep x s w)
/-- Two runs side by side. Each step gives one reply and keeps the relation, or ends the comparison. -/
theorem walks_sim (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → φ a s ≤ φ' a t)
    (next : ∀ x s t, Rel s t → ((f x s).1 = (f' x t).1 ∧ Rel (f x s).2 (f' x t).2) ∨ ∀ p p', walks f φ p (f x s).2 ≤ walks f' φ' p' (f' x t).2)
    (p : Prog Q R α) {s t} (r : Rel s t) : walks f φ p s ≤ walks f' φ' p t := by
  induction p generalizing s t with
  | ret a => exact last a s t r
  | draw q k ih => exact mean_mono _ fun y _ => ih y r
  | ask x k ih =>
    rcases next x s t r with ⟨e, r⟩ | o
    · exact (ih _ r).trans_eq (by simp only [walks, e])
    · exact o _ _
variable {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
theorem fixed_walks (n : ∀ x s, NoDraw (h x s)) (g) (p : Prog Q R α) (s) :
    mean (fixed g (p.serve h s)) (fun r => φ r.1 r.2) = walks (Rare.ev g h) φ p s := by
  induction p generalizing s with
  | ret a => exact mean_pure ..
  | draw q k ih => exact (mean_bind ..).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih =>
    refine (congrArg (mean · _) (fixed_bind g (h x s) _)).trans ?_
    rw [fixed_eval g (n x s), PMF.pure_bind]; exact ih ..
theorem runs_mono (e : ∀ a s, φ a s ≤ ψ a s) (p : Prog Q R α) (s) : runs ν h p s φ ≤ runs ν h p s ψ := mean_mono _ fun _ _ => e _ _
/-- A bound at each table holds for drawn tables, also between two callers of other calls. -/
theorem runs_le [∀ z, Countable (V z)] {Q' α' : Type} {R' : Q' → Type} {h' : (x : Q') → τ → Prog Z V (R' x × τ)} {φ' : α' → τ → ℝ≥0∞}
    (n : ∀ x s, NoDraw (h x s)) (n' : ∀ x t, NoDraw (h' x t)) {p : Prog Q R α} {p' : Prog Q' R' α'} {s t}
    (e : ∀ g, walks (Rare.ev g h) φ p s ≤ walks (Rare.ev g h') φ' p' t) : runs ν h p s φ ≤ runs ν h' p' t φ' :=
  averaged _ _ _ _ ν _ _ _ _ fun g => (fixed_walks n g p s).trans_le ((e g).trans_eq (fixed_walks n' g p' t).symm)
end

/-! ## Two families of tables -/
variable {a : (c : C) → Pt V (Y c)} {a' : (c : C) → Pt V' (Y c)} {Rel : β → β → Prop} {t : Tab Y}
theorem ends_bind {p : Prog C Y α} {f : α → Prog C Y β} {b} (n : NoDraw p) (e : Ends (p >>= f) b) : ∃ g, Ends (f (eval g p)) b := by
  obtain ⟨g, e⟩ := e
  rw [fixed_bind, fixed_eval g n, PMF.pure_bind] at e
  exact ⟨g, g, e⟩
theorem ends_serve {h : (x : Q) → σ → Prog C Y (R x × σ)} (Inv : σ → Prop) (n : ∀ x s, NoDraw (h x s))
    (keep : ∀ g x s, Inv s → Inv (eval g (h x s)).2) {p : Prog Q R α} {s r} (e : Ends (p.serve h s) r) (i : Inv s) : Inv r.2 := by
  induction p generalizing s with
  | ret b => obtain ⟨g, e⟩ := e; cases (PMF.mem_support_pure_iff ..).1 e; exact i
  | draw q k ih => obtain ⟨g, e⟩ := e; obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih b ⟨g, e⟩ i
  | ask x k ih => obtain ⟨g, e⟩ := ends_bind (n x s) e; exact ih _ e (keep g x s i)
theorem Det.swap {p : Prog C Y β} (d : Det a a' Rel p t) : Det a' a (fun b b' => Rel b' b) p t := by
  induction p generalizing t with
  | ret b => exact d
  | draw q k ih => exact fun b m => ih b (d b m)
  | ask c k ih => exact d.imp (fun d => ⟨fun c' o m => d.1 c' o m.symm, fun y o => ih y (d.2 y o)⟩) fun d b b' e e' => d b' b e' e
variable [∀ c, Nonempty (Y c)]
theorem det_settled {p : Prog C Y β} (h : ∀ b b', Ends p b → Ends p b' → Rel b b') : Det a a' Rel p t := by
  induction p generalizing t with
  | ret b => exact h b b ⟨fun _ => Classical.arbitrary _, (PMF.mem_support_pure_iff ..).2 rfl⟩ ⟨fun _ => Classical.arbitrary _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw q k ih =>
    have up {y b} (m : y ∈ q.support) (e : Ends (k y) b) : Ends (.draw q k) b := e.imp fun _ e => (PMF.mem_support_bind_iff ..).2 ⟨y, m, e⟩
    exact fun y m => ih y fun b b' e e' => h b b' (up m e) (up m e')
  | ask c k => exact .inr h
/-- Code with no draw whose calls lie in a set S, in which no two calls meet. -/
theorem det_bind {p : Prog C Y α} {f : α → Prog C Y β} (n : NoDraw p) (S : C → Prop)
    (apart : ∀ c c', S c → S c' → (a c').1 = (a c).1 ∨ (a' c').1 = (a' c).1 → c' = c) (old : ∀ c, t c ≠ none → S c)
    (h : ∀ g, (∀ c, ∀ y ∈ t c, y = g c) → (∀ c ∈ asked g p, S c) ∧ ∀ t' : Tab Y, (∀ c, t' c ≠ none → t c ≠ none ∨ c ∈ asked g p) →
      (∀ c, ∀ y ∈ t' c, y = g c) → Det a a' Rel (f (eval g p)) t') : Det a a' Rel (p >>= f) t := by
  have ext (t : Tab Y) : ∃ g : (c : C) → Y c, ∀ c, ∀ y ∈ t c, y = g c :=
    ⟨fun c => (t c).getD (Classical.arbitrary _), fun c y e => by simp [Option.mem_def.1 e]⟩
  induction p generalizing t with
  | ret b => obtain ⟨g, o⟩ := ext t; exact (h g o).2 t (fun _ => .inl) o
  | draw => exact n.elim
  | ask c k ih =>
    obtain ⟨g₀, o₀⟩ := ext t
    have mine : S c := (h g₀ o₀).1 c (List.mem_append_right _ List.mem_cons_self)
    refine .inl ⟨fun c' o => apart c c' mine (old c' o), fun y o => ih y (n y) (fun c' z => ?_) fun g e => ?_⟩
    · by_cases u : c' = c; exacts [u ▸ mine, old c' (by rwa [update_of_ne u] at z)]
    obtain rfl : y = g c := e c y (by simp)
    have := h g fun c' y z => by
      by_cases u : c' = c; exacts [by subst u; exact o y z, e c' y (by rwa [update_of_ne u])]
    refine ⟨fun c' m => this.1 c' (List.mem_append_left _ m), fun t' z => this.2 t' fun c' w => ?_⟩
    by_cases u : c' = c
    · exact .inr (List.mem_append_right _ (u ▸ List.mem_cons_self))
    · exact (z c' w).imp (by rw [update_of_ne u]; exact id) (List.mem_append_left _)
omit [∀ c, Nonempty (Y c)]
theorem fixed_of_lazy {ν : (z : Z) → PMF (V z)} {p : Prog Z V β} {T b} (m : b ∈ (lazy ν p T).support) :
    ∃ g : (z : Z) → V z, (∀ z, ∀ y ∈ T z, y = g z) ∧ b ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z y e => by simp [Option.mem_def.1 e], m⟩
  | draw q k ih =>
    obtain ⟨y, i, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih y m).imp fun g o => ⟨o.1, (PMF.mem_support_bind_iff ..).2 ⟨y, i, o.2⟩⟩
  | ask z k ih =>
    rcases e : T z with _ | y
    · rw [lazy_ask_none _ e] at m
      obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨g, o, m⟩ := ih y m
      obtain rfl : y = g z := o z y (by simp)
      refine ⟨g, fun z' y w => ?_, m⟩
      by_cases u : z' = z; exacts [by subst u; simp [e] at w, o z' y (by rwa [update_of_ne u])]
    · rw [lazy_ask_some _ e] at m
      obtain ⟨g, o, m⟩ := ih y m
      obtain rfl : y = g z := o z y e
      exact ⟨g, o, m⟩
theorem ends_lazy {ν : (z : Z) → PMF (V z)} {p : Prog C Y β} {T b} (m : b ∈ (lazy ν (p.via fun c => (a c).read) T).support) : Ends p b := by
  obtain ⟨g, -, m'⟩ := fixed_of_lazy m
  refine ⟨fun c => (a c).2 (g (a c).1), (?_ : fixed g _ = fixed _ p) ▸ m'⟩
  clear m m'
  induction p with
  | ret => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask c k ih => exact ih _
/-- The table T holds the values of the calls in t, and no others. -/
def Holds (a : (c : C) → Pt V (Y c)) (t : Tab Y) (T : Tab V) : Prop :=
  (∀ c y, t c = some y → (T (a c).1).map (a c).2 = some y) ∧ ∀ z, T z ≠ none → ∃ c, t c ≠ none ∧ (a c).1 = z
theorem Holds.blank {T c} (u : Holds a t T) (e : t c = none) (d : ∀ c', t c' ≠ none → (a c').1 = (a c).1 → c' = c) : T (a c).1 = none := by
  by_contra n
  obtain ⟨c', o, z⟩ := u.2 _ n
  exact o (d c' o z ▸ e)
theorem Holds.put {T c v y} (u : Holds a t T) (d : ∀ c', t c' ≠ none → (a c').1 = (a c).1 → c' = c) (e : (a c).2 v = y) :
    Holds a (update t c (some y)) (update T (a c).1 (some v)) := by
  refine ⟨fun c' y' z => ?_, fun z o => ?_⟩
  · by_cases w : c' = c
    · subst w; simpa [e] using z
    · rw [update_of_ne w] at z
      rw [update_of_ne fun o => w (d c' (by simp [z]) o)]; exact u.1 c' y' z
  · by_cases w : z = (a c).1
    · exact ⟨c, by simp, w.symm⟩
    · obtain ⟨c', o, z⟩ := u.2 z (by rwa [update_of_ne w] at o)
      exact ⟨c', by by_cases w : c' = c; exacts [by subst w; simp, by rwa [update_of_ne w]], z⟩
theorem twins : Twins := by
  intro C Z Z' β Y V V' ν ν' a a' Rel p law d
  suffices ∀ t T T', Det a a' Rel p t → Holds a t T → Holds a' t T' → Coupled Rel 1 0 (lazy ν (p.via fun c => (a c).read) T)
      (lazy ν' (p.via fun c => (a' c).read) T') from this _ _ _ d ⟨nofun, fun _ n => absurd rfl n⟩ ⟨nofun, fun _ n => absurd rfl n⟩
  clear d
  induction p with
  | ret b => exact fun _ _ _ d _ _ => .pure d
  | draw q k ih =>
    exact fun t T T' d u u' => coupled_bind (coupled_support (.refl q)) fun b _ e => e.1 ▸ ih b t T T' (d b e.2.1) u u'
  | ask c k ih =>
    rintro t T T' (⟨d, d'⟩ | d) u u'
    swap; · exact coupled_all fun b m b' m' => d b b' (ends_lazy m) (ends_lazy m')
    change Coupled _ _ _ (lazy ν (.ask (a c).1 fun v => (k ((a c).2 v)).via _) T) (lazy ν' (.ask (a' c).1 fun v => (k ((a' c).2 v)).via _) T')
    rcases e : t c with _ | y
    · rw [lazy_ask_none _ (u.blank e fun c' o z => d c' o (.inl z)), lazy_ask_none _ (u'.blank e fun c' o z => d c' o (.inr z))]
      refine coupled_bind (Coupled.of_map (Coupled.of_eq (law c))) fun v v' z => ?_
      rw [← z]
      exact ih _ _ _ _ (d' _ (by simp [e])) (u.put (fun c' o z => d c' o (.inl z)) rfl) (u'.put (fun c' o z => d c' o (.inr z)) z.symm)
    · obtain ⟨v, z, w⟩ := Option.map_eq_some_iff.1 (u.1 c y e); obtain ⟨v', z', w'⟩ := Option.map_eq_some_iff.1 (u'.1 c y e)
      have := d' y (by simp [e])
      rw [← e, update_eq_self] at this
      rw [lazy_ask_some _ z, lazy_ask_some _ z', w, w']
      exact ih y t T T' this u u'
end Graupel.Reshare.Moves.Named
