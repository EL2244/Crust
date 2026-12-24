import Common.Hops.Proof.LawVal
import Common.Tools.Prog
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Hide
open Classical Function Common
open scoped ENNReal
variable {I Q Z Z' α α' β β' γ σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))

def Coup (p : Prog Z V α) (T : Tab V) (p' : Prog Z' V' α') (T' : Tab V') (P : α → Tab V → α' → Tab V' → Prop) : Prop :=
  ∀ (F : α × Tab V → ℝ≥0∞) (F' : α' × Tab V' → ℝ≥0∞), (∀ a U a' U', P a U a' U' → F (a, U) ≤ F' (a', U')) →
    avg (lazyT ν p T) F ≤ avg (lazyT ν' p' T') F'
variable {ν ν'} {T : Tab V} {T' : Tab V'} {P P' : α → Tab V → α' → Tab V' → Prop}
theorem Coup.ret {a : α} {a' : α'} (h : P a T a' T') : Coup ν ν' (.ret a) T (.ret a') T' P := fun F F' u => by
  rw [lazyT_ret, lazyT_ret, avg_pure, avg_pure]; exact u _ _ _ _ h
theorem Coup.mono {p p'} (h : Coup ν ν' p T p' T' P) (u : ∀ a U a' U', P a U a' U' → P' a U a' U') : Coup ν ν' p T p' T' P' :=
  fun F F' w => h F F' fun a U a' U' x => w _ _ _ _ (u _ _ _ _ x)
theorem Coup.bind {p p'} {f : α → Prog Z V β} {f' : α' → Prog Z' V' β'} {S : β → Tab V → β' → Tab V' → Prop}
    (h : Coup ν ν' p T p' T' P) (u : ∀ a U a' U', P a U a' U' → Coup ν ν' (f a) U (f' a') U' S) :
    Coup ν ν' (p >>= f) T (p' >>= f') T' S := fun F F' w => by
  rw [lazyT_bind, lazyT_bind]
  exact (avg_bind ..).trans_le ((h _ _ fun a U a' U' x => u a U a' U' x F F' w).trans_eq (avg_bind ..).symm)
theorem Coup.map {p p'} {f : α → β} {f' : α' → β'} {S : β → Tab V → β' → Tab V' → Prop}
    (h : Coup ν ν' p T p' T' fun a U a' U' => S (f a) U (f' a') U') : Coup ν ν' (f <$> p) T (f' <$> p') T' S :=
  h.bind fun _ _ _ _ x => .ret x
theorem Coup.draw {q : PMF γ} {k : γ → Prog Z V α} {k' : γ → Prog Z' V' α'} (h : ∀ b, Coup ν ν' (k b) T (k' b) T' P) :
    Coup ν ν' (.draw q k) T (.draw q k') T' P := fun F F' w => by
  rw [lazyT_draw, lazyT_draw]
  exact (avg_bind ..).trans_le ((avg_le_avg fun b _ => h b F F' w).trans_eq (avg_bind ..).symm)
theorem Coup.cell {z : Z} {z' : Z'} (φ : V z → V' z') (law : (ν z).map φ = ν' z') (same : T' z' = (T z).map φ)
    {k : V z → Prog Z V α} {k' : V' z' → Prog Z' V' α'} (old : ∀ v, T z = some v → Coup ν ν' (k v) T (k' (φ v)) T' P)
    (new : T z = none → ∀ v, Coup ν ν' (k v) (update T z (some v)) (k' (φ v)) (update T' z' (some (φ v))) P) :
    Coup ν ν' (.ask z k) T (.ask z' k') T' P := fun F F' w => by
  cases h : T z with
  | some v => rw [lazyT_ask_some k h, lazyT_ask_some k' (same.trans (by rw [h]; rfl))]; exact old v h F F' w
  | none =>
    rw [lazyT_ask_none k h, lazyT_ask_none k' (same.trans (by rw [h]; rfl)), ← law, PMF.bind_map]
    exact (avg_bind ..).trans_le ((avg_le_avg fun v _ => new h v F F' w).trans_eq (avg_bind ..).symm)
theorem Coup.drawCell {z' : Z'} (h : T' z' = none) {k : V' z' → Prog Z V α} {k' : V' z' → Prog Z' V' α'}
    (new : ∀ v, Coup ν ν' (k v) T (k' v) (update T' z' (some v)) P) : Coup ν ν' (.draw (ν' z') k) T (.ask z' k') T' P :=
  fun F F' w => by
  rw [lazyT_draw, lazyT_ask_none k' h]
  exact (avg_bind ..).trans_le ((avg_le_avg fun v _ => new v F F' w).trans_eq (avg_bind ..).symm)
theorem Coup.cellDraw {z : Z} (h : T z = none) {k : V z → Prog Z V α} {k' : V z → Prog Z' V' α'}
    (new : ∀ v, Coup ν ν' (k v) (update T z (some v)) (k' v) T' P) : Coup ν ν' (.ask z k) T (.draw (ν z) k') T' P :=
  fun F F' w => by
  rw [lazyT_draw, lazyT_ask_none k h]
  exact (avg_bind ..).trans_le ((avg_le_avg fun v _ => new v F F' w).trans_eq (avg_bind ..).symm)
theorem Coup.heldRight {p : Prog Z V α} {z' : Z'} {v : V' z'} (h : T' z' = some v) {k' : V' z' → Prog Z' V' α'}
    (u : Coup ν ν' p T (k' v) T' P) : Coup ν ν' p T (.ask z' k') T' P := fun F F' w => by
  rw [lazyT_ask_some k' h]; exact u F F' w
theorem Coup.right {p : Prog Z V α} {p' q' : Prog Z' V' α'} (e : lazyT ν' p' T' = lazyT ν' q' T') (u : Coup ν ν' p T q' T' P) :
    Coup ν ν' p T p' T' P := fun F F' w => e ▸ u F F' w
theorem lazyT_each {n : ℕ} (q : PMF α) (T : Tab V) :
    lazyT ν (each n fun _ => (sample q : Prog Z V α)) T = (each n fun _ => q).map (·, T) := by
  induction n with
  | zero => exact (PMF.pure_map (·, T) Fin.elim0).symm
  | succ n ih =>
    show lazyT ν (.draw q fun a => each n (fun _ => sample q) >>= fun v => pure (Fin.cons (α := fun _ => α) a v)) T = _
    rw [lazyT_draw]; simp only [lazyT_bind, ih, PMF.bind_map, lazyT_pure]
    show _ = PMF.map _ (q.bind fun a => (each n fun _ => q).bind fun v => PMF.pure (Fin.cons (α := fun _ => α) a v))
    simp only [PMF.map_bind, PMF.pure_map]; rfl
theorem on_le_count {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool} (o : Q → Bool) (N : ℕ)
    (Rel : ℕ → σ → Tab V → τ → Tab V' → Prop)
    (first : Coup ν ν' f (fun _ => none) f' (fun _ => none) fun y U y' U' => y.1 = y'.1 ∧ Rel N y.2 U y'.2 U')
    (step : ∀ x m s U t U', Rel (m + (!o x).toNat) s U t U' →
      Coup ν ν' (h x s) U (h' x t) U' fun y U y' U' => y.1 = y'.1 ∧ Rel m y.2 U y'.2 U')
    (last : ∀ a m s U t U', Rel m s U t U' → lazy ν (l a s) U true ≤ lazy ν' (l' a t) U' true)
    {A : I → Prog Q R α} (hN : Sends o A N) : (Game.on ν f h l).chance A ≤ (Game.on ν' f' h' l').chance A := by
  have run (p : Prog Q R α) : ∀ m s U t U', Law.Calls (!o ·) p m → Rel m s U t U' →
      lazy ν (p.serve h s >>= fun r => l r.1 r.2) U true ≤ lazy ν' (p.serve h' t >>= fun r => l' r.1 r.2) U' true := by
    induction p with
    | ret a => exact fun m s U t U' _ r => last a m s U t U' r
    | draw q k ih =>
      intro m s U t U' c r
      exact (bind_true _ _).trans_le ((avg_le_avg fun b hb => ih b m s U t U' (c b hb) r).trans_eq (bind_true _ _).symm)
    | ask x k ih =>
      intro m s U t U' c r
      refine (congrArg (fun t => lazy ν t U true) (Law.bind_assoc (h x s) _ _)).trans_le ?_
      refine le_of_le_of_eq ?_ (congrArg (fun t => lazy ν' t U' true) (Law.bind_assoc (h' x t) _ _)).symm
      refine (congrArg (· true) (lazy_bind (h x s) _ U)).trans_le ((bind_true _ _).trans_le ?_)
      refine le_of_le_of_eq ?_ ((congrArg (· true) (lazy_bind (h' x t) _ U')).trans (bind_true _ _)).symm
      refine step x (m - (!o x).toNat) s U t U' (by rwa [Nat.sub_add_cancel c.1]) _ _ ?_
      rintro ⟨y, s₁⟩ U₁ ⟨y', t₁⟩ U₁' ⟨rfl, r₁⟩
      exact ih y _ s₁ U₁ t₁ U₁' (c.2 y) r₁
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [play, play, lazy_bind, lazy_bind, bind_true, bind_true]
  refine first _ _ ?_
  rintro ⟨i, s⟩ U ⟨i', t⟩ U' ⟨rfl, r⟩
  exact run (A i) N s U t U' (hN i) r
end MoulinMajority.Linking.Hide
