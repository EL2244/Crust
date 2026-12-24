import Common.Hops.Main
import Common.Tools.Mean
import Common.Tools.Prog
import Ogive.Proof.Shared.ApprovalsBase
import Ogive.Proof.Shared.EvalBase
/-! # Tools: lost states, sums of verdicts, a host under a game, couplings both ways, and cells that are new or not read -/
noncomputable section
namespace Ogive.Adaptive
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {I Q Q' Z α β γ σ τ κ ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem eval_of_leaves {P : α → Prop} {p : Prog Z V α} (g : (z : Z) → V z) (h : Leaves P p) : P (eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem avg_fixed_eval {p : Prog Z V α} (h : NoDraw p) (g : (z : Z) → V z) (F : α → ℝ≥0∞) : avg (fixed g p) F = F (eval g p) := by
  rw [fixed_eval g h]; exact mean_pure _ _
theorem avg_fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= k)) F = avg (fixed g p) fun a => avg (fixed g (k a)) F := by rw [fixed_bind]; exact mean_bind ..
theorem avg_fixed_map (g : (z : Z) → V z) (p : Prog Z V α) (k : α → β) (F : β → ℝ≥0∞) :
    avg (fixed g (k <$> p)) F = avg (fixed g p) fun a => F (k a) := by rw [fixed_map]; exact mean_map ..
theorem avg_fixed_pure (g : (z : Z) → V z) (a : α) (F : α → ℝ≥0∞) : avg (fixed g (pure a : Prog Z V α)) F = F a := mean_pure _ _
theorem avg_fixed_sample (g : (z : Z) → V z) (p : PMF α) (F : α → ℝ≥0∞) : avg (fixed g (sample p : Prog Z V α)) F = avg p F :=
  congrArg (avg · F) (PMF.bind_pure p)

/-! ## Lost states -/
theorem val_le_lost {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (lost : σ → Prop) (stay : ∀ x s, lost s → ∀ r ∈ (h x s).support, lost r.2) (zero : ∀ a s, lost s → fin a s = 0)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s', lost s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have nil (p : Prog Q R α) : ∀ s, lost s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (zero a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih => exact fun s t r => by rw [val_ask, val_ask]; exact step x s t _ _ r (fun _ _ b => nil _ _ b) fun y s' t' => ih y s' t'
/-- A simulation at each fixed table, up to states from which the left game is lost. -/
theorem on_le_lost [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (Rel : ((z : Z) → V z) → σ → τ → Prop) (lost : σ → Prop) (stay : ∀ x s, lost s → Leaves (fun r => lost r.2) (h x s))
    (zero : ∀ g a s, lost s → fixed g (l a s) true = 0)
    (first : ∀ g F F', (∀ i s t, Rel g s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g x s t F F', Rel g s t → (∀ r s', lost s' → F (r, s') = 0) → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g a s t, Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r => val_le_lost (Rel g) lost (fun x s b => mem_fixed_of_leaves g (stay x s b)) (zero g) (last g) (step g)
      (A i) s t r).trans le_self_add
  simpa [lazy_pure] using this

/-! ## Sums of verdicts -/
theorem on_le_sum [Fintype ι] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β)
    (E : β → Bool) (E' : ι → β → Bool) (e : ∀ b, E b → ∃ u, E' u b) (A : I → Prog Q R α) :
    (Game.on ν f h fun a s => E <$> l a s).chance A ≤ ∑ u, (Game.on ν f h fun a s => E' u <$> l a s).chance A := by
  simp only [chance_on, play_map, lazy_map, map_true]
  have top (E : β → Bool) : avg (lazy ν (play f h l A) fun _ => none) (fun b => indB (E b)) ≠ ⊤ :=
    mean_ne_top _ fun b => by unfold indB; split_ifs <;> simp
  rw [← ENNReal.toReal_sum fun u _ => top _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun u _ => top _) ((avg_le_avg fun b _ => ?_).trans_eq (mean_sum ..))
  by_cases c : E b
  · obtain ⟨u, hu⟩ := e b c
    exact le_trans (by simp [indB, c, hu]) (single_le_sum (f := fun u => indB (E' u b)) (fun _ _ => zero_le) (mem_univ u))
  · simp [indB, c]

/-! ## A host between the adversary and a game -/
theorem serve_both (h : (x : Q') → σ → Prog Z V (R' x × σ)) (k : γ → (x : Q) → κ → Prog Q' R' (R x × κ)) (c : γ) (p : Prog Q R α) (s : κ) (t : σ) :
    (p.serve (k c) s).serve h t = (fun r => ((r.1, r.2.2.1), r.2.2.2)) <$>
      p.serve (fun x (w : γ × κ × σ) => (fun r => (r.1.1, w.1, r.1.2, r.2)) <$> (k w.1 x w.2.1).serve h w.2.2) (c, s, t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q j ih => exact congrArg _ (funext fun b => ih b s t)
  | ask x j ih =>
    simp only [Prog.serve, ← Prog.bind_eq, serve_seq, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih _ _ _)
theorem on_serve (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q') → σ → Prog Z V (R' x × σ)) (l : α → σ → Prog Z V Bool)
    (q : PMF γ) (k : I × γ → (x : Q) → κ → Prog Q' R' (R x × κ)) (s : κ) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance (fun a => sample q >>= fun x => Prod.fst <$> (A a).serve (k (a, x)) s) =
    (Game.on ν (f >>= fun y => sample q >>= fun x => pure (y.1, (y.1, x), s, y.2))
      (fun x (w : (I × γ) × κ × σ) => (fun r => (r.1.1, w.1, r.1.2, r.2)) <$> (k w.1 x w.2.1).serve h w.2.2) fun o w => l o w.2.2).chance A := by
  rw [chance_on, chance_on]
  congr 3
  simp only [play, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_seq, serve_map, serve_sample, serve_both, bind_map_left]

/-! ## Couplings both ways -/
/-- A joint draw whose two parts meet the relation. -/
def Both (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop :=
  (∀ F F' : _ → ℝ≥0∞, (∀ a b, Rel a b → F a ≤ F' b) → avg p F ≤ avg q F') ∧ ∀ F F' : _ → ℝ≥0∞, (∀ a b, Rel a b → F' b ≤ F a) → avg q F' ≤ avg p F
section
variable {Z' δ : Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {Rel : α → β → Prop} {p : Prog Z V α} {q : Prog Z' V' β}
theorem Both.evals (hp : NoDraw p) (hq : NoDraw q) (h : Rel (eval g p) (eval g' q)) : Both Rel (fixed g p) (fixed g' q) :=
  ⟨fun F F' e => by rw [avg_fixed_eval hp, avg_fixed_eval hq]; exact e _ _ h, fun F F' e => by rw [avg_fixed_eval hp, avg_fixed_eval hq]; exact e _ _ h⟩
theorem Both.pure {a : α} {b : β} (h : Rel a b) : Both Rel (fixed g (pure a)) (fixed g' (pure b)) := Both.evals trivial trivial h
theorem Both.draw (w : PMF γ) {p : γ → Prog Z V α} {q : γ → Prog Z' V' β}
    (h : ∀ c, Both Rel (fixed g (p c)) (fixed g' (q c))) : Both Rel (fixed g (sample w >>= p)) (fixed g' (sample w >>= q)) := by
  constructor <;> intro F F' e <;> simp only [avg_fixed_bind, avg_fixed_sample]
  exacts [avg_le_avg fun c _ => (h c).1 F F' e, avg_le_avg fun c _ => (h c).2 F F' e]
theorem Both.skip (w : PMF γ) {q : γ → Prog Z' V' β} (h : ∀ c, Both Rel (fixed g p) (fixed g' (q c))) : Both Rel (fixed g p) (fixed g' (sample w >>= q)) := by
  constructor <;> intro F F' e <;> simp only [avg_fixed_bind, avg_fixed_sample]
  exacts [(avg_const w _).symm.trans_le (avg_le_avg fun c _ => (h c).1 F F' e), (avg_le_avg fun c _ => (h c).2 F F' e).trans_eq (avg_const w _)]
theorem Both.map {Rel' : γ → δ → Prop} {k : α → γ} {k' : β → δ} (h : Both Rel (fixed g p) (fixed g' q)) (i : ∀ a b, Rel a b → Rel' (k a) (k' b)) :
    Both Rel' (fixed g (k <$> p)) (fixed g' (k' <$> q)) := by
  constructor <;> intro F F' e <;> simp only [avg_fixed_map]
  exacts [h.1 _ _ fun a b r => e _ _ (i a b r), h.2 _ _ fun a b r => e _ _ (i a b r)]
theorem Both.left {p₀ : Prog Z V γ} {k : γ → Prog Z V α} (n : NoDraw p₀) (h : Both Rel (fixed g (k (eval g p₀))) (fixed g' q)) :
    Both Rel (fixed g (p₀ >>= k)) (fixed g' q) := by rwa [fixed_bind, fixed_eval g n, PMF.pure_bind]
end
/-- The form that a simulation with lost states asks for. -/
theorem Both.below {Rel : σ → τ → Prop} {lost : σ → Prop} {p : PMF (α × σ)} {q : PMF (α × τ)}
    (h : Both (fun a b => lost a.2 ∨ a.1 = b.1 ∧ Rel a.2 b.2) p q) (F : α × σ → ℝ≥0∞) (F' : α × τ → ℝ≥0∞) (z : ∀ r s, lost s → F (r, s) = 0)
    (e : ∀ r s t, Rel s t → F (r, s) ≤ F' (r, t)) : avg p F ≤ avg q F' := h.1 F F' fun a b r => by
  rcases r with r | ⟨r, r'⟩
  · exact (z _ _ r).trans_le zero_le
  · exact (e a.1 a.2 b.2 r').trans_eq (by rw [r])
theorem Both.mono {Rel Rel' : α → β → Prop} {p : PMF α} {q : PMF β} (h : Both Rel p q) (i : ∀ a b, Rel a b → Rel' a b) : Both Rel' p q :=
  ⟨fun F F' e => h.1 F F' fun a b r => e a b (i a b r), fun F F' e => h.2 F F' fun a b r => e a b (i a b r)⟩

/-! ## Cells -/
section Cells
variable {ν : (z : Z) → PMF (V z)} {K K' : Set Z}
/-- The program calls no point of K. -/
def Avoids (K : Set Z) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids K (k b)
  | .ask z k => z ∉ K ∧ ∀ v, Avoids K (k v)
theorem Avoids.bind {p : Prog Z V α} {k : α → Prog Z V β} (h : Avoids K p) (h' : ∀ a, Avoids K (k a)) : Avoids K (p >>= k) := by
  show Avoids K (p.bind k)
  induction p with
  | ret a => exact h' a
  | draw q j ih => exact fun b => ih b (h b)
  | ask z j ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Avoids.map {p : Prog Z V α} (k : α → β) (h : Avoids K p) : Avoids K (k <$> p) := h.bind fun _ => trivial
theorem Avoids.via {W : Q → Type} {r : (x : Q) → Prog Z V (W x)} (h : ∀ x, Avoids K (r x)) (p : Prog Q W α) : Avoids K (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q j ih => exact ih
  | ask z j ih => exact Avoids.bind (h z) ih
theorem Avoids.route {Z' : Type} {V' : Z' → Type} {K₀ : Set Z'} {r : (x : Z') → Prog Z V (V' x)} (h : ∀ x ∉ K₀, Avoids K (r x))
    {p : Prog Z' V' α} (hp : Avoids K₀ p) : Avoids K (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q j ih => exact fun b => ih b (hp b)
  | ask z j ih => exact Avoids.bind (h z hp.1) fun v => ih v (hp.2 v)
/-- The table T₁ off K, and T on K. -/
def patch (K : Set Z) (T T₁ : Tab V) : Tab V := fun z => if z ∈ K then T z else T₁ z
theorem Avoids.law {p : Prog Z V α} (h : Avoids K p) (T T' : Tab V) : lazyT ν p (patch K T' T) = (lazyT ν p T).map fun r => (r.1, patch K T' r.2) := by
  induction p generalizing T with
  | ret a => rw [lazyT_ret, lazyT_ret, PMF.pure_map]
  | draw q j ih => rw [lazyT_draw, lazyT_draw, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b) T)
  | ask z j ih =>
    have e : patch K T' T z = T z := if_neg h.1
    cases hT : T z with
    | some v => rw [lazyT_ask_some _ hT, lazyT_ask_some _ (e.trans hT)]; exact ih v (h.2 v) T
    | none =>
      rw [lazyT_ask_none _ hT, lazyT_ask_none _ (e.trans hT), PMF.map_bind]
      refine congrArg _ (funext fun v => Eq.trans ?_ (ih v (h.2 v) _))
      congr 1; funext y
      by_cases c : y = z
      · subst c; simp [patch, h.1]
      · simp [patch, update_of_ne c]
/-- On a table that lacks the points of K, the program has the law q and writes in K alone. -/
def Reads (ν : (z : Z) → PMF (V z)) (K : Set Z) (p : Prog Z V α) (q : PMF α) : Prop :=
  ∀ T, (∀ z ∈ K, T z = none) → (lazyT ν p T).map Prod.fst = q ∧ ∀ r ∈ (lazyT ν p T).support, ∀ z ∉ K, r.2 z = T z
theorem Reads.pure (a : α) : Reads ν K (pure a : Prog Z V α) (.pure a) := fun T _ =>
  ⟨PMF.pure_map .., fun r hr z _ => by rw [lazyT_pure, PMF.mem_support_pure_iff] at hr; rw [hr]⟩
theorem Reads.call (z : Z) : Reads ν {z} (call z) (ν z) := fun T hT => by
  have e : lazyT ν (Common.call z) T = (ν z).map fun v => (v, update T z (some v)) := lazyT_ask_none _ (hT z rfl)
  rw [e, PMF.map_comp]
  refine ⟨PMF.map_id _, fun r hr y hy => ?_⟩
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact update_of_ne hy ..
theorem Reads.mono {p : Prog Z V α} {q : PMF α} (h : Reads ν K p q) (i : K ⊆ K') : Reads ν K' p q := fun T hT =>
  ⟨(h T fun z hz => hT z (i hz)).1, fun r hr z hz => (h T fun z hz => hT z (i hz)).2 r hr z fun c => hz (i c)⟩
theorem Reads.bind {p : Prog Z V α} {q : PMF α} {k : α → Prog Z V β} {q' : α → PMF β} (h : Reads ν K p q) (h' : ∀ a, Reads ν K' (k a) (q' a))
    (d : Disjoint K K') : Reads ν (K ∪ K') (p >>= k) (q.bind q') := fun T hT => by
  have h₁ := h T fun z hz => hT z (.inl hz)
  have new (r) (hr : r ∈ (lazyT ν p T).support) : ∀ z ∈ K', r.2 z = none := fun z hz =>
    (h₁.2 r hr z fun c => Set.disjoint_left.1 d c hz).trans (hT z (.inr hz))
  rw [lazyT_bind]
  constructor
  · rw [PMF.map_bind, ← h₁.1, PMF.bind_map]
    exact bind_congr_on fun r hr => (h' r.1 r.2 (new r hr)).1
  · intro r hr z hz
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ((h' y.1 y.2 (new y hy)).2 r hr z fun c => hz (.inr c)).trans (h₁.2 y hy z fun c => hz (.inl c))
theorem Reads.each {n : ℕ} {Ks : Fin n → Set Z} {p : Fin n → Prog Z V α} {q : Fin n → PMF α} (h : ∀ i, Reads ν (Ks i) (p i) (q i))
    (d : Pairwise (Disjoint on Ks)) : Reads ν (⋃ i, Ks i) (each n p) (each n q) := by
  induction n with
  | zero => exact Reads.pure _
  | succ n ih =>
    have := (h 0).bind (k := fun a => Common.each n (fun i => p i.succ) >>= fun v => Pure.pure (Fin.cons a v : Fin (n + 1) → α))
      (fun a => (ih (fun i => h i.succ) fun i j c => d (by simpa using c)).bind (K' := ∅) (fun v => Reads.pure _) (by simp))
      (by simpa using fun i : Fin n => d (Fin.succ_ne_zero i).symm)
    refine this.mono ?_
    rintro z (hz | hz | hz)
    · exact Set.mem_iUnion.2 ⟨0, hz⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz; exact Set.mem_iUnion.2 ⟨_, hi⟩
    · exact hz.elim
end Cells
end Ogive.Adaptive
