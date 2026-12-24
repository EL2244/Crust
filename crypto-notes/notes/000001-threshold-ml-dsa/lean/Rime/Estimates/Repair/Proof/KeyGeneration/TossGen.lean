import Common.Hops.Proof.Basic
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Rime.Estimates.Repair.Model.Protocol
import Rime.Proof.Tools.BoxSpec
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {Z Z' Z'' Q α β σ O D A Y : Type} {V : Z → Type} {V' : Z' → Type} {V'' : Z'' → Type} {R : Q → Type} {VO : O → Type}

def pr (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) : ℝ≥0∞ := lazy ν p (fun _ => none) true
def Keeps (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (r : (z : Z) → Prog Z' V' (V z)) : Prop :=
  ∀ p : Prog Z V Bool, pr ν' (p.via r) = pr ν p
theorem Keeps.comp {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {ν'' : (z : Z'') → PMF (V'' z)} {r r'}
    (h : Keeps ν ν' r) (h' : Keeps ν' ν'' r') : Keeps ν ν'' fun z => (r z).via r' := fun p => by
  rw [← via_via, h', h]
theorem keeps_of (tl : Tools) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (t : (z : Z) → (z' : Z') × (V' z' → V z))
    (inj : Injective fun z => (t z).1) (law : ∀ z, (ν' (t z).1).map (t z).2 = ν z) :
    Keeps ν ν' fun z => (t z).2 <$> call (t z).1 := fun p =>
  congrFun (congrArg _ (tl.tables.1 _ _ _ _ _ ν ν' (fun z => (t z).1) (fun z => (t z).2) p inj law)) true

def Uses (u : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Uses u (k b)
  | .ask z k => u z ∧ ∀ v, Uses u (k v)
variable {u : Z → Prop} {u' : Z' → Prop}
theorem uses_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Uses u p) (h' : ∀ a, Uses u (f a)) : Uses u (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem uses_map {p : Prog Z V α} (f : α → β) (h : Uses u p) : Uses u (f <$> p) := uses_bind h fun _ => trivial
theorem uses_call {z : Z} (h : u z) : Uses u (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem uses_mono {w : Z → Prop} {p : Prog Z V α} (h : Uses u p) (m : ∀ z, u z → w z) : Uses w p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨m z h.1, fun v => ih v (h.2 v)⟩
theorem uses_true (p : Prog Z V α) : Uses (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem uses_via {p : Prog Z V α} {r : (z : Z) → Prog Z' V' (V z)} (h : Uses u p) (h' : ∀ z, u z → Uses u' (r z)) :
    Uses u' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact uses_bind (h' z h.1) fun v => ih v (h.2 v)
theorem uses_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Uses u (f i)) : Uses u (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact uses_bind (h 0) fun _ => uses_bind (ih fun i => h _) fun _ => trivial
theorem via_congr {p : Prog Z V α} {r r' : (z : Z) → Prog Z' V' (V z)} (h : Uses u p) (e : ∀ z, u z → r z = r' z) :
    p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg₂ Prog.bind (e z h.1) (funext fun v => ih v (h.2 v))
theorem uses_play {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V β} (hh : ∀ x s, Uses u (h x s))
    (hl : ∀ a s, Uses u (l a s)) (p : Prog Q R α) (s : σ) : Uses u (p.serve h s >>= fun r => l r.1 r.2) := by
  refine uses_bind ?_ fun r => hl _ _
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b s
  | ask x k ih => exact uses_bind (hh x s) fun r => ih r.1 r.2
theorem leaves_via {P : α → Prop} {p : Prog Z V α} (r : (z : Z) → Prog Z' V' (V z)) (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (leaves_true _) fun v _ => ih v (h v)
theorem pr_fixed [∀ z, Countable (V' z)] (ν : (z : Z') → PMF (V' z)) {p : Prog Z V Bool} {r r' : (z : Z) → Prog Z' V' (V z)}
    (h : Uses u p) (e : ∀ g z, u z → fixed g (r z) = fixed g (r' z)) : pr ν (p.via r) = pr ν (p.via r') := by
  have k (g) : fixed g (p.via r) = fixed g (p.via r') := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
    | ask z k ih =>
      refine (fixed_bind ..).trans (.trans ?_ (fixed_bind ..).symm)
      rw [e g z h.1]; exact congrArg _ (funext fun v => ih v (h.2 v))
  have le (a b : Prog Z' V' Bool) (k : ∀ g, fixed g a = fixed g b) : pr ν a ≤ pr ν b := by
    simpa [lazy_pure, pr] using lazy_le ν a b (pure false) 1 0 fun g => by rw [k g, one_mul, add_zero]; exact le_self_add
  exact le_antisymm (le _ _ k) (le _ _ fun g => (k g).symm)

def put (z : Z) (v : V z) (z' : Z) : Prog Z V (V z') := if h : z = z' then pure (h ▸ v) else call z'
theorem lazy_put (ν : (z : Z) → PMF (V z)) (z : Z) (v : V z) (p : Prog Z V α) : ∀ T T' : Tab V, T z = some v →
    (∀ y, y ≠ z → T y = T' y) → lazy ν p T = lazy ν (p.via (put z v)) T' := by
  induction p with
  | ret a => intros; rfl
  | draw q k ih => exact fun T T' a b => congrArg _ (funext fun c => ih c T T' a b)
  | ask y k ih =>
    intro T T' a b
    by_cases h : z = y
    · subst h; rw [lazy_ask_some k a, ih v T T' a b]; simp only [Prog.via, put, dif_pos]; rfl
    · have e : (Prog.ask y k).via (put z v) = .ask y fun w => (k w).via (put z v) := by simp only [Prog.via, put, dif_neg h]; rfl
      rw [e]
      cases c : T y with
      | some w => rw [lazy_ask_some _ c, lazy_ask_some _ (b y (Ne.symm h) ▸ c), ih w T T' a b]
      | none =>
        rw [lazy_ask_none _ c, lazy_ask_none _ (b y (Ne.symm h) ▸ c)]
        refine congrArg _ (funext fun w => ih w _ _ (by rw [update_of_ne h, a]) fun y' n => ?_)
        by_cases e : y' = y
        · subst e; simp
        · rw [update_of_ne e, update_of_ne e, b y' n]
theorem pr_put (ν : (z : Z) → PMF (V z)) (z : Z) (p : Prog Z V Bool) :
    pr ν p = avg (ν z) fun v => pr ν (p.via (put z v)) := by
  rw [pr, ← fill (z := z) p rfl, bind_true]
  exact congrArg _ (funext fun v => congrFun (congrArg _ (lazy_put ν z v p _ _ (by simp) fun y n => update_of_ne n ..)) true)

abbrev Tagged (VO : O → Type) (D A Y : Type) : O ⊕ D × A → Type := Two VO fun _ => Y
def Steady : Prog (O ⊕ D × A) (Tagged VO D A Y) α → Option D → Prop
  | .ret _, _ => True
  | .draw _ k, o => ∀ b, Steady (k b) o
  | .ask (.inl _) k, o => ∀ v, Steady (k v) o
  | .ask (.inr c) k, o => (∀ d ∈ o, d = c.1) ∧ ∀ v, Steady (k v) (some c.1)
def At (d : Option D) : O ⊕ D × A → Prop | .inl _ => True | .inr c => d = some c.1
def erase : (z : O ⊕ D × A) → Prog (O ⊕ A) (Two VO fun _ => Y) (Tagged VO D A Y z)
  | .inl z => call (Sum.inl z) | .inr c => call (Sum.inr c.2)
theorem skip {z z' : Z} (T : Tab V) (v : Option (V z)) (h : z' ≠ z) : @update _ _ (fun _ _ => propDecidable _) T z v z' = T z' :=
  @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ h _ _
theorem lazy_erase (ν : (z : O) → PMF (VO z)) (μ : PMF Y) (p : Prog (O ⊕ D × A) (Tagged VO D A Y) α) :
    ∀ o (T : Tab (Tagged VO D A Y)) (T' : Tab (Two VO fun _ : A => Y)), Steady p o → (∀ z, T (.inl z) = T' (.inl z)) →
    (∀ d a, (∀ d' ∈ o, d' = d) → T (.inr (d, a)) = T' (.inr a)) →
    lazy (laws ν fun _ => μ) p T = lazy (laws ν fun _ => μ) (p.via erase) T' := by
  induction p with
  | ret a => intros; rfl
  | draw q k ih => exact fun o T T' s a b => congrArg _ (funext fun c => ih c o T T' (s c) a b)
  | ask y k ih =>
    intro o T T' s a b
    rcases y with z | ⟨d, x⟩
    · show _ = lazy _ (.ask (.inl z) fun w => (k w).via erase) T'
      cases c : T (.inl z) with
      | some w => rw [lazy_ask_some _ c, lazy_ask_some _ (a z ▸ c), ih w o T T' (s w) a b]
      | none =>
        rw [lazy_ask_none _ c, lazy_ask_none _ (a z ▸ c)]
        refine congrArg _ (funext fun w => ih w o _ _ (s w) (fun z' => ?_) fun d x h => ?_)
        · by_cases e : z' = z
          · subst e; simp
          · rw [skip _ _ (by simpa using e), skip _ _ (by simpa using e), a]
        · rw [skip _ _ (by simp), skip _ _ (by simp), b d x h]
    · show _ = lazy _ (.ask (.inr x) fun w => (k w).via erase) T'
      have b' : ∀ d' a', (∀ e ∈ some d, e = d') → T (.inr (d', a')) = T' (.inr a') := fun d' a' h =>
        b d' a' fun e he => (s.1 e he).trans (h d rfl)
      cases c : T (.inr (d, x)) with
      | some w => rw [lazy_ask_some _ c, lazy_ask_some _ (b d x s.1 ▸ c), ih w _ T T' (s.2 w) a b']
      | none =>
        rw [lazy_ask_none _ c, lazy_ask_none _ (b d x s.1 ▸ c)]
        refine congrArg _ (funext fun w => ih w _ _ _ (s.2 w) (fun z' => ?_) fun d' x' h => ?_)
        · rw [skip _ _ (by simp), skip _ _ (by simp), a]
        · obtain rfl := h d rfl
          by_cases e : x' = x
          · subst e; simp
          · rw [skip _ _ (by simpa using e), skip _ _ (by simpa using e), b' d x' h]
theorem pr_erase (ν : (z : O) → PMF (VO z)) (μ : PMF Y) {p : Prog (O ⊕ D × A) (Tagged VO D A Y) Bool} (h : Steady p none) :
    pr (laws ν fun _ => μ) (p.via erase) = pr (laws ν fun _ => μ) p :=
  congrFun (congrArg _ (lazy_erase ν μ p none _ _ h (fun _ => rfl) fun _ _ _ => rfl).symm) true
theorem steady_bind {P : α → Prop} {d : Option D} {p : Prog (O ⊕ D × A) (Tagged VO D A Y) α} {f : α → Prog _ _ β}
    (h : Uses (At d) p) (l : Leaves P p) (k : ∀ a o, P a → (∀ e ∈ o, d = some e) → Steady (f a) o) :
    ∀ o, (∀ e ∈ o, d = some e) → Steady (p >>= f) o := by
  induction p with
  | ret a => exact fun o => k a o l
  | draw q c ih => exact fun o m b => ih b (h b) (l b) o m
  | ask z c ih =>
    intro o m
    rcases z with z | z
    · exact fun v => ih v (h.2 v) (l v) o m
    · exact ⟨fun e he => Option.some.inj ((m e he).symm.trans h.1), fun v => ih v (h.2 v) (l v) _ fun e he => by
        obtain rfl := Option.some.inj he; exact h.1⟩
theorem steady_play (data : σ → Option D) (Inv : σ → Prop) {h : (x : Q) → σ → Prog (O ⊕ D × A) (Tagged VO D A Y) (R x × σ)}
    {l : α → σ → Prog _ (Tagged VO D A Y) β} (hh : ∀ x s, Uses (At (data s)) (h x s))
    (keep : ∀ x s, Leaves (fun r => Inv s → Inv r.2 ∧ ∀ e, data s = some e → data r.2 = some e) (h x s))
    (hl : ∀ a s, Uses (At (data s)) (l a s))
    (p : Prog Q R α) : ∀ s o, Inv s → (∀ e ∈ o, data s = some e) → Steady (p.serve h s >>= fun r => l r.1 r.2) o := by
  induction p with
  | ret a =>
    intro s o _ m
    have := steady_bind (f := pure) (hl a s) (leaves_true _) (fun _ _ _ _ => trivial) o m
    rwa [bind_pure] at this
  | draw q k ih => exact fun s o i m b => ih b s o i m
  | ask x k ih =>
    intro s o i m
    have := steady_bind (f := fun r => (k r.1).serve h r.2 >>= fun r => l r.1 r.2) (hh x s) (keep x s)
      (fun r o' a b => ih r.1 r.2 o' (a i).1 fun e he => (a i).2 e (b e he)) o m
    rwa [← LawfulMonad.bind_assoc] at this
end Rime.Estimates.Repair.Still.Keygen.Toss
