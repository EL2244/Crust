import Flurry.Proof.BaseStep
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Laws
/-! # Acts that do not read the kept secrets, and comparisons in the mean over those secrets -/
noncomputable section
open Common
namespace Flurry.Redraw
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q σ τ ι α β : Type} {R : Q → Type}

/-- A relation between distributions of states of the first game and states of the second, which each call keeps in the mean. -/
theorem worth_avg {h : Kernel R σ} {h' : Kernel R τ} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (e : τ → ι → σ)
    (Rel : PMF ι → τ → Prop) (last : ∀ a μ t, Rel μ t → mean μ (fun i => fin a (e t i)) ≤ fin' a t)
    (step : ∀ x μ t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel μ t →
      (∀ r μ' t', Rel μ' t' → mean μ' (fun i => F (r, e t' i)) ≤ F' (r, t')) →
      mean μ (fun i => mean (h x (e t i)) F) ≤ mean (h' x t) F')
    (p : Prog Q R α) : ∀ μ t, Rel μ t → mean μ (fun i => worth h fin p (e t i)) ≤ worth h' fin' p t := by
  induction p with
  | ret a => intro μ t r; simpa using last a μ t r
  | draw q k ih =>
    intro μ t r
    simp only [worth_draw]
    rw [mean_comm]
    exact mean_mono q fun b _ => ih b μ t r
  | ask x k ih => intro μ t r; simpa using step x μ t _ _ r fun y μ' t' r' => ih y μ' t' r'

/-- The state with other secrets. -/
def setx (K : Mid G) (f : ℕ → Pair) : Mid G := { K with x := f }
/-- The act neither reads nor writes the secrets. -/
def Blind (p : MidAct G α) : Prop := ∀ K f, p.run (setx K f) = (fun r => (r.1, setx r.2 f)) <$> p.run K
theorem Blind.pure (a : α) : Blind (G := G) (pure a) := fun _ _ => rfl
theorem Blind.need (o : Option α) : Blind (G := G) (need o) := fun _ _ => rfl
theorem Blind.test (c : Prop) : Blind (G := G) (test c) := fun _ _ => rfl
theorem Blind.up (p : Prog _ (Plain G) α) : Blind (up p) := fun _ _ => by simp only [up_run, Functor.map_map]
theorem Blind.modify (e : Mid G → Mid G) (h : ∀ K f, e (setx K f) = setx (e K) f) : Blind (modify e) := fun K f => by
  simp only [modify_run, h, map_pure]
theorem Blind.bind {p : MidAct G α} {k : α → MidAct G β} (hp : Blind p) (hk : ∀ a, Blind (k a)) : Blind (p >>= k) :=
  fun K f => by
    rw [act_run_bind, act_run_bind, hp, bind_map_left, _root_.map_bind]
    congr 1; funext r
    rcases r with ⟨_ | a, s⟩
    · rfl
    · exact hk a s f
theorem Blind.map {p : MidAct G α} (hp : Blind p) (e : α → β) : Blind (e <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem Blind.get {k : Mid G → MidAct G β} (e : ∀ K f, k (setx K f) = k K) (hk : ∀ K, Blind (k K)) : Blind (get >>= k) :=
  fun K f => by
    rw [act_run_bind, act_run_bind, get_run, get_run, pure_bind, pure_bind]
    exact (congrArg (fun p : MidAct G β => p.run (setx K f)) (e K f)).trans (hk K K f)
theorem Blind.ite (c : Prop) [Decidable c] {p p' : MidAct G α} (h : Blind p) (h' : Blind p') : Blind (if c then p else p') := by
  split_ifs <;> assumption
theorem Blind.each {n : ℕ} {p : Fin n → MidAct G α} (h : ∀ i, Blind (p i)) : Blind (each n p) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
/-- The same for programs that cannot refuse. -/
def Sure (p : StateT (Mid G) (Prog _ (Plain G)) α) : Prop := ∀ K f, p (setx K f) = (fun r => (r.1, setx r.2 f)) <$> p K
theorem Sure.pure (a : α) : Sure (G := G) (pure a) := fun _ _ => rfl
theorem Sure.bind {p : StateT (Mid G) (Prog _ (Plain G)) α} {k : α → StateT (Mid G) (Prog _ (Plain G)) β} (hp : Sure p)
    (hk : ∀ a, Sure (k a)) : Sure (p >>= k) := fun K f => by
  show p (setx K f) >>= (fun r => k r.1 r.2) = _ <$> (p K >>= fun r => k r.1 r.2)
  rw [hp, bind_map_left, _root_.map_bind]
  exact bind_congr fun r => hk r.1 r.2 f
theorem Sure.lift {p : StateT (Mid G) (Prog _ (Plain G)) α} (hp : Sure p) : Blind (G := G) (liftM p) := fun K f => by
  rw [lift_run, lift_run, hp, Functor.map_map, Functor.map_map]

/-- A property of a distribution of the left side's secrets and of the right side's secrets. -/
abbrev Cond := PMF (ℕ → Pair) → (ℕ → Pair) → Prop
/-- In the mean over the secrets, p from the state with these secrets is worth at most p' from the state. -/
def Cmp (g : (z : Bytes ⊕ Own G) → Plain G z) (Pre : Cond) (p p' : MidAct G α) (Post : Option α → Cond) : Prop :=
  ∀ μ K, Pre μ K.x → ∀ F F' : Option α × Mid G → ℝ≥0∞,
    (∀ a μ' K', Post a μ' K'.x → mean μ' (fun f => F (a, setx K' f)) ≤ F' (a, K')) →
    mean μ (fun f => mean (Common.fixed g (p.run (setx K f))) F) ≤ mean (Common.fixed g (p'.run K)) F'
variable {g : (z : Bytes ⊕ Own G) → Plain G z} {Pre : Cond}
theorem Cmp.blind {p : MidAct G α} (hp : Blind p) {Post : Option α → Cond} (h : ∀ a μ x, Pre μ x → Post a μ x) :
    Cmp g Pre p p Post := fun μ K hK F F' hF => by
  have e : p.run K = (fun r => (r.1, setx r.2 K.x)) <$> p.run K := hp K K.x
  simp only [hp K, fx_map, mean_map]
  rw [mean_comm, e, fx_map, mean_map, mean_map]
  exact mean_mono _ fun r _ => hF r.1 μ (setx r.2 K.x) (h _ _ _ hK)
theorem Cmp.bind {Mid' : Option α → Cond} {Post : Option β → Cond} {p p' : MidAct G α} {k k' : α → MidAct G β}
    (hp : Cmp g Pre p p' Mid') (hk : ∀ a, Cmp g (Mid' (some a)) (k a) (k' a) Post)
    (hn : ∀ μ x, Mid' none μ x → Post none μ x) : Cmp g Pre (p >>= k) (p' >>= k') Post := fun μ K hK F F' hF => by
  simp only [act_run_bind, fx_bind, mean_bind]
  refine hp μ K hK _ _ ?_
  rintro (_ | a) μ' K' hm
  · simpa using hF _ _ _ (hn _ _ hm)
  · exact hk a μ' K' hm F F' hF
/-- A blind act in front. -/
theorem Cmp.first {Post : Option β → Cond} {p : MidAct G α} {k k' : α → MidAct G β} (hp : Blind p)
    (hk : ∀ a, Cmp g Pre (k a) (k' a) Post) (hn : ∀ μ x, Pre μ x → Post none μ x) : Cmp g Pre (p >>= k) (p >>= k') Post :=
  .bind (Mid' := fun _ => Pre) (.blind hp fun _ _ _ h => h) hk hn
theorem Cmp.need {Post : Option β → Cond} (o : Option α) {k k' : α → MidAct G β}
    (hk : ∀ a, o = some a → Cmp g Pre (k a) (k' a) Post) (hn : o = none → ∀ μ x, Pre μ x → Post none μ x) :
    Cmp g Pre (need o >>= k) (need o >>= k') Post := fun μ K hK F F' hF => by
  cases o with
  | none => simpa [act_run_bind] using hF _ _ _ (hn rfl _ _ hK)
  | some a => simpa [act_run_bind] using hk a rfl μ K hK F F' hF
theorem Cmp.test {Post : Option β → Cond} (c : Prop) {k k' : Unit → MidAct G β} (hk : c → Cmp g Pre (k ()) (k' ()) Post)
    (hn : ∀ μ x, Pre μ x → Post none μ x) : Cmp g Pre (test c >>= k) (test c >>= k') Post :=
  .need _ (fun _ h => hk (by by_contra n; simp [n] at h)) fun _ => hn
theorem Cmp.pure {Post : Option α → Cond} (a : α) (h : ∀ μ x, Pre μ x → Post (some a) μ x) :
    Cmp g Pre (pure a) (pure a) Post := fun μ K hK F F' hF => by simpa using hF _ _ _ (h _ _ hK)

/-! ## Distributions of secrets that may be drawn anew -/
/-- The distribution does not change when the secret at n is drawn anew from l. -/
def Free (μ : PMF (ℕ → Pair)) (n : ℕ) (l : PMF Pair) : Prop := (μ.bind fun f => l.map (update f n)) = μ
theorem Free.mean {μ : PMF (ℕ → Pair)} {n : ℕ} {l : PMF Pair} (h : Free μ n l) (F : (ℕ → Pair) → ℝ≥0∞) :
    mean μ F = mean l fun y => mean (μ.map (update · n y)) F := by
  conv_lhs => rw [← h]
  simp only [mean_bind, mean_map]; exact mean_comm ..
theorem Free.put {μ : PMF (ℕ → Pair)} {n o : ℕ} {l : PMF Pair} (h : Free μ n l) (c : n ≠ o) (y : Pair) :
    Free (μ.map (update · o y)) n l := by
  unfold Free
  conv_rhs => rw [← h]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact congrArg _ (funext fun f => congrArg (PMF.map · l) (funext fun z => update_comm c.symm ..))
/-- The distribution with one more secret, drawn from l at o. -/
def more (μ : PMF (ℕ → Pair)) (o : ℕ) (l : PMF Pair) : PMF (ℕ → Pair) := l.bind fun y => μ.map (update · o y)
theorem Free.more {μ : PMF (ℕ → Pair)} {n o : ℕ} {l l' : PMF Pair} (h : Free μ n l) (c : n ≠ o) : Free (more μ o l') n l := by
  unfold Free Redraw.more
  rw [PMF.bind_bind]
  exact congrArg _ (funext fun y => h.put c y)
theorem free_more (μ : PMF (ℕ → Pair)) (o : ℕ) (l : PMF Pair) : Free (more μ o l) o l := by
  unfold Free more
  have e (f : ℕ → Pair) (y : Pair) : update (update f o y) o = update f o := funext fun z => update_idem ..
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, e, PMF.bind_const]
  exact PMF.bind_comm ..
end Flurry.Redraw
