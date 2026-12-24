import Sylvanite.Proof.Math.Quantum.KRel
import Sylvanite.Proof.Math.Quantum.VeilDefs
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.AlgDefs
/-! A run that stops at a chosen call, as a handler whose state keeps the result. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {B B' X Y σ τ S S' S₂ S₂' α β : Type} [Fintype B] [Fintype B'] {RX : X → Type} {RY : Y → Type}

theorem stopAt_bind_congr (w : X → ℕ) (p : Comp X RX α) {γ} {k : α → Comp X RX β}
    {k' : α → Comp X RX γ} (h : ∀ a n, stopAt w (k a) n = stopAt w (k' a) n) (n) :
    stopAt w (p >>= k) n = stopAt w (p >>= k') n := by
  induction p generalizing n with
  | pure a => exact h a n
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun b => ih b n)
  | query x c ih =>
    show stopAt w (.query x fun r => c r >>= k) n = stopAt w (.query x fun r => c r >>= k') n
    cases n <;> simp only [stopAt, ih]

def ind (b : Bool) : ℝ≥0∞ := if b then 1 else 0

/-- The program keeps the weight. -/
def Keeps (m : KProg B α) : Prop :=
  ∀ c F ψ, (∀ a φ, F a φ = c * nsq φ) → wp m F ψ = c * nsq ψ

theorem Keeps.pure (a : α) : Keeps (Pure.pure a : KProg B α) := fun _ _ ψ h => h a ψ
theorem Keeps.act {n} {K : Fin n → Lin B} (h : ∀ ψ, ∑ j, nsq (K j ψ) = nsq ψ) :
    Keeps (.query ⟨n, K⟩ .pure : KProg B (Fin n)) := fun c F ψ hF => by
  show ∑ j, F j (K j ψ) = _
  simp only [hF, ← Finset.mul_sum, h]

section
variable (done : S → Option Bool)

/-- On states that hold a result, `F` is the weight of that result. -/
def Settled (F : α × S → Vec B → ℝ≥0∞) : Prop :=
  ∀ a s b φ, done s = some b → F (a, s) φ = ind b * nsq φ

def Absorbs (h : ∀ x, S → KProg B (RX x × S)) : Prop :=
  ∀ x s b F φ, done s = some b → Settled done F → wp (h x s) F φ = ind b * nsq φ

variable {done}
theorem Absorbs.sim {h : ∀ x, S → KProg B (RX x × S)} (hh : Absorbs done h) {F}
    (hF : Settled done F) (c : Comp X RX α) : Settled (α := Unit) done
      fun o => wp (c.sim h o.2) F := by
  intro _ s b φ e
  induction c generalizing s φ b with
  | pure a => exact hF a s b φ e
  | sample p k ih =>
    show ∑' j, p j * wp ((k j).sim h s) F φ = _
    simp only [ih _ _ _ _ e, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  | query x k ih =>
    dsimp only
    erw [sim_query, wp_bind]
    exact hh x s b _ φ e fun a t b φ e => ih a t b φ e

variable (e : Vec B → Vec B') (done) (done' : S' → Option Bool) (I : S → S' → Prop)
/-- `KRel` for continuations that are settled. -/
def XRel (m : KProg B (α × S)) (m' : KProg B' (α × S')) : Prop :=
  ∀ F F', Settled done F → Settled done' F' →
    (∀ a s s' φ, I s s' → F (a, s) φ = F' (a, s') (e φ)) → ∀ ψ, wp m F ψ = wp m' F' (e ψ)

variable {e done done' I} {m : KProg B (α × S)} {m' : KProg B' (α × S')}
theorem KRel.xrel (h : KRel e (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) m m') :
    XRel done e done' I m m' := fun F F' _ _ hF =>
  h F F' (by rintro ⟨a, s⟩ ⟨_, s'⟩ φ ⟨rfl, h⟩; exact hF a s s' φ h)

theorem XRel.sim {h : ∀ x, S → KProg B (RX x × S)} {h' : ∀ x, S' → KProg B' (RX x × S')}
    (a : Absorbs done h) (a' : Absorbs done' h')
    (step : ∀ x s s', I s s' → XRel done e done' I (h x s) (h' x s')) (c : Comp X RX α) {s s'}
    (hs : I s s') : XRel done e done' I (c.sim h s) (c.sim h' s') := by
  intro F F' g g' hF ψ
  induction c generalizing s s' ψ with
  | pure x => exact hF x s s' ψ hs
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b hs ψ)
  | query x k ih =>
    erw [sim_query, sim_query, wp_bind, wp_bind]
    exact step x s s' hs _ _ (fun r t b φ e => a.sim g (k r) () t b φ e)
      (fun r t b φ e => a'.sim g' (k r) () t b φ e) (fun r t t' φ e => ih r e φ) ψ
end

variable (w : X → ℕ) (h : ∀ x, σ → KProg B (RX x × σ)) (fin : X → σ → KProg B Bool)
  (idle : ∀ x, KProg B (RX x))

/-- Runs `h`, and `fin` at the counted call where the counter is zero. After that it only keeps the weight. -/
def halt (x : X) : (ℕ × σ) ⊕ Bool → KProg B (RX x × ((ℕ × σ) ⊕ Bool))
  | .inr b => (·, .inr b) <$> idle x
  | .inl (n, s) => if w x = 0 then (fun o => (o.1, .inl (n, o.2))) <$> h x s else
    match n with
    | 0 => fin x s >>= fun b => (·, .inr b) <$> idle x
    | n + 1 => (fun o => (o.1, .inl (n, o.2))) <$> h x s

/-- The weight of the runs that have stopped with `true`. -/
noncomputable def won (done : S → Option Bool) : α × S → Vec B → ℝ≥0∞ :=
  fun o φ => (done o.2).elim 0 ind * nsq φ

theorem settled_won (done : S → Option Bool) : Settled done (won (α := α) (B := B) done) :=
  fun _ _ _ _ e => by simp only [won, e, Option.elim]

variable {idle} (hi : ∀ x, Keeps (idle x))
include hi

theorem absorbs_halt : Absorbs Sum.getRight? (halt w h fin idle) := by
  rintro x (_ | b) _ F φ ⟨⟩ hF
  rw [halt, wp_map]
  exact hi x _ _ φ fun a φ => hF a _ _ φ rfl

theorem wp_halt_stop {x} (hx : w x ≠ 0) (s) {F} (hF : Settled Sum.getRight? F) (ψ) :
    wp (halt w h fin idle x (.inl (0, s))) F ψ = wp (fin x s) (out ind) ψ := by
  rw [halt, if_neg hx, wp_bind]
  refine congrArg (wp _ · ψ) (funext fun b => funext fun φ => ?_)
  rw [wp_map]
  exact hi x _ _ φ fun a φ => hF a _ _ φ rfl

theorem wp_stopAt (c : Comp X RX α) (n s ψ) :
    wp ((stopAt w c n).sim h s >>= fun o => o.1.elim (pure false) (fin · o.2)) (out ind) ψ =
      wp (c.sim (halt w h fin idle) (.inl (n, s))) (won Sum.getRight?) ψ := by
  induction c generalizing n s ψ with
  | pure a => simp [stopAt, won, out, ind, wp]
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b n s ψ)
  | query x k ih =>
    erw [sim_query, wp_bind (halt w h fin idle x _)]
    by_cases e : w x = 0
    · rw [stopAt.eq_def]
      dsimp only
      rw [if_pos e, halt.eq_def]
      dsimp only
      rw [if_pos e, wp_map]
      erw [sim_query, bind_assoc, wp_bind]
      exact congrArg (wp _ · ψ) (funext fun o => funext fun φ => ih _ _ _ φ)
    · cases n with
      | zero =>
        rw [wp_halt_stop w h fin hi e s fun r t b φ g =>
          (absorbs_halt w h fin hi).sim (settled_won _) (k r) () t b φ g, stopAt, if_neg e]
        rfl
      | succ n =>
        rw [stopAt, if_neg e, halt, if_neg e, wp_map]
        erw [sim_query, bind_assoc, wp_bind]
        exact congrArg (wp _ · ψ) (funext fun o => funext fun φ => ih _ _ _ φ)

omit hi
variable (done : S → Option Bool) (g : ∀ y, τ → Comp X RX (Option (RY y × τ)))
  (κ : ∀ x, S → KProg B (RX x × S)) (rest : ∀ y, KProg B (RY y))

/-- A handler that may give up, on top of `κ`. A result that was reached is kept. -/
def keptBy (y : Y) (s : τ × S) : KProg B (RY y × τ × S) :=
  (g y s.1).sim κ s.2 >>= fun o => o.1.elim
    (if (done o.2).isSome then (·, s.1, o.2) <$> rest y else dead) fun a => .pure (a.1, a.2, o.2)

variable {done κ rest} (hκ : Absorbs done κ) (hr : ∀ y, Keeps (rest y))
include hκ hr

theorem absorbs_keptBy : Absorbs (fun s : τ × S => done s.2) (keptBy done g κ rest) := by
  intro y s b F φ e hF
  rw [keptBy, wp_bind]
  refine hκ.sim ?_ _ () s.2 b φ e
  rintro (_ | a) t b φ e
  · simp only [Option.elim, e, Option.isSome_some, if_true, wp_map]
    exact hr y _ _ φ fun a φ => hF a _ b φ e
  · exact hF _ _ b φ e

theorem wp_keptBy (c : Comp Y RY α) (t s ψ) : wp ((c.simE g t).sim κ s) (won done) ψ =
    wp (c.sim (keptBy done g κ rest) (t, s)) (won fun s => done s.2) ψ := by
  induction c generalizing t s ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b t s ψ)
  | query y k ih =>
    erw [Comp.simE, sim_bind, wp_bind, sim_query, wp_bind, keptBy, wp_bind]
    refine congrArg (wp _ · ψ) (funext fun o => funext fun φ => ?_)
    rcases o with ⟨_ | a, u⟩
    swap; · exact ih _ _ _ φ
    show (done u).elim 0 ind * nsq φ = _
    cases e : done u with
    | none => simp [e, wp_dead]
    | some b =>
      simp only [Option.elim, e, Option.isSome_some, if_true, wp_map]
      exact (hr y _ _ φ fun a φ => (absorbs_keptBy g hκ hr).sim (settled_won _) (k a) () (t, u) b φ e).symm

end Sylvanite.Quantum
