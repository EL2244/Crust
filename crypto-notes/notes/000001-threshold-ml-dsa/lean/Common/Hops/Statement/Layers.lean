import Common.Hops.Gains
import Quantum.Statement.Built
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.RelayComp
/-! # Tools for game hopping: composition, claims on layers, and steps on distributions

A hop that needs a bound on oracle calls is a pair of games on one box (`Statement/Boxes`). The caller writes a layer
into the box, passes the adversary's gains through it (`Passes`), and takes the box's bound. Each proposition `Name`
has a theorem `name`, which `Common.Hops.Main` states or imports. -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V₀ : Z₀ → Type}

open Hop

/-! ## Composition -/
def Layer.inner (L : Layer I' R' α' I'' R'' α'') (V₀ : Z₀ → Type) :
    (y : Q' ⊕ Z₀) → L.σ → Prog (Q'' ⊕ Z₀ ⊕ L.Z) (Two R'' (Two V₀ L.V)) (Two R' V₀ y × L.σ)
  | .inl x, s => right (L.host x s)
  | .inr z, s => .ask (.inr (.inl z)) fun v => .ret (v, s)
/-- `L` runs the adversary, and `L'` runs `L`. -/
def Layer.comp (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') : Layer I R α I'' R'' α'' where
  σ := L.σ × L'.σ
  Z := L.Z ⊕ L'.Z
  V := Two L.V L'.V
  ν := laws L.ν L'.ν
  first i := right (L'.first i) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (L'.inner L.V) y.2
  host := Law.nest L.host (L'.inner L.V)
  last a s := (L.last a s.1).serve (L'.inner L.V) s.2 >>= fun r => right (L'.last r.1 r.2)

/-- A game's host on its state and the table of values drawn so far. -/
def Game.law (Γ : Game I R α) (x : Q) (s : Γ.σ × Tab Γ.V) : PMF (R x × Γ.σ × Tab Γ.V) :=
  (lazyT Γ.ν (raise (Γ.host x s.1)) s.2).map fun r => (r.1.1, r.1.2, r.2)
def Game.fin (Γ : Game I R α) (a : α) (s : Γ.σ × Tab Γ.V) : ℝ≥0∞ := lazy Γ.ν (raise (Γ.last a s.1)) s.2 true

namespace Hop
/-! ## Claims on layers -/
def Composes : Prop := ∀ (I Q α I' Q' α' I'' Q'' α'' : Type) (R : Q → Type) (R' : Q' → Type) (R'' : Q'' → Type)
  (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') A, (L.comp L').run A = L'.run (L.run A)
def Plays : Prop := (∀ (Z β : Type) (V : Z → Type), (∀ p : Prog Z V β, raise (lower p) = p) ∧
    ∀ p : Prog (Empty ⊕ Z) (Two Nothing V) β, lower (raise p) = p) ∧
  ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) A, Γ.chance A = (lazy Γ.ν (Γ.play A) (fun _ => none) true).toReal
/-- A bound for each step, or a budget, bounds a layer's own calls as `Own` counts them. -/
def Owns : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o c A N,
  Sends o A N → (∀ Inv w, L.Steps o c Inv w → L.Own o c A (w * (N + 2))) ∧ (∀ left n, L.Budget o c left N n → L.Own o c A n) ∧
  ∀ n n', n ≤ n' → L.Own o c A n → L.Own o c A n'
/-- Gains and counts of messages pass through a layer, and profiles compose. -/
def Passes : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' c,
  L.Profile o o' c → (Nonempty L.σ → ∀ A (v : Gains) n₀, L.Own o (onBelow o') A n₀ → v.Bounds o A →
    (v.under c n₀).Bounds o' (L.run A)) ∧
  (∀ A m, L.Own o (onBelow (!o' ·)) A m → Sends o' (L.run A) m) ∧
  ∀ (I'' Q'' α'' : Type) (R'' : Q'' → Type) (L' : Layer I' R' α' I'' R'' α'') o'' c', L'.Profile o' o'' c' →
    (L.comp L').Profile o o'' fun k => c (c' k)
/-- Classical programs with `q` calls and quantum adversaries meet their gains. -/
def Meets : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool),
  (∀ (A : I → Prog Q R α) q, (∀ i, Law.Calls o (A i) q) → (Gains.counted q).Bounds o A) ∧
  ∀ (A : Quantum.Attacker I Q R α) q d h, A.Caps o 1 q d h → (Gains.quantum q d h).Bounds o A.shadow
/-- The game Hide itself, for a caller with at most `n` classical calls. -/
def Hides : Prop := ∀ (Q X : Type) (R : Q → Type) (Y : X → Type) (B : Caller (Hide.Call.Reply R Y)) (v : Gains) n μ, 0 ≤ μ →
  v.Bounds (· matches .ask _) B → Law.Calls (· matches .look _) (B ()) n → Hide.Resists (B ()) μ (v.hideX 1 n μ) (v.hideE 1 n μ)

/-! ## Steps on distributions -/
/-- The mean of `fin` at the end of `p` under a host. -/
def val (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) : ℝ≥0∞ :=
  avg (lawWith h p s) fun r => fin r.1 r.2
def indB (b : Bool) : ℝ≥0∞ := if b then 1 else 0
/-- The chance in a game is such a mean. -/
def Valued : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) A, ENNReal.ofReal (Γ.chance A) =
  avg (lazyT Γ.ν (raise (Γ.first ())) fun _ => none) fun y => val Γ.law Γ.fin (A y.1.1) (y.1.2, y.2)
/-- A simulation by a relation, one by weights `κ t s` on the left host's states (late draws, factors), and a potential
that falls. -/
def Simulates : Prop := ∀ (Q α σ τ : Type) (R : Q → Type) (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
  (fin : α → σ → ℝ≥0∞) (fin' : α → τ → ℝ≥0∞) (p : Prog Q R α),
  (∀ Rel : σ → τ → Prop, (∀ a s t, Rel s t → fin a s ≤ fin' a t) →
    (∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F') →
    ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t) ∧
  (∀ (κ : τ → σ → ℝ≥0∞) (Inv : τ → Prop), (∀ a t, Inv t → ∑' s, κ t s * fin a s ≤ fin' a t) →
    (∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2) →
    (∀ x t F, Inv t → ∑' s, κ t s * avg (h x s) F ≤ avg (h' x t) fun r => ∑' s, κ r.2 s * F (r.1, s)) →
    ∀ t, Inv t → ∑' s, κ t s * val h fin p s ≤ val h' fin' p t) ∧
  ∀ Ψ : σ → ℝ≥0∞, (∀ a s, fin a s ≤ Ψ s) → (∀ x s, avg (h x s) (fun r => Ψ r.2) ≤ Ψ s) → ∀ s, val h fin p s ≤ Ψ s
/-- A bound at each fixed table lifts to random tables, and the run at a fixed table is a mean under a host. -/
def Fixes : Prop := ∀ (I Q α Z σ : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z))
  (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α),
  (∀ g, fixed g (play f h l A) true = avg (fixed g f) fun y =>
    val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2) ∧
  (Game.on ν f h l).chance A = (lazy ν (play f h l A) (fun _ => none) true).toReal ∧
  ∀ [∀ z, Countable (V z)] (p p' p'' : Prog Z V Bool) (c d : ℝ≥0∞), c ≠ ⊤ → d ≠ ⊤ →
    (∀ g, fixed g p true ≤ c * fixed g p' true + fixed g p'' true + d) → (lazy ν p (fun _ => none) true).toReal ≤
      c.toReal * (lazy ν p' (fun _ => none) true).toReal + (lazy ν p'' (fun _ => none) true).toReal + d.toReal
/-- The sum of `P^a P'^(1 - a) w`. It is infinite where `P` has mass off the support of `P'` and `w` is not 0. -/
def moment (a : ℝ) (P P' : PMF β) (w : β → ℝ≥0∞) : ℝ≥0∞ := ∑' b, P b ^ a * P' b ^ (1 - a) * w b
/-- The chain rule of Rényi divergence, which also gives maps and products, Jensen's inequality, and probability
preservation between two hosts for a charge `F` that the state holds. The last part is the case of a charge with a sure
bound. -/
def Renyi : Prop := ∀ a : ℝ, 1 < a →
  (∀ (β γ : Type) (P P' : PMF β) (K K' : β → PMF γ) w,
    moment a (P.bind K) (P'.bind K') w ≤ moment a P P' fun b => moment a (K b) (K' b) w) ∧
  (∀ (β : Type) (P : PMF β) w, moment a P P w = avg P w) ∧
  (∀ (n : ℕ) (β : Type) (P P' : Fin n → PMF β), moment a (each n P) (each n P') 1 ≤ ∏ i, moment a (P i) (P' i) 1) ∧
  (∀ (β : Type) (P : PMF β) (y : β → ℝ≥0∞) (θ : ℝ), 0 < θ → θ ≤ 1 → avg P (fun b => y b ^ θ) ≤ avg P y ^ θ) ∧
  ∀ (Q α σ : Type) (R : Q → Type) (h h' : (x : Q) → σ → PMF (R x × σ)) (F : σ → ℝ) (Inv : σ → Prop),
    (∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2) →
    (∀ x s, Inv s → moment a (h x s) (h' x s) (fun r => .ofReal (Real.exp (F s - F r.2))) ≤ 1) →
    ∀ (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) s, (∀ b s, fin b s ≤ 1) → Inv s →
    (∀ p' : ℝ, 0 < p' → 1 + 1 / p' < a → val h fin p s ≤ val h' (fun _ t => .ofReal (Real.exp (p' * (F t - F s)))) p s ^ (1 / (p' * a)) *
      val h' fin p s ^ (1 - (1 + 1 / p') / a)) ∧
    ∀ Λ : ℝ, (∀ t, Inv t → F t - F s ≤ Λ) → val h fin p s ≤ .ofReal (Real.exp (Λ / a)) * val h' fin p s ^ (1 - 1 / a)

/-! ## Tables -/
/-- A call at `(x, w)` reads the function at `x`. -/
def curried {O X : Type} {VO : O → Type} {W : X → Type} {U : (x : X) → W x → Type} : (c : O ⊕ (x : X) × W x) →
    Prog (O ⊕ X) (Two VO fun x => (w : W x) → U x w) (Two VO (fun c : (x : X) × W x => U c.1 c.2) c)
  | .inl z => .ask (.inl z) .ret
  | .inr c => .ask (.inr c.1) fun f => .ret (f c.2)
/-- A call at `x` reads two tables. -/
def halved {O X : Type} {VO : O → Type} {Y Y' : X → Type} :
    (c : O ⊕ X) → Prog (O ⊕ X ⊕ X) (Two VO (Two Y Y')) (Two VO (fun x => Y x × Y' x) c)
  | .inl z => .ask (.inl z) .ret
  | .inr x => .ask (.inr (.inl x)) fun y => .ask (.inr (.inr x)) fun y' => .ret (y, y')
/-- Points may be read through a one-to-one map, a table of uniform functions between finite sets is a table on pairs, a pair of independent answers
is two tables, and a finite class of points of a table with uniform values in one finite set may be drawn whole at the start. -/
def Tables : Prop :=
  (∀ (Z Z' β : Type) (V : Z → Type) (V' : Z' → Type) ν ν' (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (p : Prog Z V β),
    Injective e → (∀ z, (ν' (e z)).map (m z) = ν z) →
    lazy ν' (p.via fun z => m z <$> call (e z)) (fun _ => none) = lazy ν p fun _ => none) ∧
  (∀ (O X β : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z)) (W : X → Type) (U : (x : X) → W x → Type) [∀ x, Fintype (W x)]
    [∀ x w, Fintype (U x w)] [∀ x w, Nonempty (U x w)] (p : Prog (O ⊕ (x : X) × W x) (Two VO fun c => U c.1 c.2) β),
    lazy (laws νO fun _ => unif _) (p.via curried) (fun _ => none) = lazy (laws νO fun _ => unif _) p fun _ => none) ∧
  (∀ (O X β : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z)) (Y Y' : X → Type) (μ : (x : X) → PMF (Y x))
    (μ' : (x : X) → PMF (Y' x)) (p : Prog (O ⊕ X) (Two VO fun x => Y x × Y' x) β),
    lazy (laws νO (laws μ μ')) (p.via halved) (fun _ => none) =
    lazy (laws νO fun x => (μ x).bind fun y => (μ' x).map (y, ·)) p fun _ => none) ∧
  ∀ (Z F Y β : Type) [Fintype F] [Fintype Y] [Nonempty Y] (e : F → Z) (p : Prog Z (fun _ => Y) β), Injective e →
    lazy (fun _ => unif Y) p (fun _ => none) = (unif (F → Y)).bind fun g =>
      lazy (fun _ => unif Y) p fun z => if h : ∃ f, e f = z then some (g h.choose) else none
end Hop
end Common
