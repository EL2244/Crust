import Common.Hops.Proof.LawVia
import Moulin.Proof.Engine.BridgeLaw
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Proof.Whole.Channels.KeyPadBase
import MoulinUnaided.Proof.Whole.Channels.KeyPadCall
import MoulinUnaided.Proof.Whole.Channels.KeyPlan
open _root_.Common Common.Coin Common.Hop Shared.Circuit Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open _root_.Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project val_aside avg_bind' avg_map)
variable {G : Setup} {T : Kinds} {α β ω σ τ ι Q Q' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

theorem avg_of {γ : Type} {p : PMF β} {q : PMF γ} {φ : γ → β} (h : p = q.map φ) (g : β → ℝ≥0∞) : avg p g = avg q fun c => g (φ c) :=
  h ▸ Tool.Hyb.avg_map ..
theorem val_call (h : (x : Q) → τ → PMF (R x × τ)) (x : Q) (fin : R x → τ → ℝ≥0∞) (t : τ) :
    Hop.val h fin (Common.call x) t = avg (h x t) fun r => fin r.1 r.2 := by simp [Common.call]
theorem val_below (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (x : Q) (fin : R x → τ × Tab V → ℝ≥0∞) (t S) :
    Hop.val (α := R x) (Tool.Hyb.both h ν) fin (Common.call (Sum.inl x)) (t, S) = avg (h x t) fun r => fin r.1 (r.2, S) :=
  (val_call (R := Two R V) (Tool.Hyb.both h ν) (Sum.inl x) fin (t, S)).trans (Tool.Hyb.avg_map ..)
theorem val_table (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (z : Z) (fin : V z → τ × Tab V → ℝ≥0∞) (t S) :
    Hop.val (α := V z) (Tool.Hyb.both h ν) fin (Common.call (Sum.inr z)) (t, S) = avg (tab ν z S) fun r => fin r.1 (t, r.2) :=
  (val_call (R := Two R V) (Tool.Hyb.both h ν) (Sum.inr z) fin (t, S)).trans (Tool.Hyb.avg_map ..)
theorem tab_left (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (z : Z) (S S') :
    tab (laws ν ν') (.inl z) (beside S S') = (tab ν z S).map fun r => (r.1, beside r.2 S') := by
  unfold tab
  show (S z).elim _ _ = _
  cases S z with
  | some v => exact (PMF.pure_map (fun r : V z × Tab V => (r.1, beside r.2 S')) (v, S)).symm
  | none =>
    refine Eq.trans ?_ (PMF.map_comp _ (ν z) fun r : V z × Tab V => (r.1, beside r.2 S')).symm
    exact congrArg (PMF.map · (ν z)) (funext fun v => congrArg (v, ·) (@beside_left _ _ _ _ (fun _ _ => propDecidable _) S S' z v))
theorem tab_right (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (z : Z') (S S') :
    tab (laws ν ν') (.inr z) (beside S S') = (tab ν' z S').map fun r => (r.1, beside S r.2) := by
  unfold tab
  show (S' z).elim _ _ = _
  cases S' z with
  | some v => exact (PMF.pure_map (fun r : V' z × Tab V' => (r.1, beside S r.2)) (v, S')).symm
  | none =>
    refine Eq.trans ?_ (PMF.map_comp _ (ν' z) fun r : V' z × Tab V' => (r.1, beside S r.2)).symm
    exact congrArg (PMF.map · (ν' z)) (funext fun v => congrArg (v, ·) (@beside_right _ _ _ _ (fun _ _ => propDecidable _) S S' z v))
theorem val_left (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Common.Prog Z V β)
    (fin : β → τ × Tab (Two V V') → ℝ≥0∞) (t S S') :
    Hop.val (Tool.Hyb.both h (laws ν ν')) fin (p.via fun z => Common.call (Sum.inr (Sum.inl z))) (t, beside S S') =
      avg (lazyT ν p S) fun r => fin r.1 (t, beside r.2 S') := by
  induction p generalizing S with
  | ret a => simp [Prog.via, lazyT_ret, avg_pure]
  | draw p k ih => simp [Prog.via, lazyT_draw, avg_bind', ih]
  | ask z k ih =>
    rw [Prog.via, val_bind']
    refine (val_table h (laws ν ν') (.inl z) _ t _).trans ?_
    rw [tab_left, Tool.Hyb.avg_map]
    cases e : S z with
    | some v => simp [lazyT_ask_some k e, tab, e, avg_pure, ih]
    | none => simp [lazyT_ask_none k e, tab, e, avg_bind', Tool.Hyb.avg_map, ih]
theorem val_makes {υ : Type} {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)}
    {h' : (x : Q) → υ → M (R x × υ)} (φ : σ → τ → υ) {ok : Q → Prop} (step : ∀ x s t (G : R x × υ → ℝ≥0∞), ok x →
      Hop.val g (fun r t' => G (r.1, φ r.2 t')) (h x s) t = avg (distM 0 (h' x (φ s t))) G)
    (G : β × υ → ℝ≥0∞) {p : Coin.Prog Q R β} (hp : Pads.Makes ok p) (s : σ) (t : τ) :
    Hop.val g (fun r t' => G (r.1, φ r.2 t')) ((ofCoins p).serve h s) t = avg (distM 0 (p.serve h' (φ s t))) G := by
  induction p generalizing s t with
  | ret a => exact (val_ret ..).trans (avg_pure _ _).symm
  | coin n k ih => exact (val_draw ..).trans ((congrArg _ (funext fun i => ih i (hp i) s t)).trans (avg_bind' ..).symm)
  | ask x k ih =>
    rw [serve_ask, lawM_bind, avg_bind', ← step x s t _ hp.1]
    exact (val_bind' ..).trans (congrArg (Hop.val g · _ t) (funext fun r => funext fun t' => ih r.1 (hp.2 r.1) r.2 t'))
theorem makes_true (p : Coin.Prog Q R β) : Pads.Makes (fun _ => True) p := by
  induction p with
  | ret => trivial
  | coin n k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem via_serve (h : (x : Q) → Common.Prog Q' R' (R x)) (p : Common.Prog Q R β) :
    p.via h = Prod.fst <$> p.serve (fun x u => (·, u) <$> h x) () := by
  induction p with
  | ret => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show Common.Prog.bind _ _ = _ <$> (((·, ()) <$> h x) >>= fun r => (k r.1).serve _ r.2)
    rw [_root_.map_bind, bind_map_left]
    exact congrArg _ (funext ih)
theorem val_via {υ : Type} {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → Common.Prog Q' R' (R x)}
    {h' : (x : Q) → υ → M (R x × υ)} (φ : τ → υ) (step : ∀ x t (G : R x × υ → ℝ≥0∞),
      Hop.val g (fun r t' => G (r, φ t')) (h x) t = avg (distM 0 (h' x (φ t))) G) (G : β × υ → ℝ≥0∞) (p : Coin.Prog Q R β) (t : τ) :
    Hop.val g (fun r t' => G (r, φ t')) ((ofCoins p).via h) t = avg (distM 0 (p.serve h' (φ t))) G := by
  rw [via_serve, val_map]
  exact val_makes (fun _ => φ) (fun x _ t G _ => (val_map ..).trans (step x t G)) G (makes_true p) () t
theorem serve_aside (h : (x : Q) → σ → M (R x × σ)) (c : τ) (p : Coin.Prog Q R β) (s : σ) :
    p.serve (fun x w => (fun r => (r.1, w.1, r.2)) <$> h x w.2) (c, s) = (fun r => (r.1, c, r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih => simp only [serve_ask, bind_map_left, _root_.map_bind, ih]

variable {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} (K : Kem) (nb : ℕ) (f : Prf G T) (Λ : Game I R₀ α) {B : Net G T I R₀}
  (S : Sight B Λ.σ)
abbrev under : Under B := ⟨Λ.σ × Tab Λ.V, below Λ, S.tabled⟩
def ending (a : α) (z : Λ.σ × Tab Λ.V) : PMF Bool := lazy Λ.ν (raise (Λ.last a z.1)) z.2
theorem law_below (p : Coin.Prog Q₀ R₀ β) (z : Λ.σ × Tab Λ.V) : distM 0 (p.serve (below Λ).answer z) =
    (lazyT Λ.ν (raise ((ofCoins p).serve Λ.host z.1)) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  induction p generalizing z with
  | ret b => exact (PMF.pure_map (fun r : (β × Λ.σ) × Tab Λ.V => (r.1.1, r.1.2, r.2)) ((b, z.1), z.2)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i z)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    have e : raise ((ofCoins (.ask x k)).serve Λ.host z.1) = raise (Λ.host x z.1) >>= fun r =>
      raise ((ofCoins (k r.1)).serve Λ.host r.2) := raise_bind _ _
    rw [serve_ask, lawM_bind, e, lazyT_bind, PMF.map_bind, show distM 0 ((below Λ).answer x z) = _ from Bridge.lawM_ofLaw _ _,
      Game.law, PMF.bind_map]
    exact congrArg _ (funext fun r => ih _ _)
variable (level : ℕ) (ora : Drawn N → (y : Ora N T) → Above Λ N T R' y.Reply) (h' : (x : Q') → τ → PMF (R' x × τ))
abbrev sides : (z : Λ.Z ⊕ Ora N T) → PMF (Two Λ.V Ora.Reply z) := laws Λ.ν fun _ => Common.unif _
def inner (k : Drawn N) : (y : Low B N) → B.μ × Λ.σ × Vault G T → Above Λ N T R' (y.Reply × B.μ × Λ.σ × Vault G T)
  | .aim x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ ((ofCoins (B.aim x m)).serve Λ.host z)
  | .go x w, (m, z, v) => (fun r => (r.1.1, r.1.2, r.2, v)) <$> inside Λ ((ofCoins (B.go x w m)).serve Λ.host z)
  | .ora x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ (Λ.host x z)
  | .logged i n d x, (m, z, v) => pure (decide (S.logged (m, z) i n d x), m, z, v)
  | .sealed d i j, (m, z, v) => pure (S.sealed z d i j, m, z, v)
  | .refit x t n π r, (m, z, v) => let y := S.refit x t n π (r, z); pure (y.1, m, y.2, v)
  | .svc y, (m, z, v) => (fun r => (r.1, m, z, r.2)) <$> (ofCoins (vault f level (k.table · |>.1) y v)).via (ora k)
def atopHost (x : Up B) (s : Drawn N × Notes N T × B.μ × Λ.σ × Vault G T) :
    Above Λ N T R' (x.Reply × Drawn N × Notes N T × B.μ × Λ.σ × Vault G T) :=
  (fun r : (x.Reply × Notes N T) × B.μ × Λ.σ × Vault G T => (r.1.1, s.1, r.1.2, r.2)) <$>
    (ofCoins (layer K nb true (s.1.pk ∘ N.host) (s.1.table · |>.1) x s.2.1)).serve (inner f Λ S level ora s.1) s.2.2
theorem atop_host (start : ι → Above Λ N T R' (Drawn N)) :
    (atop K nb f Λ S level start ora).host = atopHost K nb f Λ S level ora := funext₂ fun x s => by
  unfold atop atopHost; dsimp only; congr 2; funext y ⟨_, _, _⟩; cases y <;> rfl
variable (h : (y : Ora N T) → ω → M (y.Reply × ω))

theorem tab_lazily {X : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (x : X) (F : Tab V) :
    tab (fun x => Common.unif (V x)) x F = distM 0 (lazily x F) := (Pads.lawM_lazily x F).symm
end MoulinUnaided.Whole.Pairwise
