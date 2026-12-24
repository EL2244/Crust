import Fips204.Proof.Derived.Play
import Common.Hops.Main
/-! # The one program as a player of the game Hide

The forger's calls of H are the player's asks, the honest reads at points of a secret length are its looks, and all else is
a message. A host whose state is drawn at the start and then stays gives two chances that the forger's gains keep near. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Common.Hop Function Classical
open scoped ENNReal
variable {Q Q' Z σ α Tok : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type} {N : ℕ}

/-- The chance that a verdict, read through φ, holds under oracles drawn as they are read. -/
def odd (φ : Bool → Bool) (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) : ℝ≥0∞ :=
  mean (lazy ν p fun _ => none) fun a => ind (φ a = true)
theorem odd_le_one (φ : Bool → Bool) (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) : odd φ ν p ≤ 1 := mean_ind_le_one _ _

def lift (x : Q) : Prog (Q ⊕ Empty) (Two A Nothing) (A x) := call (R := Two A Nothing) (Sum.inl x)
theorem aside_lift (ν : (z : Empty) → PMF (Nothing z)) (p : Prog Q A α) : aside ν (p.via lift) = p := by
  unfold aside
  generalize (fun _ => none : Tab Nothing) = T
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem spends_of_calls {o : Q → Bool} {p : Prog Q A α} {n : ℕ} (h : p.Calls o n) : Law.Spends o p n fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun x _ => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_lift {o : Q → Bool} {p : Prog Q A α} {n : ℕ} (h : p.Calls o n) : (p.via lift).Calls (onBelow o) n :=
  (h.via (k := 1) fun x => (Prog.Calls.call (R := Two A Nothing) (o := onBelow o) (Sum.inl x)).mono (by simp)).mono (by simp)
theorem serve_const {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {g : (x : Q) → Prog Q' A' (A x)} {s : σ}
    (e : ∀ x, h x s = (·, s) <$> g x) (p : Prog Q A α) : p.serve h s = (·, s) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    show h x s >>= (fun r => (k r.1).serve h r.2) = (·, s) <$> (g x >>= fun r => (k r).via g)
    rw [e, seq_map, map_seq]; exact congrArg _ (funext ih)

abbrev Ask (A : Q → Type) : Hide.Call Q Bytes → Type := Hide.Call.Reply A fun _ => Long
def isAsk : Hide.Call Q Bytes → Bool | .ask _ => true | _ => false
def isLook : Hide.Call Q Bytes → Bool | .look _ => true | _ => false
variable (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound)
/-- The forger's gains bound the player that the program makes of it. -/
theorem resists_play (o : Ops (Hide.Call Q Bytes) (Ask A) N Tok) (hask : ∀ y, o.ask y = call (Hide.Call.ask y))
    (h0 : Costs isAsk 0 0 o) (h1 : Costs isLook 1 0 o) {B : RealForger} {v : Gains}
    (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) {μ : ℝ} (hμ : 0 ≤ μ) :
    Hide.Resists (playN strong full G b o B) μ (v.hideX 1 (N + 2) μ) (v.hideE 1 (N + 2) μ) := by
  let L : Layer Key Reply (Bytes × Bytes) Unit (Ask A) Bool :=
    ⟨St, Empty, Nothing, fun e => e.elim, fun _ => (firstN full G b o).via lift, fun x s => (hostN b o x s).via lift,
      fun a s => (lastN strong G b o a s).via lift⟩
  have run : L.run B () = playN strong full G b o B :=
    (congrArg (aside _) (via_play lift _ _ _ B).symm).trans (aside_lift _ _)
  have prof : L.Profile Sum.isLeft isAsk id := by
    rintro (y | M) s hx
    · refine ⟨.ask (.inl (.ask y)) .ret, ?_, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      show ((·, s) <$> o.ask y).via lift = _
      rw [hask]; rfl
    · cases hx
  have own : L.Own Sum.isLeft (onBelow isAsk) B (0 * (N + 2)) := by
    refine (owns _ _ _ _ _ _ _ _ L _ _ B N hB).1 (fun _ => True) 0 ⟨fun _ => spends_of_calls (calls_lift (h0.first full G b)), ?_,
      fun a s _ => (calls_lift (h0.last strong G b a s)).law⟩
    rintro (y | M) s hx -
    · exact absurd rfl hx
    · exact spends_of_calls (calls_lift (Prog.Calls.map ((h0.answer b s M).mono (by split <;> rfl))))
  have looks : Law.Calls isLook (L.run B ()) (N + 2) := by
    rw [run]
    exact ((h1.play strong full G b (fun y => hask y ▸ Prog.Calls.call_zero rfl 0) B).mono (by omega)).law
  have bounds := (passes _ _ _ _ _ _ _ _ L _ _ _ prof).1 ⟨(none, [])⟩ B v _ own hv
  have := hides Q Bytes A _ (L.run B) (v.under id (0 * (N + 2))) (N + 2) μ hμ
    (by convert bounds using 1; funext x; cases x <;> rfl) (by convert looks using 1; funext x; cases x <;> rfl)
  rw [run] at this
  simpa [Gains.under] using this

/-- A host whose state is drawn from ω at the start and then stays. -/
structure Still (A : Q → Type) (V : Z → Type) where
  (σ : Type) (ω : PMF σ) (ν : (z : Z) → PMF (V z)) (send : σ → (x : Q) → Prog Z V (A x))
  (read : Bool → σ → Bytes → Prog Z V Long) (hit : σ → Bytes → Prop)
namespace Still
variable (C : Still A V)
abbrev host : Hide.Host A (fun _ : Bytes => Long) V :=
  ⟨C.σ, C.ν, sample C.ω, fun x s => (·, s) <$> C.send s x, C.read, fun s p => pure (decide (C.hit s p))⟩
/-- The answers in world w. -/
def answer (w : Bool) (s : C.σ) : (x : Hide.Call Q Bytes) → Prog Z V (Ask A x)
  | .send x => C.send s x
  | .ask p | .look p => C.read w s p
theorem chance_eq (w : Bool) (D : Prog (Hide.Call Q Bytes) (Ask A) α) (φ : α → C.σ → Bool) :
    Hide.chance C.host w D (fun a s => pure (φ a s)) =
      (mean C.ω fun s => mean (lazy C.ν (D.via (C.answer w s)) fun _ => none) fun a => ind (φ a s = true)).toReal := by
  have e (s : C.σ) : D.serve (C.host.answer w) s = (·, s) <$> D.via (C.answer w s) :=
    serve_const (fun x => by cases x <;> rfl) D
  refine congrArg ENNReal.toReal ((mean_ind_eq _ true).symm.trans ((mean_bind ..).trans (congrArg _ (funext fun s => ?_))))
  refine (congrArg (fun p => mean (lazy C.ν (p >>= fun r => pure (φ r.1 r.2)) fun _ => none) _) (e s)).trans ?_
  rw [seq_map]
  exact (congrArg (mean · _) (lazy_map (fun a => φ a s) _ _)).trans (mean_map ..)
theorem near {D : Prog (Hide.Call Q Bytes) (Ask A) Bool} {μ x e : ℝ} (hD : Hide.Resists D μ x e) (hμ : 0 ≤ μ)
    (nodraw : ∀ w s p, NoDraw (C.read w s p)) (off : ∀ s p, ¬ C.hit s p → C.read true s p = C.read false s p)
    (hidden : ∀ P : Prog (Hide.Call Q Bytes) (Ask A) (Option Bytes), mean C.ω (fun s =>
      mean (lazy C.ν (P.via (C.answer false s)) fun _ => none) fun a => ind (∃ p ∈ a, C.hit s p)) ≤ .ofReal μ)
    (φ : Bool → Bool) : Near (mean C.ω fun s => odd φ C.ν (D.via (C.answer true s))).toReal
      (mean C.ω fun s => odd φ C.ν (D.via (C.answer false s))).toReal x e := by
  have := hD Z V C.host (fun a _ => pure (φ a)) ⟨nodraw, fun _ _ => trivial, fun g s p h => by
    have h : PMF.pure (decide (C.hit s p)) = PMF.pure false := h
    have := congrArg (· false) h
    exact congrArg (fixed g) (off s p (by simpa [PMF.pure_apply] using this))⟩ fun P => by
      have e : (fun (o : Option Bytes) (s : C.host.σ) => o.elim (pure false) (C.host.hit s)) =
          fun o s => pure (decide (∃ p ∈ o, C.hit s p)) := by funext o s; cases o <;> simp
      rw [Hide.names, e, C.chance_eq]
      simpa using ENNReal.toReal_le_of_le_ofReal hμ (hidden P)
  rwa [C.chance_eq true D fun a _ => φ a, C.chance_eq false D fun a _ => φ a] at this
end Still

end Fips204.Derived.Hops
