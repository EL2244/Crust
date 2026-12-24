import Graupel.Adaptive.Keygen.Proof.Net.Transport.Tools
import Graupel.Adaptive.Keygen.Proof.Net.Transport.Scenes
/-! # Messages, tosses and the rounds of the program in two setups -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Scene Got Sent Coins Port Field Part Echo O Var Form Dealt Inputs Results program run_lift_bind)
open Graupel.Keygen.Program (steps layout)
variable {N : ℕ} {C : Finset Party} {α α' : Type} {Rel : α → α' → Prop} (X : Known N C) (j : Seat N)

/-! ## One exchange -/
/-- A message with no echo. -/
theorem Heads.plain {b : Moulin.Engine.Body (Base N)} {b' : Moulin.Engine.Body (setup N C)} (e : b = Net.body b') (y) :
    Heads { body := b } y { body := b' } := ⟨e, rfl, nofun, rfl, nofun⟩
theorem ring_body {x : Field (Base N) → O} {x' : Field (setup N C) → O} (e : ∀ f, x f = x' (field f)) :
    ({ ring := x } : Moulin.Engine.Body (Base N)) = body { ring := x' } :=
  congrArg (fun x => ({ ring := x } : Moulin.Engine.Body (Base N))) (funext e)
/-- The replies are alike, and the two scenes are those of X with new fields. -/
def Exchanged (u : Got (Base N) × Scene (Base N)) (u' : Got (setup N C) × Scene (setup N C)) : Prop :=
  Replies u.1 u'.1 ∧ ∃ V, u.2 = Known.left { X with V := V } ∧ u'.2 = Known.right { X with V := V }
theorem Replies.ring {r : Got (Base N)} {r' : Got (setup N C)} (e : Replies r r') (f : Field (Base N)) :
    r'.body.ring (field f) = r.body.ring f := by
  rw [e.body]; exact congrArg r.body.ring ((field_field f).trans (field_self f))
/-- The test on the reply to the message m, and the scene after it. -/
def tested {G : Moulin.Engine.Setup} (D : Scene G) (j : Moulin.Engine.Party G) (n : ℕ) (m : Sent G) (r : Got G) :
    Moulin.Engine.Steps G (Got G × Scene G) := do
  guard (∀ f : Field G, f.step = n → Moulin.Engine.In f.stride (r.body.ring f) ∧ (f.Of j → r.body.ring f = m.body.ring f))
  pure (r, { D with V := fun f => if f.step = n then r.body.ring f else D.V f })
theorem exchange_run {G : Moulin.Engine.Setup} (D : Scene G) (j n m) (k : Got G × Scene G → Moulin.Engine.Steps G α) :
    (D.exchange j n m >>= k).run = .ask (.send m) fun r => (tested D j n m r >>= k).run := rfl
theorem checked (n : ℕ) {m : Sent (Base N)} {m' : Sent (setup N C)} (h : m.body = body m'.body) {r r'} (e : Replies r r') :
    Twin (Exchanged X) (tested X.left j n m r) (tested X.right j n m' r') := by
  unfold tested
  refine (Twin.guard ((fieldE N ∅ C).forall_congr fun f => ?_)).bind fun _ _ _ => .pure ⟨e, _, ?_, rfl⟩
  · show _ ↔ ((field f).step = n → Moulin.Engine.In (field f).stride (r'.body.ring (field f)) ∧
      ((field f).Of j → r'.body.ring (field f) = m'.body.ring (field f)))
    rw [step_field, stride_field, of_field, e.ring, h]
    exact Iff.rfl
  · refine congrArg (fun V => ({ X.left with V := V } : Scene (Base N))) (funext fun f => ?_)
    show _ = if (field f).step = n then r'.body.ring (field f) else X.V (field f)
    rw [step_field, e.ring]
    rfl
theorem exchange (n : ℕ) {m : Sent (Base N)} {m' : Sent (setup N C)} (h : ∀ y, Heads m y m') :
    Twin (Exchanged X) (X.left.exchange j n m) (X.right.exchange j n m') :=
  (Twin.lift (.send h)).bind fun _ _ e => checked X j n (h (0, 0, 1, 0)).body e
/-- An exchange that carries a toss. -/
theorem toss_exchange (n : ℕ) {m : Coins (Base N) → Sent (Base N)} {m' : Coins (setup N C) → Sent (setup N C)}
    (h : ∀ c x, Heads (m c) (coins x) (m' x)) {k k'} (hk : ∀ u u', Exchanged X u u' → Twin Rel (k u) (k' u')) :
    Twin Rel (Moulin.Engine.toss >>= fun c => X.left.exchange j n (m c) >>= k) (Moulin.Engine.toss >>= fun x => X.right.exchange j n (m' x) >>= k') := by
  unfold Twin Moulin.Engine.toss
  rw [run_lift_bind, run_lift_bind]
  simp only [exchange_run]
  exact Sim.tossed h fun c x r r' e => (checked X j n (h c x).body e).bind hk
/-- An echo that opens a toss. -/
theorem toss_opening {e : Echo} (o : Opens e) {k : Coins (Base N) → Moulin.Engine.Steps (Base N) α}
    {k' : Coins (setup N C) → Moulin.Engine.Steps (setup N C) α'} (hk : ∀ x, Twin Rel (k (coins x)) (k' x)) :
    Twin Rel (Moulin.Engine.toss >>= fun c => Moulin.Engine.opening e c >>= k) (Moulin.Engine.toss >>= fun x => Moulin.Engine.opening e x >>= k') := by
  unfold Twin Moulin.Engine.toss
  rw [run_lift_bind, run_lift_bind]
  refine Sim.tossed (m := fun c => { echo := e, coin := c }) (m' := fun x => { echo := e, coin := x })
    (k := fun _ r => (k r.coin).run) (k' := fun _ r => (k' r.coin).run)
    (fun c x => ⟨rfl, rfl, fun _ h => Option.some.inj h ▸ o, rfl, fun _ => ⟨x, rfl, rfl⟩⟩) fun _ _ r r' h => ?_
  rw [h.coin]; exact hk _

/-! ## The program's rounds -/
/-- The same result and the same opened values. -/
def Shown {β γ γ' δ : Type} (u : β × γ × δ) (u' : β × γ' × δ) : Prop := u.1 = u'.1 ∧ u.2.2 = u'.2.2
theorem shows_step (σ : Var → Moulin.Fp) (g g' : Dealt) (v : List Form) {k : _ → Moulin.Engine.Rounds (Base N) α} {k' h h' seen}
    (hk : ∀ a a' seen, a'.v = a.v → Twin Shown (X.left.shows j σ g (k a) a seen) (X.right.shows j σ g' (k' a') a' seen)) :
    Twin Shown (X.left.shows j σ g (.step false false v k) h seen) (X.right.shows j σ g' (.step false false v k') h' seen) := by
  rw [Scene.shows, Scene.shows]
  simp only [Bool.false_eq_true, false_and, if_false, false_implies, and_true]
  refine Twin.bind (Twin.lift (.send (Heads.plain ?_))) fun r r' e => ?_
  · exact congrArg (fun y => (⟨0, 0, 0, _, Pi.single j y⟩ : Moulin.Engine.Body (Base N)))
      ((if_neg fun e => nomatch e.1).trans (if_neg fun e => nomatch e.1).symm)
  have vals : r'.body.vals = r.body.vals := by rw [e.body]; rfl
  rw [vals]
  exact (Twin.guard Iff.rfl).bind fun _ _ _ => hk _ _ _ rfl
theorem shows_steps (σ : Var → Moulin.Fp) (g g' : Dealt) (f n : ℕ) (y h h' seen) :
    Twin Shown (X.left.shows j σ g (steps f n false y) h seen) (X.right.shows j σ g' (steps f n false y) h' seen) := by
  induction f generalizing n y h h' seen with
  | zero => exact .pure ⟨rfl, rfl⟩
  | succ f ih =>
    rw [steps, steps]
    refine shows_step X j σ g g' _ fun a a' seen e => ?_
    rw [e]
    dsimp only
    split_ifs
    exacts [ih .., .pure ⟨rfl, rfl⟩]
attribute [local irreducible] Keygen.Layout.shown Keygen.Program.Squares steps in
theorem shows_program (σ : Var → Moulin.Fp) (g g' : Dealt) (cells a a' h h' seen) :
    Twin Shown (X.left.shows j σ g (program X.left.L cells a) h seen)
      (X.right.shows j σ g' (program X.right.L cells a') h' seen) := by
  dsimp only [program, Known.left, Known.right, layout]
  split_ifs
  exacts [shows_steps X j σ g g' .., .pure ⟨rfl, rfl⟩]
/-- What the two parties keep. -/
def Alike (k : Ends N) (k' : Moulin.Engine.Kept (setup N C)) : Prop := k.σ = k'.σ ∧ k.out = k'.out ∧ k.out.isSome
theorem middle {σ σ' : Var → Moulin.Fp} (a : σ = σ') (g g' : Dealt) (lo : Inputs) {r r'} (e : Replies r r') :
    Twin (fun u u' => Alike u.1 u'.1 ∧ ∃ Y : Known N C, u.2 = Y.left ∧ u'.2 = Y.right) (X.left.middle j σ g lo r)
      (X.right.middle j σ' g' lo r') := by
  subst a
  have cells : r'.body.cells = r.body.cells := by rw [e.body]; rfl
  unfold Scene.middle
  rw [cells]
  refine (shows_program X j σ g g' ..).bind ?_
  rintro ⟨_ | out, h, seen⟩ ⟨_, h', _⟩ ⟨⟨⟩, ⟨⟩⟩
  · exact .failure
  · exact toss_opening (.inr (.inl rfl)) fun x => .pure ⟨⟨rfl, rfl, rfl⟩, { X with c2 := x.2.1, lane := _ }, rfl, rfl⟩
theorem finish (γ : O) {B : Field (setup N C) → O} {z : Part (setup N C) → O} {B₀ z₀} (a : ∀ f, B₀ f = B (field f))
    (b : ∀ p, z₀ p = z (part p)) (pr) : Twin (fun _ _ => True) (X.left.finish j γ B₀ z₀ pr) (X.right.finish j γ B z pr) := by
  obtain rfl : B₀ = B ∘ field := funext a
  obtain rfl : z₀ = z ∘ part := funext b
  unfold Scene.finish
  refine (Twin.guard (X.binds z B γ ..)).bind fun _ _ _ => (exchange X j 8 (Heads.plain ?_)).bind ?_
  · refine ring_body fun f => ?_
    rcases f with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨-, V, rfl, rfl⟩
    exact .guard (and_congr (Known.e5 ..) (and_congr (Known.e6 ..) (Known.e7 _)))
theorem products {y y' pr pr'} (a : y = y') (b : pr = pr') :
    Twin (Exchanged X) (X.left.products j y pr) (X.right.products j y' pr') := by
  subst a b
  unfold Scene.products
  refine (Twin.guard Iff.rfl).bind fun _ _ _ => (exchange X j 3 (Heads.plain ?_)).bind fun u u' e =>
    (Twin.guard ?_).bind fun _ _ _ => .pure e
  · refine congrArg (fun x => ({ ring := x, pr := pr } : Moulin.Engine.Body (Base N))) (funext fun f => ?_)
    cases f <;> rfl
  · rw [e.1.body]; exact Iff.rfl
end Graupel.Adaptive.Keygen.Net
