import Seed.Proof.EpochKept
import Seed.Statement.Epoch
import Seed.Proof.EpochTails
import Seed.Proof.Session
/-! # An epoch: the game with tails read at each call, and what the simulator reads of the tails -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}

/-- The tails as they are now. With fresh, the named view's tail at 0 is the session's fresh one. -/
def now (fresh : Bool) (z : w.seed.Draws Y) (s : w.seed.State) (r : w.seed.τ.Run) (u : R) (θ : Left R) : Left R :=
  (θ.1, fun x q => if fresh ∧ x = 0 ∧ q.1 = u then Setup.tail205 p (z.freshTail r (w.row u)) q.2
    else trueTails s r x q, θ.2.2)
/-- The game with the phase's simulator on the tails as they are now. -/
def hostNow (seeds fresh : Bool) (d : w.Draws Y Lb) : (x : w.Call Lb) → w.State Lb → x.Reply Y × w.State Lb
  | .seed x, σ => onSeed d.1 σ seeds x
  | .keys x, σ => match σ.named with
    | some (r, u, θ) => if Taken r σ θ x then
        (some (Game.reply (w := w.game (now fresh d.1 σ.seed r u θ)) d.2.1 σ.keys false x),
          { σ with keys := Game.step (w := w.game (now fresh d.1 σ.seed r u θ)) d.2.1 σ.keys false x }) else (none, σ)
    | none => (none, σ)
  | x, σ => host false seeds d x σ
def playNow (seeds fresh : Bool) (𝒜 : w.Adversary Y Lb) (E : Bool → Bool → Prop) : ℝ :=
  chance (hostNow seeds fresh) {} 𝒜 fun b d _ => E b d.2.2.2.1

/-- The game with fresh seeds and tail, which serves a key only on true squares. -/
def hostGate (d : w.Draws Y Lb) : (x : w.Call Lb) → w.State Lb → x.Reply Y × w.State Lb
  | .seal (.challenge l M₀ M₁), σ => if Served σ then host false false d (.seal (.challenge l M₀ M₁)) σ else (none, σ)
  | .seal (.verdict l b), σ => if Served σ then host false false d (.seal (.verdict l b)) σ else (none, σ)
  | x, σ => hostNow false true d x σ
def winGate (𝒜 : w.Adversary Y Lb) : ℝ := chance hostGate {} 𝒜 fun b d _ => b = d.2.2.2.1

/-- No honest round reads a true tail point: digits are posted only once the secret is set, and the simulator then has
tails of its own. -/
def Calm (τ : w.keys.State) : Prop := (τ.secret = none → τ.shift.tail = none ∧ ∀ j, (τ.mem j).last ≠ some .digits) ∧
  ∀ a, τ.secret = some (some a) → τ.shift.tail ≠ none
theorem calm_init (θ : Left R) : Calm (w.game θ).init := ⟨fun _ => ⟨rfl, fun _ => nofun⟩, nofun⟩
theorem Calm.step {θ : Left R} {e : w.keys.Draws} {τ : w.keys.State} (h : Calm τ) (x : w.keys.Call) :
    Calm (Game.step (w := w.game θ) e τ false x) := Game.Calm.step' (w := w.game θ) h x
/-- The simulator reads the tails at 0, at exposed parties and at a party that the call exposes. -/
theorem tail_read {θ θ' : Left R} {e : w.keys.Draws} {τ : w.keys.State} (h : Calm τ) (x : w.keys.Call)
    (hs : (∀ j, x ≠ .erase j) → τ.secret ≠ some none) (h1 : θ'.1 = θ.1) (h2 : θ'.2.2 = θ.2.2)
    (h3 : ∀ j, j = 0 ∨ j ∈ τ.exposed ∨ (x = .corrupt j ∧ j ∉ τ.wiped ∪ θ.1) → θ'.2.1 j = θ.2.1 j) :
    Game.reply (w := w.game θ') e τ false x = Game.reply (w := w.game θ) e τ false x ∧
      Game.step (w := w.game θ') e τ false x = Game.step (w := w.game θ) e τ false x := by
  obtain ⟨a, t, b⟩ := θ
  obtain ⟨a', t', b'⟩ := θ'
  dsimp only at h1 h2 h3
  subst h1 h2
  exact Game.tail_read (c := w.keys) h x hs fun j hj => h3 j (hj.imp_right (Or.imp_right fun d =>
    ⟨d.1, fun m => (mem_union.1 m).elim d.2.1 d.2.2⟩))
theorem barred_none {σ : w.State Lb} (h : σ.named = none) (x : w.seed.Call) :
    Barred σ x ↔ ∃ r v, x = .testTail r v := by
  simp only [Barred, h, Option.mem_def, reduceCtorEq, false_and, exists_false, and_false, or_false]
  cases x <;> simp
end Seed.Epoch.Frame
