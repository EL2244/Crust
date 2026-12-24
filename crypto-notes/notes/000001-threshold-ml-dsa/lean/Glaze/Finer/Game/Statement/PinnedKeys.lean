import Glaze.Finer.Game.Statement.WiredEngine
import Glaze.Finer.Game.Statement.Pinned
-- A copy of `Glaze.Game.Statement.PinnedKeys` for cells of 11 bits and more signers.
/-! # Glaze with key generation: the games are pinned

The claims of `Statement/Pinned` for the games of `ClosedKeys`, `ClosedWired` and `ClosedEngine`. The win is read in each state, after any key generations, sessions and approvals. -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical Generated
open Finset hiding image
open OnEngine (setup)
variable {Γ : Setting}

/-- After each log, the model lets a party start key generation within its cap, and lets each other command through. It lets each message through but one of a session under a key whose caps leave no room. -/
def Lets {τ : Types} {O K : Type} {RO : O → Type} {𝒮 : Scheme τ O RO} (M : Model 𝒮) (session : 𝒮.In → Option (K × In₂ Γ)) (runs : τ.Id → ℕ) (Qa Qs Qr : ℕ) : Prop := ∀ w i run,
  (∀ t, (t matches .keygen .. → w.events.countP (fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false) < runs i) → M.allows w i run (.inl t)) ∧
  ∀ x, (∀ y ∈ session x, Room Qa Qs Qr (fun f => asked (fun x' => (session x').elim 0 fun y' => if y'.1 = y.1 then f y'.2 else 0) w) y.2) → M.allows w i run (.inr x)
/-- The key of an identifier, as all parties hold it. -/
def held (x : Ident Γ.ρ) : Holding (types₅ Γ) := ⟨x.k.pk, Γ.ρ.T, univ, 0⟩
/-- Honest parties opened their coins on at most `R` views of step 1. -/
def FewViews {O : Type} {RO : O → Type} {𝒮 : Scheme (types₅ Γ) O RO} (said : 𝒮.Out → Said₅ Γ) (R : ℕ) (w : Log 𝒮) : Prop := ∃ V : Finset (Generated.Entries Γ.ρ), #V ≤ R ∧
  ∀ i run x y notes t b, .step i run x y notes ∈ w.events → said y = .signed (.inl (t, b)) → t.length = 3 → t.step 1 ∈ V

/-- **The game of `ClosedKeys`**, over ideal signatures and channels. -/
def Keys : Prop := ∀ (Γ : Setting) test (n : Numbers) Qr R R₀, let M := model₅ Γ test True R₀ n.Qa n.Qs Qr
  (∀ C A, generated test C n Qr R R₀ A = (world₃ Γ).Pr (aside Ora₅.law (M.game C (forged R) A))) ∧
  (∀ (g : Config (scheme₅ Γ test)) x m σ, (∀ l, .inr x ∈ g.shared.signed l) → FewViews id R g.log →
    forged R (x, m, σ) g = (· ∧ Unasked g.log (held x) m) <$> accepts (fun b => call (R := Hashes₅ Γ) (.inl (.inl b))) 55 x.k.pk m σ) ∧
  Lets M (fun | .session x y => some (x, y.1) | _ => none) (fun _ => R₀) n.Qa n.Qs Qr ∧
  ∀ f l, Counted₅ (Γ := Γ) (test := test) n (fun _ => making f l) ↔ l.countP (· matches .oracle _) ≤ n.q ∧ l.countP (· matches .step .. | .ideal _ (.coins ..)) ≤ n.qM

variable {π : Suite Γ.ρ} {test : Pair → Prop}
def hash₆ (b : Bytes) : Prog (Hash₆ Γ) (Hashes₆ Γ) Out := call (R := Hashes₆ Γ) (.inl (.inl (.inl b)))
/-- The win on real signatures, at the cap `R` on views. -/
abbrev win₆ (R : ℕ) : Goal (scheme₆ π test) (Generated.Claimed π) := forgedOn (fun _ vk m s => pure (π.checks vk m s)) R
/-- Sends `x` to party `i`, has it approve `m'` under a key with `t = 0`, and signs `m` if `x` was served. -/
def probe₆ [Inhabited π.sig.Sig] (i : Party Γ.ρ) (x : In₆ π) (tag : Tag Γ.ρ) (m' m : Bytes) : Adversary (scheme₆ π test) (Generated.Claimed π) := let z : Ident Γ.ρ := ⟨fun _ => {}, 0, 0, 0⟩
  probing i x (fun _ => ⟨held z, univ, m', z, tag⟩) m fun _ m => (z, default, m, ·) <$> zeroSigned hash₆ z.k.pk m
/-- The caps leave room for `x` as a first message. -/
def First (n : Numbers) (Qr : ℕ) : In₆ π → Prop | .session _ y => Room n.Qa n.Qs Qr (fun _ => 0) y.1 | _ => True
/-- **The game of `ClosedWired`**, on signatures and a KEM. The probe runs if each identity signature passes. -/
def Wired : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test (n : Numbers) Qr R R₀, let M : Model (scheme₆ π test) := modelOn test _ _ _ R₀ n.Qa n.Qs Qr
  (∀ C A, generated₆ test C n Qr R R₀ A = M.adv (.random laws₆) C (win₆ R) A) ∧
  (∀ (g : Config (scheme₆ π test)) x sigs m σ, (∀ l, π.checks (g.shared.keys l).1 (π.text (l, .inr x)) (sigs l)) → FewViews (𝒮 := scheme₆ π test) (·.1) R g.log →
    win₆ R (x, sigs, m, σ) g = (· ∧ Unasked g.log (held x) m) <$> accepts hash₆ 55 x.k.pk m σ) ∧
  Lets M (fun | .session x y => some (x, y.1) | _ => none) (fun _ => R₀) n.Qa n.Qs Qr ∧
  (∀ C i x tag m' m, (∀ k m s, π.checks k m s) → 2 ≤ R → i ∉ C → generated₆ test C n Qr R R₀ (probe₆ (π := π) i x tag m' m) = if First n Qr x ∧ m' ≠ m then 1 else 0) ∧
  ∀ f l, Counted₆ (π := π) (test := test) n (fun _ => making f l) ↔ l.countP (· matches .oracle _) ≤ n.q ∧ l.countP (· matches .step .. | .ideal _ (.coins ..)) ≤ n.qM
/-- **The game of `ClosedEngine`**, on real messages. All moves but calls of the ideal coins are answered as in the game of `Wired`, from the same start, and the win has no clause on views. -/
def Messages : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test C cap (n : Numbers) Qr R₀ (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r,
  let R (w : Log (scheme₆ π test)) := #(numbered (unsigned w)); let wins A := Engined.forgeryW (n := n) (Qr := Qr) (R := R) (R₀ := R₀) (Φ := Φ) r (Engined.lifted A)
  (∀ A, (∀ x, Within (! · matches .ideal _ (.coins ..)) (A x)) →
    wins A = (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).adv (.random laws₆) C (fun a g => win₆ (R g.log) a g) A) ∧
  (∀ (g : Config (scheme₆ π test)) x sigs m σ, (∀ l, π.checks (g.shared.keys l).1 (π.text (l, .inr x)) (sigs l)) →
    win₆ (R g.log) (x, sigs, m, σ) g = (· ∧ Unasked g.log (held x) m) <$> accepts hash₆ 55 x.k.pk m σ) ∧
  (∀ i x tag m' m, (∀ k m s, π.checks k m s) → i ∉ C → wins (probe₆ i x tag m' m) = if First n Qr x ∧ m' ≠ m then 1 else 0) ∧
  ∀ f l, (∀ x ∈ l, Nonempty x.Reply) → (Engined.CountedW (π := π) (test := test) (n := n) (Qr := Qr) (R := R) (R₀ := R₀) (Φ := Φ) (fun _ => making f l) ↔
    l.countP (· matches .base (.inl (.oracle _))) ≤ n.q ∧ l.countP (! · matches .base (.inl (.oracle _)) | .G _) ≤ n.qM / 2)
/-- **A session of the engine reaches the parties.** The protocol takes each pass, and the shares of a session with an honest member are stored under a loaded key and a new name, for its set and its blocks. -/
def Stores : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test C cap n Qr R R₀, let K := Engined.rest π test C cap n Qr R R₀
  (∀ a b, K.takes a b) ∧ ∀ w e (g : K.σ) i, w.1 ∈ g.shared.live → (g.shared.coins w.1).coins w.2 = none → (Moulin.Engine.honest e.t.old).head? = some i →
    ∃ g' p, K.enter w e g = pure ((), g') ∧ g'.log = g.log ∧ g'.state = g.state ∧ (g'.shared.coins w.1).coins w.2 = some p ∧ p.set = e.t.old ∧ p.blocks = OnEngine.blocks e.t ∧
      p.shares = some fun k j => OnEngine.coinAt (e.shares j) k

end Glaze.Game.Pinned
