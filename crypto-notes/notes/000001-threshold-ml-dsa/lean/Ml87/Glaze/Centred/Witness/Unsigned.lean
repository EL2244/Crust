import Ml87.Glaze.Centred.Game.Proof.Engine.Through
import Ml87.Glaze.Centred.Statement.Joined
-- A copy of `Glaze.Centred.Witness.Unsigned` at the constants of ML-DSA-87.
/-! # The game of key generation on the engine can be won -/
noncomputable section
namespace Glaze.Game.Generated.Control
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Prog Function Classical JointTest OnEngine
open Glaze.Game.All.Control (one_le noAsk_constants w0)
open Finset hiding image
open MoulinUnaided.EngineWire
variable {Γ : Setting} (π : Coined) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (n : Numbers) (Qr R R₀ cap : ℕ) (Φ : Suite (setup Γ ∅ cap))
/-- The game with no corrupt party. -/
abbrev played := Engined.rest (Γ := Γ) π D test ∅ n Qr R R₀ cap
/-- A program on the oracles, as an adversary on real messages. -/
def lift {α : Type} (p : Prog (Hash₀ π Γ) (Hashes₀ π Γ) α) : Prog (MoulinUnaided.EngineWire.Move (played π D test n Qr R R₀ cap).face Φ) MoulinUnaided.EngineWire.Move.Reply α :=
  p.via fun z => .ask (MoulinUnaided.EngineWire.Move.base (F := (played π D test n Qr R R₀ cap).face) (Γ := Φ) (.inl (.oracle z))) fun r : Option (Hashes₀ π Γ z) =>
    .ret (r.getD (laws₀ z).support_nonempty.some)
theorem through {α : Type} (p : Prog (Hash₀ π Γ) (Hashes₀ π Γ) α) (ρ s W w st) :
    (Prod.fst <$> (lift π D test n Qr R R₀ cap Φ p).serve (wire OnWire.limits W) w).serve (MoulinUnaided.EngineWire.below ρ s ((played π D test n Qr R R₀ cap).after layout)) st =
      (p.via fun y => .ask (Sum.inl y) .ret : Open ((played π D test n Qr R R₀ cap).after layout) Φ α) >>= fun a => pure (a, st) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask z k ih =>
    have one : MoulinUnaided.EngineWire.below (Γ := Φ) ρ s ((played π D test n Qr R R₀ cap).after layout) (.inl (.base (.inl (.oracle z)))) st =
        Prog.ask (Sum.inl z) fun v : Hashes₀ π Γ z => .ret (some v, st) := by
      simp only [MoulinUnaided.EngineWire.below, parties, Moulin.Engine.answer]
      rw [if_pos (by rfl)]
      rfl
    show (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s ((played π D test n Qr R R₀ cap).after layout) (.inl (.base (.inl (.oracle z)))) st).bind _ = _
    rw [one]
    exact congrArg (Prog.ask (Sum.inl z)) (funext fun v => ih v)
theorem pass {β : Type} (K : Moulin.Engine.After (played π D test n Qr R R₀ cap).face (Claimed π.toPrimitives Γ)) (q : Prog K.Z K.V β) (f : β → Open K Φ Prop) (g T)
    (hf : ∀ b ∈ (fixed g q).support, fixed g (Prod.fst <$> (toPrf K (f b)).serve (Common.Channels.underKeys Φ.F) T) = .pure True) :
    fixed g (Prod.fst <$> (toPrf K ((q.via fun y => .ask (.inl y) .ret) >>= f)).serve (Common.Channels.underKeys Φ.F) T) = .pure True := by
  have : ∀ q : Prog K.Z K.V β, fixed g (Prod.fst <$> (toPrf K ((q.via fun y => .ask (.inl y) .ret) >>= f)).serve (Common.Channels.underKeys Φ.F) T) =
      (fixed g q).bind fun b => fixed g (Prod.fst <$> (toPrf K (f b)).serve (Common.Channels.underKeys Φ.F) T) := by
    intro q
    induction q with
    | ret a => exact Eq.symm (PMF.pure_bind a fun b => fixed g (Prod.fst <$> (toPrf K (f b)).serve (Common.Channels.underKeys Φ.F) T))
    | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask z k ih => exact ih _
  rw [this, ← PMF.bind_const (fixed g q) (PMF.pure True)]
  ext a
  simp only [PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ (fixed g q).support
  · rw [hf b hb]
  · have z : fixed g q b = 0 := by simpa [PMF.mem_support_iff] using hb
    simp [z]
def hashed (b : Bytes) : Prog (Hash₀ π Γ) (Hashes₀ π Γ) Out := call (R := Hashes₀ π Γ) (.inl (.inl (.inl (.inl b))))
/-- Signs under `t = 0` with four calls, for a record of zeros. -/
def signer [Inhabited π.sig.Sig] : Prog (Hash₀ π Γ) (Hashes₀ π Γ) (Claimed π.toPrimitives Γ) := do
  let A : Mat ← call (R := Hashes₀ π Γ) (.inl (.inr (.matrix 0)))
  let mu ← digest (hashed π) (Public.pk ((0, A), 0)) []
  let y ← hashed π (mu ++ w1Encode 0)
  pure (⟨0, 0, 0, 0, 0, 0⟩, default, [], ⟨take 64 y, 0, fun _ => false⟩)
/-- **Control: if each identity signature passes, the network forges for certain** in the game of `Engined.OnMessages`, with no run at all. -/
def Unsigned : Prop := ∀ (Γ : Setting) (π : Coined) [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test n Qr R R₀ cap (Φ : Suite (setup Γ ∅ cap)) r, (∀ k m s, π.checks k m s) →
  Engined.forgery (n := n) (Qr := Qr) (R := R) (R₀ := R₀) r (fun _ => lift π D test n Qr R R₀ cap Φ (signer π)) = 1
theorem each_pure {Q β : Type} {R : Q → Type} : ∀ (m : ℕ) (f : Fin m → β), each (M := Prog Q R) m (fun l => pure (f l)) = pure f
  | 0, f => congrArg Prog.ret (funext fun i => i.elim0)
  | m + 1, f => by
    simp only [each]; rw [each_pure m fun i => f i.succ]; exact congrArg Prog.ret (Fin.cons_self_tail f)
theorem map_mem {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (k : α → β) (b) (h : b ∈ (fixed g (k <$> p)).support) : ∃ a, b = k a := by
  induction p with
  | ret a => exact ⟨a, (PMF.mem_support_pure_iff ..).1 h⟩
  | draw l c ih => obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih x h
  | ask z c ih => exact ih _ h
set_option maxRecDepth 8000 in
theorem win [Inhabited π.sig.Sig] (all : ∀ k m s, π.checks k m s) (g : (z : Hash₀ π Γ) → Hashes₀ π Γ z) (c : Config (scheme₀ π D test)) (hc : c.log.events = [])
    (f) (hf : f ∈ (fixed g (signer π)).support) : fixed g (forged₀ R f c) = .pure True := by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hf
  unfold forged₀ forgedOn
  simp only [each_pure]
  refine congrArg PMF.pure (eq_true ⟨⟨⟨?_, ?_⟩, ?_⟩, fun _ => all .., ?_, fun i run r st => ?_⟩)
  · show size (centred (0 : Common.Vec 7 Fq)) < _
    have : centred (0 : Common.Vec 7 Fq) = 0 := by funext i; simp [centred]
    rw [this]; simp [size]
  · exact congrArg (fun w => take 64 (g (.inl (.inl (.inl (.inl (_ ++ w1Encode w))))))) (w0 (_, _) _).symm
  · show Common.weight (fun _ => false) ≤ 75
    simp [Common.weight]
  · simp [numbered, log₅, hc]
  · obtain ⟨_, _, st⟩ := st
    simp [log₅, hc] at st
theorem start (g b) (hb : b ∈ (fixed g ((played π D test n Qr R R₀ cap).after layout).init).support) : b.2.1.log.events = [] := by
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ (fixed g (played π D test n Qr R R₀ cap).init).support, b = (a.1, a.2, []) := by
    have e : fixed g ((played π D test n Qr R R₀ cap).after layout).init = (fixed g (played π D test n Qr R R₀ cap).init).bind fun a => .pure (a.1, a.2, []) :=
      Common.Channels.Witness.fixed_bind g _ _
    rw [e] at hb
    obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
    exact ⟨a, ha, (PMF.mem_support_pure_iff ..).1 hb⟩
  obtain ⟨x, rfl⟩ := map_mem g _ _ a ha
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
attribute [local irreducible] MoulinUnaided.EngineWire.constants signer forged₀ in
theorem wins [Inhabited π.sig.Sig] (all : ∀ k m s, π.checks k m s) (r : ℕ) :
    Engined.forgery (n := n) (Qr := Qr) (R := R) (R₀ := R₀) r (fun _ => lift π D test n Qr R R₀ cap Φ (signer π)) = 1 := by
  unfold Engined.forgery OnWire.chance Env.Pr
  rw [ENNReal.toReal_eq_one_iff]
  refine le_antisymm (PMF.coe_le_one _ _) (one_le _ _ fun g => ?_)
  unfold OnWire.openGame MoulinUnaided.EngineWire.toPrf
  refine All.Control.front _ noAsk_constants _ _ _ _ g fun s => ?_
  refine pass π D test n Qr R R₀ cap Φ _ _ _ g _ fun b hb => ?_
  have ha := start π D test n Qr R R₀ cap g b hb
  obtain ⟨i, c, tt⟩ := b
  unfold OnWire.wired
  dsimp only
  erw [through, LawfulMonad.bind_assoc]
  refine pass π D test n Qr R R₀ cap Φ _ _ _ g _ fun f hf => ?_
  refine pass π D test n Qr R R₀ cap Φ _ (((played π D test n Qr R R₀ cap).after layout).last f (c, tt)) (fun b => pure (b = true)) g _ fun b hb => ?_
  have h3 : fixed g (((played π D test n Qr R R₀ cap).after layout).last f (c, tt)) = .pure true :=
    (Common.Channels.Witness.fixed_map g (win π D test R all g c ha f hf) fun p : Prop => @decide p (Classical.propDecidable p)).trans
      (congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) trivial))
  rw [h3] at hb
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
  exact congrArg PMF.pure (eq_true rfl)
theorem unsigned : Unsigned := fun _ π _ D test n Qr R R₀ cap Φ r all => wins π D test n Qr R R₀ cap Φ all r

end Glaze.Game.Generated.Control
