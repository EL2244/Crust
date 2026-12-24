import Ml87.Glaze.Centred.Game.Statement.All
import Ml87.Glaze.Centred.Game.Witness.Forged
import Ml87.Glaze.Common.Channels.Witness.Relay
-- A copy of `Glaze.Centred.Game.Proof.Engine.Through` at the constants of ML-DSA-87.
/-! # A forger that calls oracles alone passes the real network unchanged -/
noncomputable section
namespace Glaze.Game.All.Control
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Prog Function Classical JointTest OnEngine All
open Finset hiding image
theorem in_fixed {Q α : Type} {R : Q → Type} (ν : (x : Q) → PMF (R x)) (p : Prog Q R α) : ∀ T, ∀ r ∈ (lawWith (Env.random ν).answer p T).support,
    (∀ z v, T z = some v → r.2 z = some v) ∧ ∀ g : (x : Q) → R x, (∀ z v, r.2 z = some v → g z = v) → r.1 ∈ (fixed g p).support := by
  induction p with
  | ret a => intro T r hr; simp only [lawWith, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨fun _ _ h => h, fun g _ => by simp [fixed]⟩
  | draw l k ih =>
    intro T r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(ih b T r hr).1, fun g hg => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b T r hr).2 g hg⟩⟩
  | ask x k ih =>
    intro T r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have key : y.2 x = some y.1 ∧ ∀ z v, T z = some v → y.2 z = some v := by
      simp only [Env.random] at hy
      split at hy
      · rename_i v e; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ⟨e, fun _ _ h => h⟩
      · rename_i e
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        refine ⟨Function.update_self (β := fun z => Option (R z)) x (some v) T, fun z w h => ?_⟩
        by_cases c : z = x
        · subst c; rw [e] at h; cases h
        · exact (Function.update_of_ne (β := fun z => Option (R z)) c (some v) T).trans h
    obtain ⟨a, b⟩ := ih y.1 y.2 r hr
    refine ⟨fun z v h => a z v (key.2 z v h), fun g hg => ?_⟩
    have : g x = y.1 := hg x _ (a x _ key.1)
    simp only [fixed, this]; exact b g hg
theorem one_le {Q : Type} {R : Q → Type} (ν : (x : Q) → PMF (R x)) (p : Prog Q R Prop) (h : ∀ g, fixed g p = .pure True) :
    1 ≤ (Env.random ν).law p True := by
  refine le_of_eq ((PMF.apply_eq_one_iff _ _).2 ?_).symm
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun a ha => ?_⟩
  · obtain ⟨a, ha⟩ := ((Env.random ν).law p).support_nonempty
    have ha' := ha
    simp only [Env.law, Env.random, PMF.pure_bind] at ha
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    have := (in_fixed ν p _ r hr).2 (fun z => (r.2 z).getD (ν z).support_nonempty.some) (fun z v e => by simp [e])
    rw [h, PMF.mem_support_pure_iff] at this
    rwa [this] at ha'
  · simp only [Env.law, Env.random, PMF.pure_bind] at ha
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    have := (in_fixed ν p _ r hr).2 (fun z => (r.2 z).getD (ν z).support_nonempty.some) (fun z v e => by simp [e])
    rwa [h, PMF.mem_support_pure_iff] at this
theorem w0 (a : Rho × Mat) (c : Fin 256 → ℤ) : (fun i => useHint false (((PK.of a 0).A.app 0 - scale c fun i => (((PK.of a 0).t1 i).val * 2 ^ 13 : Fq)) i)) = 0 := by
  funext i
  simp [PK.of, high_form, modpm, Mat.app, ringMul, scale, useHint_form, decompose_form]

section
variable {Q Q' Q'' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
def NoAsk : Prog Q R α → Prop | .ret _ => True | .draw _ k => ∀ b, NoAsk (k b) | .ask .. => False
theorem NoAsk.bind {p : Prog Q R α} (hp : NoAsk p) {f : α → Prog Q R β} (hf : ∀ a, NoAsk (f a)) : NoAsk (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask => exact hp.elim
theorem noAsk_via (p : Prog Q R α) (h : (x : Q) → Prog Q' R' (R x)) (hh : ∀ x, NoAsk (h x)) : NoAsk (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact (hh x).bind ih
theorem front (p : Prog Q R β) (hp : NoAsk p) (f : β → Prog Q R Prop) (h : (x : Q) → Prog Q' R' (R x))
    (k : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (T : σ) (g) (hf : ∀ b, fixed g (Prod.fst <$> ((f b).via h).serve k T) = .pure True) :
    fixed g (Prod.fst <$> ((p >>= f).via h).serve k T) = .pure True := by
  induction p with
  | ret a => exact hf a
  | draw l c ih =>
    show l.bind (fun b => fixed g (Prod.fst <$> ((c b >>= f).via h).serve k T)) = _
    rw [funext fun b => ih b (hp b)]; exact PMF.bind_const ..
  | ask => exact hp.elim
end
theorem noAsk_constants {G : Moulin.Engine.Setup} {Q : Type} {R : Q → Type} : NoAsk (MoulinUnaided.EngineWire.constants (G := G) (Q := Q) (R := R)) := by
  unfold MoulinUnaided.EngineWire.constants Moulin.Engine.draws
  generalize ofCoins (Moulin.Engine.crs (G := G)) = p
  exact (noAsk_via _ _ fun | .hash _ => trivial | .gauss .. => fun _ => trivial | .pick _ => fun _ => trivial).bind fun _ _ => trivial
section
open MoulinUnaided.EngineWire
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) {C : Finset (Party Γ.ρ)} {R : ℕ} (Φ : Suite (setup Γ C R))
/-- A program on the oracles, as moves on real messages. -/
def lift {α : Type} (p : Prog P.O P.RO α) : Prog (MoulinUnaided.EngineWire.Move (rest C R M).face Φ) MoulinUnaided.EngineWire.Move.Reply α :=
  p.via fun z => .ask (MoulinUnaided.EngineWire.Move.base (F := (rest C R M).face) (Γ := Φ) (.inl (.oracle z))) fun r : Option (P.RO z) =>
    .ret (r.getD (P.ν z).support_nonempty.some)
theorem through {α : Type} (p : Prog P.O P.RO α) (ρ s W w st) :
    (Prod.fst <$> (lift M Φ p).serve (wire OnWire.limits W) w).serve (MoulinUnaided.EngineWire.below ρ s ((rest C R M).after layout)) st =
      (p.via fun y => .ask (Sum.inl y) .ret : Open ((rest C R M).after layout) Φ α) >>= fun a => pure (a, st) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask z k ih =>
    have one : MoulinUnaided.EngineWire.below (Γ := Φ) ρ s ((rest C R M).after layout) (.inl (.base (.inl (.oracle z)))) st =
        Prog.ask (Sum.inl z) fun v : P.RO z => .ret (some v, st) := by
      simp only [MoulinUnaided.EngineWire.below, parties, Moulin.Engine.answer]
      rw [if_pos (by rfl)]
      rfl
    show (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s ((rest C R M).after layout) (.inl (.base (.inl (.oracle z)))) st).bind _ = _
    rw [one]
    exact congrArg (Prog.ask (Sum.inl z)) (funext fun v => ih v)
theorem pass {β : Type} (K : Moulin.Engine.After (rest C R M).face (Forgery (types Γ))) (q : Prog K.Z K.V β) (f : β → Open K Φ Prop) (g T b)
    (hq : fixed g q = .pure b) (hf : fixed g (Prod.fst <$> (toPrf K (f b)).serve (Common.Channels.underKeys Φ.F) T) = .pure True) :
    fixed g (Prod.fst <$> (toPrf K ((q.via fun y => .ask (.inl y) .ret) >>= f)).serve (Common.Channels.underKeys Φ.F) T) = .pure True := by
  have : ∀ q : Prog K.Z K.V β, fixed g (Prod.fst <$> (toPrf K ((q.via fun y => .ask (.inl y) .ret) >>= f)).serve (Common.Channels.underKeys Φ.F) T) =
      (fixed g q).bind fun b => fixed g (Prod.fst <$> (toPrf K (f b)).serve (Common.Channels.underKeys Φ.F) T) := by
    intro q
    induction q with
    | ret a => exact Eq.symm (PMF.pure_bind a fun b => fixed g (Prod.fst <$> (toPrf K (f b)).serve (Common.Channels.underKeys Φ.F) T))
    | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask z k ih => exact ih _
  rw [this, hq, PMF.pure_bind, hf]
attribute [local irreducible] MoulinUnaided.EngineWire.constants in
/-- A forger that calls oracles alone wins for certain on real messages, if it does so on each table. -/
theorem sure (r : ℕ) (p : (rest C R M).I → Prog P.O P.RO (Forgery (types Γ)))
    (h : ∀ g, ∃ i c f, fixed g (rest C R M).init = .pure (i, c) ∧ fixed g (p i) = .pure f ∧ fixed g ((rest C R M).last f c) = .pure true) :
    OnWire.forgery r (fun x => lift M Φ (p x.1)) = 1 := by
  unfold OnWire.forgery OnWire.chance Env.Pr
  rw [ENNReal.toReal_eq_one_iff]
  refine le_antisymm (PMF.coe_le_one _ _) (one_le _ _ fun g => ?_)
  obtain ⟨i, c, f, h1, h2, h3⟩ := h g
  unfold OnWire.openGame MoulinUnaided.EngineWire.toPrf
  refine front _ noAsk_constants _ _ _ _ g fun s => ?_
  refine pass M Φ _ _ _ g _ (i, c, []) (Common.Channels.Witness.fixed_map g h1 _) ?_
  unfold OnWire.wired
  dsimp only
  erw [through, LawfulMonad.bind_assoc]
  refine pass M Φ _ _ _ g _ f h2 ?_
  exact pass M Φ _ (((rest C R M).after layout).last f (c, [])) (fun b => pure (b = true)) g _ true h3 (congrArg PMF.pure (eq_true rfl))
end

end Glaze.Game.All.Control
