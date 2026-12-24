import Seed.Proof.LazyEpochRealSimMiddle
/-! # Calls on objects under the simulator, with or without a planted key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.ER.Sim
open Classical Common Function Finset Seed.Phase Seed.Phase.Real Seed.Lz.Ph
open Seed.Keys Seed.KeysSim Seed.EpochReal Seed.EpochReal.World
variable {w : EpochReal.World} {D Q : Type} {P : Q → Type} {cells : Cells D} {v : Q → ℕ}
attribute [local irreducible] Ph.wide

abbrev Plant := (Fin 44 → Zp) × Keys.Vec × (Fin 205 → Zp)
def leftOf (pl : Option Plant) (T : Tails w.R) (n : Finset Zp × Finset Zp × w.R) : Left w.R :=
  (n.1, (pl.map fun p => Frame.withTail T n.2.2 p.2.2).getD T, n.2.1)
/-- The state on which a round runs. -/
def ready (x : w.Fixed) (z : (sim x).keys.Draws) (pl : Option Plant) (θ : Left w.R) (u : w.R) (τ : (sim x).keys.State)
    (j : Zp) (y : Inbox Zp w.keys.keys.τ) : (sim x).keys.State := match pl with
  | some p => Frame.plant (w := sim x) θ z τ u p.1 p.2.1 p.2.2 j y
  | none => Game.before (w := (sim x).game θ) z τ false j y
def keyStep (x : w.Fixed) (z : (sim x).keys.Draws) (pl : Option Plant) (T : Tails w.R) (c : (sim x).keys.Call)
    (σ : (sim x).State w.Lb) : Option c.Reply × (sim x).State w.Lb := match σ.named with
  | some n => if Frame.Taken σ c then match c with
      | .round j y => let τ := ready x z pl (leftOf pl T n) n.2.2 σ.keys j y
        (some ((Game.out (w := (sim x).game (leftOf pl T n)) z τ j y).map (·.2)),
          { σ with keys := Game.record (w := (sim x).game (leftOf pl T n)) z τ j y })
      | c => (some (Game.reply (w := (sim x).game (leftOf pl T n)) z σ.keys false c),
          { σ with keys := Game.step (w := (sim x).game (leftOf pl T n)) z σ.keys false c })
    else (none, σ)
  | none => (none, σ)
theorem host_keys (x : w.Fixed) (z : (sim x).Draws w.Lb) (T c σ) :
    Frame.host false z (.keys T c) σ = keyStep x z.1 none T c σ := by
  obtain ⟨_ | ⟨a, b, u⟩, τ, h⟩ := σ
  · rfl
  cases c <;> rfl
theorem keyHost_keys (x : w.Fixed) (e : (sim x).keys.Draws) (ω t o T c σ) :
    Frame.keyHost (Lb := w.Lb) e ω t o (.keys T c) σ = pure (keyStep x e (some (ω, t, o)) T c σ) := by
  obtain ⟨_ | ⟨a, b, u⟩, τ, h⟩ := σ
  · rfl
  cases c <;> rfl
theorem other (x : w.Fixed) (z pl T) (c : (sim x).keys.Call) (hc : (c matches .round .. | .secret) = false) (n τ h) :
    keyStep x z pl T c (up x ⟨some n, τ, h⟩) =
      (some (Game.reply (w := fixedGame w.kem x.1 (w.keys.game (leftOf pl T n))) z (τ.to _) false c),
        ⟨some n, Game.step (w := fixedGame w.kem x.1 (w.keys.game (leftOf pl T n))) z (τ.to _) false c, h⟩) := by
  cases c <;> first | exact if_pos trivial | cases hc

variable {x : D → w.Fixed} (hx : Held cells fun d => (x d).1) {z : D → w.keys.keys.Draws} (hz : Entries cells z)
  (ht : ∀ d d', (z d).flip = (z d').flip ∧ (z d).fresh = (z d').fresh) (pl : Option Plant)
include hx hz ht
attribute [local irreducible] Game.out Game.target in
theorem k_ready (θ : Left w.R) (u : w.R) (τ : w.keys.keys.State) (j y) :
    Knows cells (110 * (Ph.wide Zp * Ph.wide Zp))
      fun d => (ready (x d) ((z d).to _) pl θ u (τ.to _) j y).to w.keys.keys := by
  rcases pl with _ | p
  · exact k_before (w := w.keys.game θ) w.kem τ j y hx hz ht
  refine (k_out (w := w.keys.game θ) w.kem τ j y hx hz).of_fixes fun d d' e => ?_
  have t : Game.target (w := (sim (x d)).game θ) ((z d).to _) = Game.target (w := (sim (x d')).game θ) ((z d').to _) :=
    target_eq (w.keys.game θ) w.kem (x d).1 (x d').1 (ht d d')
  replace e : @Eq (Phase.Out Zp w.keys.keys.τ) (Game.out (w := (sim (x d)).game θ) ((z d).to _) (τ.to _) j y)
    (Game.out (w := (sim (x d')).game θ) ((z d').to _) (τ.to _) j y) := e
  unfold ready Frame.plant Game.before
  dsimp only
  rw [e]
  generalize Game.out (w := (sim (x d')).game θ) ((z d').to _) (τ.to _) j y = o
  rcases o with _ | ⟨m, o⟩
  · rfl
  simp only [Game.goOn, Game.move, t, apply_ite (Core.State.to · w.keys.keys)]
  rfl
theorem pays_lowered {B : (d : D) → (y : (sim (x d)).Call w.Lb) → (sim (x d)).State w.Lb →
      Prog Q P (y.Reply × (sim (x d)).State w.Lb)}
    (hB : ∀ d T c σ, B d (.keys T c) σ = pure (keyStep (x d) ((z d).to _) pl T c σ)) (T y σ) :
    Pays cells v (cost (Ph.isRound (w := KeysOpen.base w.keys)) (222 * (Ph.wide Zp * Ph.wide Zp)) 6 y)
      fun d => lowered (x d) (B d) T y σ := by
  have key : ∀ {β : Type} (c : (d : D) → (sim (x d)).keys.Call) (g : (d : D) → Option (c d).Reply → β) {n : ℕ},
      Knows cells n (fun d => (g d (keyStep (x d) ((z d).to _) pl T (c d) (up _ σ)).1,
        dn (keyStep (x d) ((z d).to _) pl T (c d) (up _ σ)).2)) → Pays cells v n fun d => (fun r => (r.1, dn r.2)) <$>
          (g d <$> KeysOpen.ask (Lb := w.Lb) w.kem (x d).1 T (c d)).serve (B d) (up _ σ) := fun c g n h => by
    simp only [serve_map, KeysOpen.ask, serve_call, hB, map_pure]
    exact h.pays
  obtain ⟨n, τ, h⟩ := σ
  rcases y with (j | j | ⟨j, y⟩ | t) | (⟨r, i, s⟩ | a | a | ⟨m, i⟩ | _) | ⟨r, b, i, j, κ⟩ | ⟨r, b, i, a⟩
  · refine key (fun _ => .corrupt j) _ ((knows_const ()).of_fixes fun d d' _ => ?_)
    rcases n with _ | n
    · rfl
    rw [other _ _ _ _ _ rfl, other _ _ _ _ _ rfl]
    exact congrArg (fun s => ((), (⟨some n, s, h⟩ : Plain w)))
      (step_other (w := w.keys.game (leftOf pl T n)) w.kem τ j (x d).1 (x d').1 (z d) (z d')).1
  · refine key (fun _ => .erase j) _ ((knows_const ()).of_fixes fun d d' _ => ?_)
    rcases n with _ | n
    · rfl
    rw [other _ _ _ _ _ rfl, other _ _ _ _ _ rfl]
    rfl
  · refine key (fun _ => .round j y) _ ?_
    rcases n with _ | n
    · exact knows_const (none, (⟨none, τ, h⟩ : Plain w))
    by_cases hs : τ.secret ≠ some none
    · let g (s : w.keys.keys.State) (d : D) : Option (Option (Post Zp w.keys.keys.τ)) × w.keys.keys.State :=
        ((Game.out (w := fixedGame w.kem (x d).1 (w.keys.game (leftOf pl T n))) ((z d).to _) (s.to _) j y).map (·.2),
          (Game.record (w := fixedGame w.kem (x d).1 (w.keys.game (leftOf pl T n))) ((z d).to _) (s.to _) j y).to _)
      refine Knows.mono (a := 110 * (Ph.wide Zp * Ph.wide Zp) + 112 * (Ph.wide Zp * Ph.wide Zp))
        (((k_ready hx hz ht pl (leftOf pl T n) n.2.2 τ j y).bind (f := g)
          fun s => k_record (w := w.keys.game (leftOf pl T n)) w.kem s j y hx hz).of_fixes fun d d' e => ?_)
        (by simp only [cost, Ph.isRound, if_true]; omega)
      have e' : ∀ d, keyStep (x d) ((z d).to _) pl T (.round j y) (up _ ⟨some n, τ, h⟩) = _ := fun d => if_pos hs
      rw [e', e']
      exact congrArg (fun s => (s.1, (⟨some n, s.2, h⟩ : Plain w))) e
    · refine (knows_const ()).of_fixes fun d d' _ => ?_
      have e' : ∀ d, keyStep (x d) ((z d).to _) pl T (.round j y) (up _ ⟨some n, τ, h⟩) = _ := fun d => if_neg hs
      rw [e', e']
      rfl
  · refine key (fun _ => .fix t) _ ((knows_const ()).of_fixes fun d d' _ => ?_)
    rcases n with _ | n
    · rfl
    rw [other _ _ _ _ _ rfl, other _ _ _ _ _ rfl]
    exact congrArg (fun s => ((), (⟨some n, s, h⟩ : Plain w)))
      ((step_other (w := w.keys.game (leftOf pl T n)) w.kem τ 0 (x d).1 (x d').1 (z d) (z d')).2 t)
  · refine key (fun _ => .coins r i s) _ ?_
    rcases n with _ | n
    · exact knows_const (0, (⟨none, τ, h⟩ : Plain w))
    simp only [fun d => other (x d) ((z d).to _) pl T (.coins r i s) rfl]
    exact ((k_coins (w := w.keys.game (leftOf pl T n)) w.kem τ hx hz r i s).map
      fun a => (a.getD 0, (⟨some n, τ, h⟩ : Plain w))).mono (show 4 ≤ 6 by omega)
  · exact (((hx.key a).map (·, (⟨n, τ, h⟩ : Plain w))).mono (show 1 ≤ 6 by omega)).pays
  · exact (((hx.coins a).map (·, (⟨n, τ, h⟩ : Plain w))).mono (show 1 ≤ 6 by omega)).pays
  · refine key (fun d => .coins (m, fun _ => none) i ((x d).1.1 m i)) _ ?_
    rcases n with _ | n
    · exact knows_const (none, (⟨none, τ, h⟩ : Plain w))
    simp only [fun d => other (x d) ((z d).to _) pl T (.coins (m, fun _ => none) i ((x d).1.1 m i)) rfl]
    exact ((hx.seed m i).bind (f := fun s d => ((Game.reply (w := fixedGame w.kem (x d).1
      (w.keys.game (leftOf pl T n))) ((z d).to _) (τ.to _) false (.coins (m, fun _ => none) i s)).map fun _ => s,
        (⟨some n, τ, h⟩ : Plain w))) fun s => (k_coins (w := w.keys.game (leftOf pl T n)) w.kem τ hx hz _ i s).map
          fun a => (a.map fun _ => s, (⟨some n, τ, h⟩ : Plain w))).mono (show 1 + 4 ≤ 6 by omega)
  · exact pays_pure (none, (⟨n, τ, h⟩ : Plain w))
  · refine key (fun _ => .hashStream r b i j κ) _ ?_
    rcases n with _ | n
    · exact knows_const (0, (⟨none, τ, h⟩ : Plain w))
    simp only [fun d => other (x d) ((z d).to _) pl T (.hashStream r b i j κ) rfl]
    exact (k_stream (w := w.keys.game (leftOf pl T n)) w.kem τ hx hz r b i j κ).map
      fun a => (a.getD 0, (⟨some n, τ, h⟩ : Plain w))
  · refine key (fun _ => .hashWeigh r b i a) _ ?_
    rcases n with _ | n
    · exact knows_const (choice inferInstance, (⟨none, τ, h⟩ : Plain w))
    simp only [fun d => other (x d) ((z d).to _) pl T (.hashWeigh r b i a) rfl]
    exact ((hz.weigh r b i a).map fun a => (a, (⟨some n, τ, h⟩ : Plain w))).mono (show 1 ≤ 6 by omega)
end Seed.Lz.ER.Sim
