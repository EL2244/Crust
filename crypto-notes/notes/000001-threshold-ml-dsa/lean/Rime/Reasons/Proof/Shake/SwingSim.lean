import Rime.Proof.Shake.SwingSim
import Rime.Reasons.Proof.Shake.SwingMove
import Rime.Reasons.Proof.Shake.TurnSim
open Common.Hop Rime.Model Rime.Reasons Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime.Shake.Swing
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret bind_true fixed_run chance_on calls_add calls_each)
open Shared.Games.Roster.Core.Sim (lawWith_map lawWith_via avg_mono)
open Rime.Model.Sim (nested val_aside val_bind val_map val_serve lazy_mono val_zero)
open scoped ENNReal
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
variable (S : Coded (code w).L VK σ) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (g : (z : Ground) → GroundAns (code w) z)
namespace Shown
def down' : (y : Hash ⊕ Model.Move ρ (marked W₀ lab σ)) → All ρ (marked W₀ lab σ) →
    PMF (Two (Ans (code w).L) (Told ShownValues) y × All ρ (marked W₀ lab σ))
  | .inl z, s => .pure (g (.inl z), s) | .inr y, s => fixed g (flat (code w) use y s)
def up' : (y : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → (Fin ρ.n → Key) × All ρ (marked W₀ lab σ) →
    Prog Ground (GroundAns (code w)) (Shown.Mid ρ (marked W₀ lab σ) σ (code w).L y × (Fin ρ.n → Key) × All ρ (marked W₀ lab σ))
  | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> flat (code w) use y s.2
  | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else hashes (code w) (S.sign (s.1 j) y.1 y.2 rnd)
theorem law_called' (p : Code (code w).L α) (t) :
    lawWith (Sim.bare (down' use g)) (Shown.called p) t = (fixed (fun z => g (.inl z)) p).map (·, t) :=
  lawWith_via (Sim.bare (down' use g)) (a := fun z => .ask (.inl (.inl z)) .ret) (g := fun z => g (.inl z)) (t := t)
    (fun _ => PMF.bind_pure _) p
end Shown
variable (xi : Fin ρ.n → Key) (τ : Equiv.Perm VK)
namespace Shown
theorem step_swing (h : Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (reading (code w) c).via (ren (code w) τ)) (reading (code w)))
    (y s) : nested (Sim.bare (down' use g)) (Shown.relHost S) y ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) =
      (fixed g ((up' S use y (xi, s)).via (ren (code w) τ))).map (fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), moveAll τ r.2.2)) ∧
    ∀ r ∈ (fixed g ((up' S use y (xi, s)).via (ren (code w) τ))).support, r.2.1 = xi := by
  refine ⟨?_, fun r hr => ?_⟩
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    · simp only [nested, Shown.rel_hash, up', Common.via_map, via_call, Roster.Core.Sim.lawWith_map, law_called', fixed_map, PMF.map_comp, Option.getD_some]
      cases z <;> rfl
    · have e (y' : Model.Move ρ (marked W₀ lab σ)) (m : Told ShownValues y' → Told ShownValues y) (a : Shown.relHost S (.inl (.inr y)) (seeds (W₀ := W₀) xi, some τ) =
          .ask (.inl (.inr y')) fun r => .ret (m r, seeds (W₀ := W₀) xi, some τ))
          (b : (fun r => (m r.1, r.2)) <$> flat (code w) use y' (moveAll τ s) =
            (fun r => (r.1, moveAll τ r.2)) <$> (flat (code w) use y s).via (ren (code w) τ)) :
          nested (Sim.bare (down' use g)) (Shown.relHost S) (.inl (.inr y)) ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) =
          (fixed g ((up' S use (.inl (.inr y)) (xi, s)).via (ren (code w) τ))).map
            (fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), moveAll τ r.2.2)) := by
        have c := congrArg (fun p => (fixed g p).map fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), r.2)) b
        simp only [fixed_map, PMF.map_comp] at c
        rw [nested, a, up', Common.via_map, fixed_map, PMF.map_comp]
        refine Eq.trans ?_ c
        show PMF.map _ (PMF.bind (fixed g (flat (code w) use y' (moveAll τ s))) _) = _
        rw [PMF.map_bind]
        simp only [lawWith, PMF.pure_map]; rfl
      by_cases n : ∃ p, y = .name p
      · obtain ⟨p, rfl⟩ := n
        exact e (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) id rfl ((id_map _).trans (name_move use τ p s))
      · exact e y id (Shown.rel_move S y _ fun p e => n ⟨p, e⟩) ((id_map _).trans (host_move use τ h y (fun p e => n ⟨p, e⟩) s))
    · simp only [nested, Shown.rel_want, up', Common.via_map, Roster.Core.Sim.lawWith_map, fixed_map, PMF.map_comp, Option.getD_some, seeds]
      split_ifs
      · rw [Common.via_pure, fixed_pure, PMF.pure_map]; exact PMF.pure_map ..
      · rw [Option.elim_some, law_called', PMF.map_comp, hashes_ren, fixed_hashes]; rfl
  · rcases y with (z | y) | ⟨j, y, rnd⟩ <;> simp only [up', Common.via_map, fixed_map] at hr <;>
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> rfl
theorem val_swing (h : Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (reading (code w) c).via (ren (code w) τ)) (reading (code w)))
    (p : Prog _ (Shown.Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ))) (s) :
    val (nested (Sim.bare (down' use g)) (Shown.relHost S)) (fun f u => fixed g (ends (code w) use i f u.2) true) p
      ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) ≤
    val (fun y s => fixed g ((up' S use y s).via (ren (code w) τ))) (fun f s => fixed g ((ends (code w) use i f s.2).via (ren (code w) τ)) true)
      p (xi, s) := by
  refine (simulates _ _ _ _ _ _ _ _ _ p).1 (fun u s => s.1 = xi ∧ u = ((seeds (W₀ := W₀) xi, some τ), moveAll τ s.2)) ?_ ?_ _ _ ⟨rfl, rfl⟩
  · rintro f _ s ⟨_, rfl⟩
    exact (congrArg (fixed g · true) (ends_move use τ h i f s.2)).le
  · rintro y _ ⟨_, s⟩ F F' ⟨rfl, rfl⟩ le
    obtain ⟨a, b⟩ := step_swing S use g _ τ h y s
    rw [a, avg_map]
    exact avg_le_avg fun r hr => le _ _ _ ⟨b r hr, rfl⟩
theorem val_dead (p : Prog _ (Shown.Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ))) (k) (s : All ρ (marked W₀ lab σ))
    (d : Dead s.2.2.2.2) : val (nested (Sim.bare (down' use g)) (Shown.relHost S)) (fun f u => fixed g (ends (code w) use i f u.2) true) p
      ((k, none), s) = 0 := by
  refine val_zero _ (D := fun u => u.1.2 = none ∧ Dead u.2.2.2.2.2) (fun f u d => ?_) (fun y u d r hr => ?_) p _ ⟨rfl, d⟩
  · rw [ends_dead use i f u.2 d.2, fixed_pure]; simp
  · obtain ⟨⟨k, _⟩, s⟩ := u
    obtain ⟨rfl, d⟩ := d
    rcases y with (z | y) | ⟨j, y, rnd⟩
    · simp only [nested, Shown.rel_hash, Roster.Core.Sim.lawWith_map, law_called', PMF.map_comp] at hr
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, d⟩
    · by_cases n : ∃ p, y = .name p
      · obtain ⟨p, rfl⟩ := n
        obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain rfl := (PMF.mem_support_pure_iff ..).1 b; exact ⟨rfl, d⟩
      · rw [nested, Shown.rel_move S y _ fun p e => n ⟨p, e⟩] at hr
        obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨c, e, b⟩ := (PMF.mem_support_bind_iff ..).1 b
        obtain rfl := (PMF.mem_support_pure_iff ..).1 b
        exact ⟨rfl, leaves_fixed g (host_dead use y (fun p e => n ⟨p, e⟩) s d) c e⟩
    · simp only [nested, Shown.rel_want, Roster.Core.Sim.lawWith_map, PMF.map_comp] at hr
      obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases e : k j with
      | none => rw [e] at b; obtain rfl := (PMF.mem_support_pure_iff ..).1 b; exact ⟨rfl, d⟩
      | some x =>
        rw [e, Option.elim_some, law_called'] at b
        obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 b; exact ⟨rfl, d⟩
theorem val_relabel' (sh : Shows w.vk lab) {kv : Key → VK} (hk : ∀ x, fixed (fun z => g (.inl z)) (S.key x) = .pure (kv x)) (fin) (X) (xi : Fin ρ.n → Option Key) (t) :
    val (down' use g) fin ((Shown.relabel (code w) S).run X fun j => (xi j).map lab) t =
    val (nested (Sim.bare (down' use g)) (Shown.relHost S)) (fun f u => fin f u.2) (X fun j => (xi j).map kv)
      ((xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
  have e : (fun j => ((xi j).map lab).map (seedOf (code w).w.vk)) = xi := funext fun j => by
    cases xi j; exacts [rfl, congrArg some (sh _)]
  have f : lawWith (Sim.bare (down' use g)) ((Shown.relabel (code w) S).first fun j => (xi j).map lab) t =
      .pure ((fun j => (xi j).map kv, xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
    refine (Roster.Core.Sim.lawWith_map ..).trans ?_
    rw [law_called', e, fixed_each _ _ _ (fun j => (xi j).map kv) fun j => ?_, PMF.pure_map, PMF.pure_map]; · rfl
    cases xi j
    · rfl
    · rw [Option.elim_some, fixed_map, hk, PMF.pure_map]; rfl
  refine (val_aside _ _ fin _ t).trans ((val_bind ..).trans ?_)
  rw [f, avg_pure]
  exact (val_serve _ (Shown.relHost S) (Shown.relabel (code w) S).last fin _ _ t).trans (congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..))
end Shown
end Rime.Shake.Swing
