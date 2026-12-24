import Ml87.Glaze.Game.Proof.Engine.AllPath
-- A copy of `Glaze.Game.Proof.Engine.WirePath` at the constants of ML-DSA-87.
/-! # A relayed pool on real messages, and then the later game -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnWire.Witness
open Common hiding Vec
open Function Classical OnEngine OnEngine.Witness
open Finset hiding image
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Witness
variable {G : Moulin.Engine.Setup} {α β : Type} {X : Batch.Later G α} {Φ : Suite G} {ρ : Moulin.Engine.Rules G}

theorem path_left {p : Prog (X.K.after ρ.lay).Z (X.K.after ρ.lay).V β} {a} (h : Path (R := X.K.V) X.g p a) :
    Path (Batch.oracle Φ X ρ.lay) (p.via fun y => .ask (.inl y) .ret) a :=
  Path.via (g := X.g) (g' := Batch.oracle Φ X ρ.lay) (h := fun y => .ask (.inl y) .ret) (fun _ => .ask (.ret _)) h
/-- Moves of the later game pass through the channel code. -/
theorem path_base (s W D h l N z) (d : (y : X.K.Q) → X.K.R y) (p : Prog X.K.Q X.K.R β) : ∀ k r, Path (R := X.K.V) X.g (p.serve X.K.answer k) r →
    Path (Batch.oracle Φ X ρ.lay) (((p.via fun y => (·.getD (d y)) <$> call (Move.base (F := X.K.face) (Γ := Φ) (.inl y))).serve
      (wire limits W) D).serve (MoulinUnaided.EngineWire.below ρ s (X.K.after ρ.lay)) ((h, k, l), N, z)) ((r.1, D), (h, r.2, l), N, z) := by
  induction p with
  | ret a => intro k r e; cases e; exact .ret _
  | draw μ f ih => intro k r e; cases e with | draw b hb e => exact .draw b hb (ih b k r e)
  | ask y f ih =>
    intro k r e
    obtain ⟨u, hu, e⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_seq X.g (X.K.answer y k) fun u => (f u.1).serve X.K.answer u.2) ▸ Batch.path_iff.1 e :
      r ∈ ((fixed X.g (X.K.answer y k)).bind fun u => fixed X.g ((f u.1).serve X.K.answer u.2)).support)
    have one : Path (Batch.oracle Φ X ρ.lay) (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s (X.K.after ρ.lay) (.inl (.base (.inl y))) ((h, k, l), N, z))
        (some u.1, (h, u.2, l), N, z) := by
      simp only [MoulinUnaided.EngineWire.below, parties, Moulin.Engine.answer, Sum.isLeft_inl, if_true]
      refine (path_left (a := ((some u.1, h), u.2, l)) ?_).map
        fun r : (Option (X.K.R y) × Parties G) × (X.K.after ρ.lay).σ => (r.1.1, (r.1.2, r.2), N, z)
      exact Path.bind (a := (u.1, u.2, l)) ((Batch.path_iff.2 hu).map _) (.ret _)
    exact Path.bind one (ih u.1 u.2 r (Batch.path_iff.2 e))
theorem pos_of_path {Z σ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {g} (sup : ∀ z, g z ∈ (ν z).support) {p : Prog Z V (Prop × σ)} {T}
    (h : Path g p (True, T)) : 0 < (Env.random ν).Pr (Prod.fst <$> p) :=
  ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (pos_of_fixed_random sup _ _ (Batch.path_iff.1 (h.map Prod.fst)))) (PMF.apply_ne_top _ _)
attribute [local irreducible] openGame toPrf in
theorem chance_pos (sup : ∀ z, X.g z ∈ (X.K.ν z).support) {A : MoulinUnaided.EngineWire.Attacker X.K.face Φ α}
    (h : Path (Batch.oracle Φ X ρ.lay) (openGame ρ (X.K.after ρ.lay) A) True) : 0 < chance ρ (X.K.after ρ.lay) A := by
  obtain ⟨T, path⟩ := Batch.keyed X h (fun _ => none) nofun
  rw [chance]
  exact pos_of_path (X.K.after ρ.lay).ν sup path
attribute [local irreducible] constants in
theorem wire_pos : AllPath.WirePos := by
  intro Γ R r α K Φ g sup S B row sized hr hS ok x hx v y hy takes p d h
  let X : Batch.Later (setup Γ ∅ R) α := ⟨K, g⟩
  have hC : #(∅ : Finset (Party Γ.ρ)) < Γ.ρ.T := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row
  obtain ⟨z, live, sums⟩ := fresh_for (R := R) sized hC (disjoint_empty_right S) hS ok hx
  obtain ⟨s, hs, e, facts, go⟩ := Batch.relay_at (X := X) (Γ := Φ) (ρ := rules r) (L := limits) (y₀ := (S, 0, B, 4)) (setup_ok row hC) (task_ok sized hS B) hr
    (disjoint_empty_right S) (Main.layoutFits _ _ _ _ (task_ok sized hS B))
    (by rw [show (rules r).lay (Batch.batch (S, 0, B, 4)) = _ from layout_task hS ok]; exact OnEngine.Witness.plain ok rfl) z live
    (fun s => (desk s).seeded) fun s D _ hD => (congrArg (fun u => Desk.matrices limits s.W { D with seeded := u } _) hD).trans
      (reads Γ ∅ R s S B row hC).1
  have he : e.t = task S B := let ⟨_, _, _, _, he, _⟩ := facts; he
  obtain ⟨a, y', enter, u, later, win⟩ := h e he (sums e facts)
  obtain ⟨D, q, z', relayed⟩ := go v (y.2, []) a (y', []) y.1 (fun _ _ _ => default) (by
    rw [MoulinUnaided.Engine.Rest.handOver, if_pos (he ▸ takes)]; exact (Batch.path_iff.2 enter).map _)
  refine chance_pos (X := X) (ρ := rules r) sup (Witness.Path.bind hs (Witness.Path.bind (a := (y.1, y.2, []))
    (path_left (X := X) (ρ := rules r) ((Batch.path_iff.2 hy).map _)) (Witness.Path.bind (a := (u.1, (q, u.2, []), fun _ _ _ => default, z')) ?_ ?_)))
  · rw [wired, Common.serve_map]
    refine Witness.Path.map (fun r : (α × _) × _ => (r.1.1, r.2)) (a := ((u.1, D), (q, u.2, []), _, z')) ?_
    rw [serve_seq, serve_seq]
    exact relayed.bind (path_base (X := X) (ρ := rules r) s s.W D q [] _ z' d (p y.1) y' u (Batch.path_iff.2 later))
  · exact (congrArg (Witness.Path _ _) (eq_self true)).mp ((path_left (X := X) (ρ := rules r) (Batch.path_iff.2 win)).map (· = true))

end Glaze.Game.OnWire.Witness
