import Seed.Witness.EpochReal
import Seed.Witness.EpochLate
/-! # Roots of keys over the real layers: a control, other epochs' roots, and the list of leaves as the root -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World
open Seed.Witness.Epoch (setup Leaf slots core)
section General
variable {w : Seed.EpochReal.World} (seeds : Bool) {proc : Zp → w.Pr} {s : w.S} {N B : ℕ} {ε η : ℝ}
/-- If every signature under a long-term key verifies, any root becomes final before the phase has gone on. -/
theorem root_forged (h : Able proc s N B ε η) (hT : w.keys.keys.base.T ≤ #(w.p.committee s))
    (all : ∀ v x g, (w.sig true).verify v x g) (u : w.R) (t : w.Root) (s₀ : w.Sg) (c₀ : w.Rn) :
    play seeds (opening proc s s₀ c₀ fun r => .ask (.start r u) fun _ => .ask (.fix t fun _ => s₀) fun _ => .ret true)
      (fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ.2 ∧ σ.2.keys.corrupt = ∅) = 1 := play_sure fun ψ d e => by
  obtain ⟨σ, θ, -, h1, -, -, -, run⟩ := starts_clean (seeds := seeds) (ψ := ψ) (d := d) (e := e) (u := u) (s₀ := s₀)
    (c₀ := c₀) (pk := phaseKeys ψ) h
  obtain ⟨n', xs, fx⟩ := fix_whole (seeds := seeds) (ψ := ψ) (d := d) (e := e) (σ := σ) (θ := θ) (u := u)
    (r := runAt d proc s) (Sn := fun _ => s₀) (n := false) (t := t) (by rw [h1]) hT fun _ _ => all ..
  have go := run (fun _ => .ask (.fix t fun _ => s₀) fun _ => .ret true) _
    (Runs.ask (Runs.ret ..))
  rw [fx] at go
  refine ⟨_, go, ⟨(θ, u), ?_, t, ?_, ?_⟩, ?_⟩ <;> simp [act, h1]
/-- A long-term key signs a root exactly if its attempt belongs to another epoch. -/
theorem other_root (a : w.P) (y : w.S × Zp × w.Root) (c : w.Rn) :
    play seeds (.ask (.seed (.signed (.sign a (.inl y) c))) fun o => .ret (Option.join o).isSome)
      (fun b _ _ => b = true ↔ ¬ w.mine y.1) = 1 := play_sure fun ψ d e => by
  refine ⟨_, Runs.ask (Runs.ret ..), ?_⟩
  by_cases c : w.mine y.1
  · simp only [whole, joined, front, if_pos (show Barred (.signed (.sign a (.inl y) _)) from c)]
    exact iff_of_false nofun (not_not.2 c)
  · simp only [whole, joined, front, if_neg (show ¬ Barred (.signed (.sign a (.inl y) _)) from c)]
    exact iff_of_true rfl c
end General

variable {C : Type} [Fintype C] (m : Timelock.Kem C) (Lb : Type) [Fintype Lb] (H H') (seeds : Bool)
/-- The small world with long-term keys whose signatures are not checked. -/
abbrev unchecked : Seed.EpochReal.World := { small m Lb H H' True with sig := fun b => copying (b = false) .inl }
attribute [local irreducible] play
/-- If signatures under long-term keys are not checked, a false root becomes final with nobody corrupt. Anyone can sign
in the small world with the check too, so this shows that the event can be reached, and no more. -/
theorem small_false_root (t : Leaf) : play (w := unchecked m Lb H H') seeds (opening procOf () none () fun r =>
    .ask (.start r ()) fun _ => .ask (.fix t fun _ => none) fun _ => .ret true)
    (fun _ e σ => KeysOpen.FalseKeys (unchecked m Lb H H').kem e.1 σ.2 ∧ σ.2.keys.corrupt = ∅) = 1 :=
  have a := small_able m Lb H H' True
  root_forged (w := unchecked m Lb H H') seeds
    ⟨a.seed, a.finds, a.team, a.one, a.code, a.kem, fun _ _ _ _ _ => rfl, a.same, trivial⟩
    ((Nat.le_succ 3).trans_eq (card_pts (n := 4) (by norm_num)).symm) (fun _ _ _ => nofun) () t none ()

/-! ## The root as the list of leaves -/
def leafCore : Phase.KeyCore (Phase.Real.kinds Zp Unit Unit Key 1) Key (Fin 8304 → Zp) (Fin 8224) (Fin 8268)
    (Unit → Option Timelock.Ek) Unit 36 1 where
  base :=
    { committee := pts 4, T := 3, timely := true, name := Prod.mk, run := Prod.mk, part := id
      junk := fun r i _ => (r, i, fun _ => none, 0), junky := (· = none), blank := ()
      id := fun r i d => (r, i, d), counted := Prod.mk, slice := id, read := Prod.mk, go := Prod.mk
      root := fun y ω o u => if Phase.Keyed slots.sq y u then
        some (rho fun l => ω (u, l), fun i c => o (slots.out (u, .inl (i, c)))) else none
      kem := ⟨fun a => ((), a), fun _ _ => (0, 0), fun _ c => c⟩
      check := (core m).base.check, streamed := (core m).base.streamed, place := (core m).base.place
      mask := (core m).base.mask, square := (core m).base.square, digit := (core m).base.digit
      lin := (core m).base.lin, const := (core m).base.const, decDigits := (core m).base.decDigits
      decCol := (core m).base.decCol }
  seed _ _ := ()
  kemSeed n i s := (n, i, s)
  coins r i s j := (r, i, s, j)
  limit := 1
  solve := (core m).solve
  cover := (core m).cover
abbrev leafy (G : Seed.Session.Real.Signable seedFrame Digest ⊕ Unit × Zp × (Unit → Option Timelock.Ek) → Digest)
    (G' : Zp × Phase.Ctx (Phase.Real.τ (leafCore m) Digest) × Phase.Body Zp (Phase.Real.τ (leafCore m) Digest) →
      Digest) : Seed.EpochReal.World :=
  { small m Lb (fun _ => choice inferInstance) (fun _ => choice inferInstance) True with
    Root := Unit → Option Timelock.Ek, keys := ⟨leafCore m, slots.sq, m⟩, hash := G, digest := G' }
/-- With the list of leaves as the root, a world meets the premises of both files, and a leaf is a place in the list. -/
theorem leafy_fits (G G') : (leafy m Lb G G').Ok 4 4 5 1 (1 / 3329 ^ 21) (1 / 3329 ^ 36) (1 / 3329 ^ 36)
    (1 / Fintype.card Key) ∧ Nonempty (Phase.Real.Code (leafCore m) Digest) ∧
    Leaves (w := leafy m Lb G G') fun t u => t u := by
  obtain ⟨a, ⟨c⟩⟩ := small_fits m Lb (fun _ => choice inferInstance) (fun _ => choice inferInstance) True
  have k := a.keys.maps
  refine ⟨⟨a.seed, ⟨fun θ h => ?_, ⟨k.1, k.2, k.3⟩, rfl⟩, a.restarts, a.spread, a.sizes, a.row⟩,
    ⟨⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩⟩,
    EpochLate.leaves_read (leafy m Lb G G') slots.layout rfl (Epoch.core_holds m) fun _ _ _ _ => rfl⟩
  have g := a.keys.keys θ h
  exact ⟨g.sizes, g.check, g.streamed, g.layout, g.slots, g.sound, g.finds, g.solve, g.cover, h⟩
end Seed.Witness.EpochReal
