import Gyre.Async.Proof.Approval
import Gyre.Async.Witness.Chance.Base
import Gyre.Async.Witness.Chance.Carry
import Gyre.Async.Witness.Keys.Caps
import Gyre.Async.Witness.Strong.Show
open Gyre.Async.Approval Gyre.Async.Circuit Gyre.Async.Game Gyre.Async.Game.Wit Common
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.Game.Wit Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Coupling Classical
open Gyre.Async.Base
open Gyre.Async.Wit48

section
variable [Pick]
theorem ready_eq (n g k H κ) : (capped n g k).ready H κ = quiet.ready H κ := by
  have said : (capped n g k).said H κ = quiet.said H κ := by
    funext s η vals j
    induction j with
    | zero => rfl
    | succ j ih => rw [Setup.said, Setup.said, ih]; rfl
  unfold Setup.ready
  rw [said]
theorem gave_cor {n g k c σ κ f} (b : ℕ → Bool) (h : Strong.Gave quiet pubAt Pick.H c σ κ f) :
    Strong.Gave (capped n g k) pubAt Pick.H (c.withCor b) σ κ f := by
  obtain ⟨s, r, pub, rd, h1, h2, h3, h4⟩ := h
  refine ⟨s, r, pub, rd, h1, h2, ?_, ?_⟩
  · rw [ready_eq, Corrupt.shapeOn_cor]; exact h3
  · rw [Corrupt.wires_cor, Corrupt.truePt_cor]; exact h4
theorem run (calm : ∀ σ, Kg.Steps Wit.ctx .none .init σ → Calm Wit.ctx σ) {P : State ℕ U → Prop}
    (hP : ∀ τ, Upto Wit.ctx .none 100000 .init τ → P (Corrupt.asCorrupt 3 4 τ)) : ∃ acts σ,
    let p := capped 100000 100000 (2 ^ 26); let c := p.game pubAt Pick.H ones 0 0
    P σ ∧ acts.length ≤ 100000 ∧ (∀ a ∈ acts, Digested p a) ∧ List.foldlM (accepted p Pick.H ones 0 0 c) .init acts = some σ ∧ c.NoLuck σ ∧
    ∃ s j m z, σ.Had (.held (.msg s j m)) ∧ σ.Had (.result s j z) ∧ s.src.length = 3 ∧ s.committee.ps.any p.cor ∧
      ∃ y ∈ p.keysIn pubAt c σ, y.1 = picked ∧ p.enc m ∈ y.2 ∧ (p.keyAt pubAt s).rho = y.1.rho ∧ (p.keyAt pubAt s).t = y.1.t ∧
        Backed p pubAt c σ y.1 (p.enc m) ∧
        ∃ f, f.msg = p.enc m ∧ Strong.Gave p pubAt Pick.H c σ y.1 f ∧ PrH Pick.H (Circuit.verify y.1.rho y.1.A y.1.t f) = 1 := by
  obtain ⟨τ, h, z, pub, y, hs, luck, hu, hm, hy, hl, hr, hk, ht, D, hon, hw⟩ := calm_counted
  have hP := hP τ hs
  have h1 := steps_asCorrupt (p := 3) (g := 4) ctx_cor (by decide) hs.steps
  have named := fun n g k => acts_named (n := n) (g := g) (k := k) ctx_good Long.ctx_eq.2 ctx_cor calm hs
  have hu := hu.asCorrupt (g := 4); have hm := hm.asCorrupt (g := 4); have hy := hy.asCorrupt (g := 4)
  have hw := hw.asCorrupt (g := 4)
  have hc := capped_upto hs
  replace luck := noLuck_cor (fun q => decide (q = 3)) luck
  generalize Corrupt.asCorrupt 3 4 τ = σ at h1 named hu hm hy hw hP hc luck
  generalize 2 ^ 26 = k at hc ⊢
  generalize hn : 100000 = n at hc ⊢
  let g := n
  obtain ⟨acts, len, d, ha⟩ := named n g k hc
  obtain ⟨f, hf, hv, em⟩ := Strong.gave_calm hon hw
  have hf := gave_cor (n := n) (g := g) (k := k) (fun q => decide (q = 3)) hf
  rw [← Kg.game_eq n g k] at ha h1 hf luck
  obtain ⟨x, hx, hu⟩ := hu
  obtain ⟨x', hx', hm'⟩ := hm
  have e1 : (capped n g k).keyAt pubAt z = picked := hk
  have hy' : ∃ w ∈ (capped n g k).keysIn pubAt ((capped n g k).game pubAt Pick.H ones 0 0) σ,
      w.1 = picked ∧ (capped n g k).enc 0 ∈ w.2 := by
    refine ⟨_, List.mem_filterMap.2 ⟨(h, .pub, pub), mem_used.2 ⟨1, x, hx, hu⟩, rfl⟩,
      (and_iff_left_of_imp fun e => List.mem_flatMap.2 ⟨x', hx', List.mem_filterMap.2 ⟨_, hm', if_pos
        ⟨congrArg Key.rho (e1.trans e.symm), congrArg Key.t (e1.trans e.symm)⟩⟩⟩).2 ?_⟩
    have e2 : ((capped n g k).game pubAt Pick.H ones 0 0).stepVals .none h pub .pub
        (((capped n g k).game pubAt Pick.H ones 0 0).truePt h 0) = lifted (List.ofFn picked.t) := by
      rw [Kg.game_eq, ← ht]
      simp only [Corrupt.stepVals_cor, Corrupt.truePt_cor]
    dsimp only
    rw [e2]
    exact Strong.opened_key ..
  obtain ⟨w, hw, e, hm⟩ := hy'
  exact ⟨acts, σ, hP, hn ▸ len, d, ha, luck, z, 1, 0, y, ⟨x', hx', hm'⟩, hy, hl, by rw [hr]; rfl, w, hw, e, hm,
    congrArg Key.rho (e1.trans e.symm), congrArg Key.t (e1.trans e.symm),
    backed_of_given h1.reach hw hm, f, em, e ▸ hf, by rw [e]; exact hv⟩
end
theorem each_of (calm : ∀ [Pick] σ, Kg.Steps Wit.ctx .none .init σ → Calm Wit.ctx σ) : ReachesEach := by
  intro H Ex rho enc s1 s2 h1 h2
  obtain ⟨a, c, e⟩ := pick_of H Ex rho enc h1 h2
  let _ : Pick := ⟨H, Ex, rho, enc, a, c⟩
  obtain ⟨acts, σ, -, -, d, h⟩ := run calm (P := fun _ => True) fun _ _ => trivial
  refine ⟨capped .., pubAt, ones, 0, 0, 0, acts, σ, rfl, rfl, Wit48.binds, capped_ok .., fun _ => rfl, ones_lies.fixed, zero_lies.fixed,
    fun _ => by norm_num, d, ?_⟩
  rw [Long.plain_ones, ← e]
  exact h
theorem reaches_of (h : ReachesEach) : Reaches := by
  obtain ⟨p, u, τ, υ, ς, π, acts, σ, -, -, -, a, b, c, d, e, f, g, -, s, j, m, z, h1, h2, h3, h4, y, hy, -, k1, k2, k3, k4, o, -, k⟩ :=
    h 0 0 0 (fun _ => []) 0 0 (by simp [infNorm]) (by simp [infNorm])
  exact ⟨p, u, τ, υ, ς, π, 0, acts, σ, a, b, c, d, e, f, g, s, j, m, z, h1, h2, h3, h4, y, hy, k1, k2, k3, k4, o, k⟩
theorem ran_of (calm : ∀ [Pick] σ, Kg.Steps Wit.ctx .none .init σ → Calm Wit.ctx σ) : Ran := by
  let _ := Pick.zero
  obtain ⟨acts, σ, -, -, -, h, -, s, j, m, z, -, -, -, -, y, hy, -, hm, -⟩ := run calm (P := fun _ => True) fun _ _ => trivial
  exact ⟨_, _, _, acts, σ, h, y, hy, List.ne_nil_of_mem hm⟩
end Gyre.Async.Digests.Witness
