import Seed.Statement.EpochLate
import Seed.Proof.EpochGo
import Seed.Proof.PhaseKeys
/-! # The key under a final root is the true one -/
noncomputable section
namespace Seed.EpochReal.Naming
open World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go
open scoped ENNReal
variable {w : World} {leaf : w.Root → w.R → Option Timelock.Ek}

/-- A false root stands, and the phase has gone on. -/
def Wrong (e : w.KeysDraws) (σ : w.State) : Prop :=
  σ.2.keys.secret.join ≠ none ∧ KeysOpen.FalseKeys w.kem e.1 σ.2
theorem act_keeps (g : Phase.Host Zp w.τ) {σ : Phase.Scene Zp w.τ} (h : σ.secret ≠ none) (a) :
    (act g σ a).2.secret = σ.secret ∧ ∀ t ∈ σ.fixed, t ∈ (act g σ a).2.fixed := by
  cases a with
  | round j x =>
    simp only [act]
    split
    · exact ⟨rfl, fun _ => id⟩
    · exact ⟨if_neg fun c => h c.2, fun _ => id⟩
  | fix t => exact ⟨rfl, fun _ => List.mem_cons_of_mem _⟩
  | erase j => exact ⟨rfl, fun _ => id⟩
  | corrupt j =>
    simp only [act, Phase.Host.step]
    split_ifs <;> exact ⟨rfl, fun _ => id⟩
theorem Wrong.keep {s pk ψ d} {e : w.KeysDraws} (x : w.Inner) (σ : w.State) (h : Wrong e σ) :
    Wrong e (host s pk ψ d e x σ).2 := by
  obtain ⟨h1, n, hn, t, ht, h2⟩ := h
  rcases x with x | _ | (a | _ | _ | _ | _) | x | _ | _
  case keys.act =>
    have hn : σ.2.named = some n := hn
    have := act_keeps (KeysOpen.hostAt w.kem e.1 n.1) (σ := σ.2.keys) (fun c => h1 (by rw [c]; rfl)) a
    simp only [host, hn]
    exact ⟨this.1 ▸ h1, n, rfl, t, this.2 _ ht, this.1 ▸ h2⟩
  case begin =>
    have hn : σ.2.named = some n := hn
    simp only [host, KeysOpen.serve, hn, reduceCtorEq, if_false]
    exact ⟨h1, n, hn, t, ht, h2⟩
  all_goals exact ⟨h1, n, hn, t, ht, h2⟩
theorem leaf_true (hl : Leaves leaf) (hk : Phase.Keyish w.keys.slots w.keys.kem w.keys.keys) {e : w.KeysDraws} {θ u}
    {a : Phase.KeyV w.R → Zp} :
    let g := KeysOpen.hostAt w.kem e.1 θ; let y := g.squaresOf a; let ω l := a (g.plan.digit l)
    leaf (g.plan.root y ω (g.plan.lin y ω (a, g.tail) + g.plan.const y ω)) u =
      ((secret (Phase.valsOf a u).1).map (w.keys.kem.keyOf (rho (Phase.valsOf a u).2))).map (·.1) := by
  intro g y ω
  refine (hl y ω (a, θ.2.1 0) u).trans ?_
  have dg : (fun l => ω (u, l)) = (Phase.valsOf a u).2 := funext fun l => congrArg a (congrFun hk.digit _)
  obtain ⟨g1, g2⟩ := Phase.Keyish.gives (w := w.keys.game θ) hk a (θ.2.1 0) u
  rcases hs : secret (Phase.valsOf a u).1 with _ | x
  · exact if_neg fun c => by simpa only [hs, Option.isSome_none, Bool.false_eq_true] using g1.1 c
  · refine (if_pos (g1.2 (by rw [hs]; rfl))).trans ?_
    rw [dg]
    exact congrArg some (Prod.ext rfl (congrArg Prod.fst (g2 x hs)))
theorem leaf_same (hl : Leaves leaf) (hk : Phase.Keyish w.keys.slots w.keys.kem w.keys.keys)
    (y : w.Seeds × w.KeysDraws) (x : w.Inner) (σ : w.State) (h : ¬ Wrong y.2 σ) :
    leafHost leaf y x σ = host true (phaseKeys y.1.1) y.1.1 y.1.2 y.2 x σ := by
  rcases x with x | _ | x | x | _ | _ <;> try rfl
  simp only [leafHost, host, KeysOpen.serve]
  suffices ∀ a ek, (∀ v ∈ ek, ∃ b ∈ a, some v = ((secret b.1).map (w.keys.kem.keyOf (rho b.2))).map (·.1)) →
      sealTo y.2.2 a ek σ.2.held x = sealAt w.keys.kem y.2.2 a σ.2.held x by
    rw [this]
    intro v hv
    simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨b, ⟨n, hn, a, ha, rfl⟩, n', hn', t, ht, hv⟩ := hv
    obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
    have m : (t.1, true) ∈ σ.2.keys.fixed := by
      have := List.find?_some ht
      rw [← this]
      exact List.mem_reverse.1 (List.mem_of_find?_eq_some ht)
    by_cases c : ∃ a, σ.2.keys.secret = some (some a) ∧ let g := KeysOpen.hostAt w.kem y.2.1 n.1
        let s := g.squaresOf a; let ω l := a (g.plan.digit l)
        t.1 = g.plan.root s ω (g.plan.lin s ω (a, g.tail) + g.plan.const s ω)
    · obtain ⟨a', e1, e2⟩ := c
      obtain rfl : a = a' := by rw [e1] at ha; exact (Option.some.inj ha).symm
      exact ⟨_, ⟨n, hn, a, ha, rfl⟩, by rw [← hv, e2]; exact leaf_true hl hk⟩
    · exact absurd ⟨by rw [ha]; simp, n, hn, t.1, m, c⟩ h
  intro a ek he
  rcases ek with _ | v
  · cases x <;> rfl
  obtain ⟨b, rfl, hb⟩ := he v rfl
  have k : (secret b.1).isSome := by cases hs : secret b.1 <;> simp_all
  cases x with
  | challenge l M₀ M₁ => simp only [sealTo, sealAt, Option.getD_some, ← hb, Timelock.answer, k, true_and, if_true]
  | verdict l c =>
    simp only [sealTo, sealAt, Option.getD_some, ← hb, k, if_true]
    cases σ.2.held <;> rfl
  | _ => rfl

variable (w) in
theorem _root_.Seed.EpochReal.World.leafClaim : w.LeafClaim := fun leaf hl hk 𝒜 => by
  have u := fun y : w.Seeds × w.KeysDraws => go_until (h := host true (phaseKeys y.1.1) y.1.1 y.1.2 y.2)
    (h' := leafHost leaf y) (Bad := Wrong y.2) Wrong.keep (leaf_same hl hk y)
    (g := fun (a : Bool × Bool) _ => Go.ind (a.1 = y.2.2.2.1)) (fun _ _ => by unfold Go.ind; split_ifs <;> simp)
    (inner 𝒜) ([], {})
  have one : ∀ {g : w.Seeds × w.KeysDraws → ℝ≥0∞}, (∀ y, g y ≤ 1) → Go.mean _ g ≤ 1 := fun h => Go.mean_le h
  rw [leafWin, play, play, chance_mean, chance_mean, chance_mean]
  refine abs_le_of (one fun _ => go_ind_le _ _ _) (one fun _ => go_ind_le _ _ _) ENNReal.toReal_nonneg
    (c := Go.mean _ fun y : w.Seeds × w.KeysDraws => go (host true (phaseKeys y.1.1) y.1.1 y.1.2 y.2)
      (fun _ s => if Wrong y.2 s then 1 else 0) (inner 𝒜) ([], {})) ?_
    ((Go.mean_mono fun y => (u y).1).trans Go.mean_add.le) ((Go.mean_mono fun y => (u y).2).trans Go.mean_add.le)
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (one fun _ => go_ind_le _ _ _))]
  refine Go.mean_mono fun y => go_mono (fun _ s => ?_) _ _
  split_ifs with c1 c2
  · rfl
  · exact absurd c1.2 c2
  all_goals exact zero_le
end Seed.EpochReal.Naming
