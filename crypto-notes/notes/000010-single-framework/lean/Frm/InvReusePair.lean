import Frm.InvReuse
import Frm.InvPin
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Classical
variable {Pt K G G₂ Gt In HX HY : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt] (E : Pairing K G G₂ Gt) {u : List K}
  {g₂ : G₂} (hg : g₂ ≠ 0) (P : Pol Pt) {i : Pt} {S : List Pt} (hi : P.cor i = false) (hS : P.ok S) (hiS : i ∈ S) {m₀ m₁ m₂ : In}
  (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂) {uY : List HY} (hY : uY ≠ []) (z : HX)

/-- From θ, μ = ω (x + θ), ω P₀ and ω P₁, output (μ⁻¹ (a ω P₀ + b ω P₁), θ) for m₂. -/
def bbsMix (a b : K) (i : Pt) (m₀ m₁ m₂ : In) : Prog (MQ Pt In HX) (MA Pt G₂ In (W K G) HY) (Pt × In × G × K) :=
  both i m₀ m₁ fun _ => opened m₀ fun t => opened m₀ fun v => opened m₁ fun _ => opened m₁ fun w =>
    .ret (i, m₂, v.1⁻¹ •• (a •• v.2.2 + b •• w.2.2), t.1)
/-- From θ, ω (z + m₀), ω (z + m₁), with z = x + θ y, find ω and z, and output ((z + m₂)⁻¹ g, θ) for m₂. -/
def bbFullMix (g : G) (sc : In → K) (i : Pt) (m₀ m₁ m₂ : In) : Prog (MQ Pt In HX) (MA Pt (G₂ × G₂) In (W K G) HY) (Pt × In × G × K) :=
  both i m₀ m₁ fun _ => opened m₀ fun v => opened m₁ fun w =>
    .ret (i, m₂, (v.2.1 * ((v.2.1 - w.2.1) * (sc m₀ - sc m₁)⁻¹)⁻¹ - sc m₀ + sc m₂)⁻¹ •• g, v.1)

include hi hS hiS h02 h12 in
theorem both_signed : P.Signed false [(i, m₁, none), (i, m₀, none)] m₀ ∧ P.Signed false [(i, m₁, none), (i, m₀, none)] m₁ ∧
    ¬ P.Signed false [(i, m₁, none), (i, m₀, none)] m₂ :=
  ⟨⟨S, hS, i, hiS, hi, .inl (by simp)⟩, ⟨S, hS, i, hiS, hi, .inl (by simp)⟩, fun h => by
    obtain ⟨j, o, -, a⟩ := Ev.signed_free P h
    simp at a; grind⟩

include hg hi hS hiS h01 h02 h12 hY
/-- **A slot of BBS must serve one input**: if P_m₂ = a P_m₀ + b P_m₁, as for a + b = 1 and m₂ = a m₀ + b m₁, the adversary forges on
m₂ unless ω = 0 or x + θ = 0. The generators may be read from H at one point z. -/
theorem bbs_many_broken (B : In → HY → G) {a b : K} (hB : ∀ h, B m₂ h = a •• B m₀ h + b •• B m₁ h) :
    (unif u).E (fun x => (unif u).E fun θ => (unif u).Pr fun ω => decide (ω ≠ 0 ∧ x + θ ≠ 0)) ≤
      forge P false (bbsVf E g₂ (fun _ => z) B Pt) (ideal (bbsTwoCls u g₂ (fun _ => z) B).many P z4 uY
        ((bbsTwoCls u g₂ (fun _ => z) B).src 1)) (bbsMix a b i m₀ m₁ m₂) := by
  obtain ⟨s0, s1, s2⟩ := both_signed P hi hS hiS h02 h12
  have m := mass_unif hY
  have fin : ∀ (x θ ω : K) h, ind (!decide (ω = 0) && !decide (x + θ = 0)) ≤ ind (decide (E.e
      ((ω * (x + θ))⁻¹ •• (a •• ω •• B m₀ h + b •• ω •• B m₁ h)) (x •• g₂ + θ •• g₂) = E.e (B m₂ h) g₂)) := fun x θ ω h => by
    by_cases c : ω = 0 ∨ x + θ = 0
    · rcases c with c | c <;> simp [c, ind_nonneg]
    · refine Rat.le_trans (ind_le_one _) (le_of_eq' (ind_of ?_).symm)
      rw [← Mod.add_smul, pair_iff E hg, hB]
      simp only [Mod.smul_add, ← Mod.mul_smul]
      congr 2 <;> grind
  have v1 : ∀ x θ ω : K, dot (0, 0, 1, 0) (ω, ω * x, θ, 0) = θ := fun _ _ _ => by unfold dot; grind
  have v2 : ∀ x θ ω : K, dot (θ, 1, 0, 0) (ω, ω * x, θ, 0) = ω * (x + θ) := fun _ _ _ => by unfold dot; grind
  have v3 : ∀ x θ ω : K, dot (1, 0, 0, 0) (ω, ω * x, θ, 0) = ω := fun _ _ _ => by unfold dot; grind
  simp [forge, game, note, via, viaHash, call, bbsMix, both, opened, Pr, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap,
    Prog.run, Prog.map, Prog.bind, Cls.many, Cls.prg, Cls.slots, ans, bbsTwoCls, bbsCls, prodF, List.range_succ, setAt, inL, inR, HP.prog,
    read1, Prg.name, put, Cache.keep, Cache.val, pubs, ESt.Ready, lazy, look, s0, s1, s2, hi, h01, h01.symm, form, v1, v2, v3,
    E_const, m, mass_pure, bbsVf, eqVf]
  exact E_mono _ fun x => E_mono _ fun θ => E_mono _ fun ω =>
    Rat.le_trans (le_of_eq' (E_one hY _).symm) (E_mono _ (fin x θ ω))

/-- **A slot of the full scheme of Boneh and Boyen must serve one input**: the adversary forges on each third input unless ω = 0 or
x + m₂ + θ y = 0. -/
theorem bbFull_many_broken (g : G) (sc : In → K) (hs : sc m₀ ≠ sc m₁) :
    (unif (nz u)).E (fun x => (unif (nz u)).E fun y => (unif u).E fun θ => (unif u).Pr fun ω => decide (ω ≠ 0 ∧ x + θ * y + sc m₂ ≠ 0)) ≤
      forge P false (bbFullVf E g₂ (fun _ => z) g (fun m (_ : HY) => sc m) Pt) (ideal (bbStdCls u g₂ (fun _ => z) g fun m (_ : HY) => sc m).many P z4 uY
        ((bbStdCls u g₂ (fun _ => z) g fun m (_ : HY) => sc m).src 1)) (bbFullMix g sc i m₀ m₁ m₂) := by
  obtain ⟨s0, s1, s2⟩ := both_signed P hi hS hiS h02 h12
  have m := mass_unif hY
  have fin : ∀ x y θ ω : K, ind (!decide (ω = 0) && !decide (x + θ * y + sc m₂ = 0)) ≤ ind (decide (E.e
      ((ω * (x + θ * y + sc m₀) * ((ω * (x + θ * y + sc m₀) - ω * (x + θ * y + sc m₁)) * (sc m₀ - sc m₁)⁻¹)⁻¹ - sc m₀ + sc m₂)⁻¹ •• g)
      (x •• g₂ + sc m₂ •• g₂ + θ •• y •• g₂) = E.e g g₂)) := fun x y θ ω => by
    by_cases c : ω = 0 ∨ x + θ * y + sc m₂ = 0
    · rcases c with c | c <;> simp [c, ind_nonneg]
    · refine Rat.le_trans (ind_le_one _) (le_of_eq' (ind_of ?_).symm)
      rw [show (ω * (x + θ * y + sc m₀) - ω * (x + θ * y + sc m₁)) * (sc m₀ - sc m₁)⁻¹ = ω by grind,
        show ω * (x + θ * y + sc m₀) * ω⁻¹ - sc m₀ + sc m₂ = x + θ * y + sc m₂ by grind, full_point]
      exact (pair_own E g₂ hg _ _).2 (.inl (by grind))
  have v1 : ∀ z θ ω : K, dot (1, 0, 0, 0) (θ, ω, z, 0) = θ := fun _ _ _ => by unfold dot; grind
  have v2 : ∀ z θ ω c : K, dot (0, c, 1, 0) (θ, ω, ω * z, 0) = ω * (z + c) := fun _ _ _ _ => by unfold dot; grind
  simp [forge, game, note, via, viaHash, call, bbFullMix, both, opened, Pr, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap,
    Prog.run, Prog.map, Prog.bind, Cls.many, Cls.prg, Cls.slots, ans, bbStdCls, bbFullCls, prodF, List.range_succ, setAt, inL, inR, HP.prog,
    read1, Prg.name, put, Cache.keep, Cache.val, pubs, ESt.Ready, lazy, look, s0, s1, s2, hi, h01, h01.symm, form, v1, v2,
    E_const, m, mass_pure, bbFullVf, eqVf]
  exact E_mono _ fun x => E_mono _ fun y => E_mono _ fun θ => E_mono _ fun ω => fin x y θ ω

omit h01 h12
/-- The class of weak signatures with the mask ω = 1. -/
noncomputable def bbBare (u : List K) (g₂ : G₂) (z : HX) (g : G) (sc : In → K) : Cls K G₂ Unit In (V K) (W K G) HX HY :=
  { bbCls u g₂ (fun _ => z) g fun m (_ : HY) => sc m with slot := fun x => .pure ((), (1, x, 0, 0)) }
/-- Party i approves m₀. From x + m₀, output (x + m₂)⁻¹ g for m₂. -/
def bbRead (g : G) (sc : In → K) (i : Pt) (S : List Pt) (m₀ m₂ : In) : Prog (MQ Pt In HX) (MA Pt G₂ In (W K G) HY) (Pt × In × G) :=
  .ask (.inl (.approve (i, m₀, none))) fun _ => .ask (.inr (.inr (.inl (.give i)))) fun _ => .ask (.inr (.inr (.inl (.new 0 S)))) fun _ =>
  .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ => .ask (.inr (.inl (.hold i 0))) fun _ =>
  .ask (.inr (.inl (.bind 0 m₀))) fun _ => opened m₀ fun v => .ret (i, m₂, (v.1 - sc m₀ + sc m₂)⁻¹ •• g)
/-- **The mask is needed**: with ω = 1, on a one-time slot of an allowed set with one honest member, the adversary forges on each
other input with certainty. -/
theorem bb_mask_needed (hu : u ≠ []) (one : ∀ j ∈ S, P.cor j = false → j = i)
    (hP : ∀ W, P.ok W → ∃ j ∈ W, P.cor j = false) {g : G} (h1 : g ≠ 0) (sc : In → K) :
    forge P true (bbVf E g₂ (fun _ => z) g (fun m (_ : HY) => sc m) Pt) (ideal (bbBare u g₂ z g sc).prg P z4 uY
      ((bbBare (HY := HY) u g₂ z g sc).src 1)) (bbRead g sc i S m₀ m₂) = 1 := by
  have s0 : P.Signed true [(i, m₀, none)] m₀ := ⟨S, hS, fun j a b => .inl (by simp [one j a b])⟩
  have s2 : ¬ P.Signed true [(i, m₀, none)] m₂ := fun ⟨W, o, a⟩ => by
    obtain ⟨j, b, c⟩ := hP W o
    rcases a j b c with a | a <;> simp at a
    exact h02 a.2.symm
  have m := mass_unif hY
  have v : ∀ x c c' : K, dot (c, 1, 0, 0) (1, x, 0, 0) - c + c' = x + c' := fun _ _ _ => by unfold dot; grind
  have t : ∀ x : K, bbTest E g₂ g ((x + sc m₂)⁻¹ •• g) (x •• g₂ + sc m₂ •• g₂) := fun x => by
    rw [← Mod.add_smul]; exact (bb_unique E g₂ g hg h1 _ _).2 rfl
  simp [forge, game, note, via, viaHash, call, bbRead, opened, Pr, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap,
    Prog.run, Prog.map, Prog.bind, Cls.prg, Cls.slots, ans, bbBare, bbCls, prodF, List.range_succ, setAt, inL, inR, HP.prog,
    read1, Prg.name, put, Cache.keep, Cache.val, pubs, ESt.Ready, lazy, look, s0, s2, hi, hiS, form, v, t,
    E_const, m, mass_unif hu, mass_pure, bbVf, eqVf]
end Frm.Inv
