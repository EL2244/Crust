import ByRun.Stmt
import ByRun.Join
import Adaptive.TTop
import Model.SG.HopA
/-! The joins and bounds under adaptive corruption, counted by run. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat} {C : Clock}

/-- The solvers guess among g / m key generations; the adversary against ML-KEM stays. -/
noncomputable def redG (simR : AG.SimR K) (sim : SimB) (m : Nat) (W : Num → Com) (z : Size) (B : RAdvA K Out) : RedA :=
  { redOf simR sim W (z.per m) B with kem := kemOf W z B }
theorem beside_few {E pad Ω} {τ : Type} {f} : Beside code room Rep E pad Ω Z.lim (τ := τ) f fun _ _ _ _ r => SG.Few Z.g r :=
  ⟨fun _ _ l _ _ r => r.few (Nat.le_trans r.counts.2.2.2.2.2.2 l.2.2.2), fun i _ _ _ _ => i, id⟩
theorem fewA_pos {g s} (i : SG.Few g s) {E o U} : SG.fewA g (rforgedA (K := K)) E o U s = rforgedA E o U s := if_pos i
theorem calm_few {g s} (i : SG.Few g s) {D E o U} : calmOrA D (rforgedA (K := K)) E o U s = calmOrA D (SG.fewA g rforgedA) E o U s := by
  rw [calmOrA, calmOrA, fewA_pos i]
theorem below_per {x y D e m} (h : Below x y D Z e γ) : Below x y D (Z.per m) e γ := by simpa only [Below, Size.per, Size.all] using h
theorem typed_few {m : Nat} (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hn : Z.n ≤ 2 ^ 59) (hm : Stays W m) {α : Type} (B : RAdvA K α) (fin) :
    typed W Z B (SG.fewA Z.g fin) (boxLE K) ≤ typed W (Z.per m) B fin (boxLE K) :=
  SG.fewerA (cap := Z.cap) codec (by omega) hm.1 (stays_setup (fun d => (hW d).1) hm.2) B fin
theorem joinG_le (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) {A : AdvA (Cmd XQ) Forgery} (h : Within some W A Z ν γ) :
    chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      21 / 20 * (rplayA (setupOf W) Z.cap Z.n false BorneA (advF code room W A) (SG.fewA Z.g rforgedA) (boxRA K codec Z.k Z.r) +
        ((Z.q + 2 ^ 32 * Z.n + 2 ^ 16 * Z.n : Nat) : Rat) ^ 2 / 2 ^ 512) + 1 / 2 ^ 278 + ((Z.q + 2 ^ 31 * Z.n + 31 : Nat) : Rat) / 2 ^ 400 := by
  obtain ⟨hW, -, hq, hn, h0, h1, h2, h3, h4, h5⟩ := h
  rw [stepA_eq, won_judge]
  obtain ⟨s1, s2⟩ := strict_leA _ (W, start _, ()) A (·.2.1.flag) (fun o s => ¬ s.2.1.NoGood s.1 ∧ s.2.1.Born (codeMachine code) o.1.nat ∧
    ¬ s.2.1.Signed s.1 o.1.nat o.2.1.nat) (late_budget (over1 fun _ _ _ _ => ()) code _ A hR.cost_le h0 h1 _)
  refine Rat.le_trans s1 (Rat.add_le_add_right.2 (Rat.le_trans (to_ptA _ code W () A (fun d => (hW d).1) _ s2) (Rat.add_le_add_right.2
    (times_le (by omega) ?_))))
  rw [show Z.q + 2 ^ 32 * Z.n + 2 ^ 16 * Z.n = Z.q + 2 ^ 32 * Z.n + 0 + 2 ^ 15 * (2 * Z.n + 0) by omega]
  exact to_typed hR hB hN (fun d => (hW d).1) (fun _ _ _ _ _ => ⟨beside_few, few_start⟩) A (e := 0) (Nat.le_refl _) h0 h1 h2 h3 h4 h5 _ _ BorneA
    (SG.onlyH_fewA onlyH_forgedA) (fun _ _ _ _ => ⟨trivial, trivial⟩)
    fun E pad Ω o w t x h0 z b gs fs u v hE hp r _ _ _ i => by
      have k := forged_le (Z := Z) hE hp r o (c := ¬ w.NoGood x.W) (pr := BorneA z.U z.s) fun a c => borneA (r.borne c a)
      rw [← fewA_pos i] at k
      exact k
theorem boundsG_of {simR sim S} (hR : Refines code room Rep) (hB : Blind Rep) (H : HopsA K simR S sim) (hN : StmtCountA K) :
    SecureG code fun m W A z => redG simR sim m W z (advF code room W A) := fun m W A z ν γ hm h =>
  have hn := h.2.2.2.1
  have J : JoinedA _ W z 0 _ _ := .of (joinG_le hR hB hN h) (by unfold Size.all; omega) (by unfold Size.all; omega) (advF_within hR h)
  bounds_gen (z := z.per m) h.2.2.1 hn (parts_of (z := z.per m) H h.1 hn J.2 End.one_ok) (by unfold Size.all; omega)
    (le_of_eq' (Rat.add_zero _).symm) fun _ k =>
      below_per <| below_of H.store h.2.1 hn (SG.onlyH_fewA onlyH_forgedA) J (Rat.le_trans (typed_few h.1 hn hm _ _) (forged_one ▸ k))
attribute [local irreducible] judge calmOrA timedA rplayA gamePA chance envLaw Orc.goodPads AX.up Orc.under in
theorem joinTG_le (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) {A : AdvA (Timed XQ) Forgery} (h : Within Timed.cmd W A Z ν γ) :
    chance (stepTA (codeMachine code) C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A ≤
      21 / 20 * (rplayA (setupOf W) Z.cap Z.n false (fun _ _ => True) (timedA C.model (advTA code room C W A)) (calmOrA C.model (SG.fewA Z.g rforgedA))
        (boxRA K codec Z.k Z.r) + ((Z.q + 2 ^ 32 * Z.n + 2 ^ 15 * (2 * Z.n) : Nat) : Rat) ^ 2 / 2 ^ 512) + 1 / 2 ^ 278 +
        ((Z.q + 2 ^ 31 * Z.n + 31 : Nat) : Rat) / 2 ^ 400 := by
  have k := to_timed (C := C) hR hB hN clocked_overT (s₀ := {}) rfl (fun _ _ _ _ _ => ⟨beside_few, few_start⟩) h
    (judge (·.2.1.flag) (okT code C) Orc.strict) (fun o x => forgery o x.s) (onlyH_calm C.model (SG.onlyH_fewA onlyH_forgedA))
    fun _ _ _ o _ _ _ _ _ _ _ _ _ _ _ hE hp r y i => calm_few i ▸ endT_le hE hp r y o
  obtain ⟨hW, -, hq, hn, h0, h1, -⟩ := h
  have l : Z.q + 2 ^ 31 * Z.n + 2 ^ 10 ≤ 2 ^ 256 := by omega
  obtain ⟨s1, s2⟩ := strict_leA _ (W, start _, ({} : Time)) A (·.2.1.flag) (okT code C) (late_budget (overT C) code _ A hR.cost_le h0 h1 _)
  rw [wonT_eq, stepTA_eq, advTA]
  exact arT s1 (to_ptA (overT C) code W {} A (fun d => (hW d).1) _ s2) (times_le l k)
theorem boundsTG_of {simR sim S} (hR : Refines code room Rep) (hB : Blind Rep) (H : HopsA K simR S sim) (hN : StmtCountA K) (hS : StmtStoreT K) :
    SecureTG code fun m W C A z => redG simR sim m W z (clockedA C.model (advTA code room C W A)) := fun m W C A z ν γ hm hC h =>
  have b : CWithinA (advTA code room C W A) _ _ _ _ := advLT_within hR.cost h _
  have J : z.Holds 0 (clockedA C.model (advTA code room C W A)) := (hopTimed K C.model _ _ _ _ _ _ b).2
  have hn := h.2.2.2.1
  bounds_gen (z := z.per m) h.2.2.1 hn (parts_of (z := z.per m) H h.1 hn J End.one_ok) (by unfold Size.all; omega) (le_of_eq' (Rat.add_zero _).symm) fun _ k =>
    below_per <| below_gen H.store h.2.1 J (arJ (joinTG_le hR hB hN h) (Rat.add_nonneg (by decide +kernel)
        (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) (byteLoss_le (by unfold Size.all; omega) (by unfold Size.all; omega)))
      (fun δ G => hS codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false C.model _ _ _ _ _ _ δ γ _ hC b G (by dsimp only; omega) (SG.onlyH_fewA onlyH_forgedA))
      (Rat.le_trans (typed_few h.1 hn hm _ _) (forged_one ▸ k))
end Threshold.Moulin
