import Aggregate.Outer.Proof.Constraints.Batch
import Aggregate.Outer.Proof.Opening.Main
import Aggregate.Outer.Statement.Verifier
/-! # The outer verifier's core from the opening, the Keccak layers and steps 4 to 6

This module proves the soundness and completeness statements for the core of the outer verifier of section 7 of specs/aggregate-proof-system.md, from the
opening of section 7.3, the Keccak reduction of step 3 (section 7.1) and the ring switch, row rounds and batching of
steps 4 to 6. The statements on step 3 enter as hypotheses and are proved elsewhere. It also defines `PinOk`, the size
tests of a layout and the bounds on the round errors of steps 4 to 6 against a target such as 2^-142 of section 9. -/
open Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.Levels

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace Front

section Trees
variable {A B C : Type}

theorem bind_assoc (q : A → Prot B) (r : B → Prot C) :
    ∀ p : Prot A, (p.bind q).bind r = p.bind fun a => (q a).bind r
  | .done none => rfl
  | .done (some _) => rfl
  | .send _ k => congrArg (Prot.send _) (funext fun m => bind_assoc q r (k m))
  | .chal _ μ k => congrArg (Prot.chal _ μ) (funext fun c => bind_assoc q r (k c))

def Leaves (P : A → Prop) : Prot A → Prop
  | .done none => True
  | .done (some a) => P a
  | .send _ k => ∀ m, Leaves P (k m)
  | .chal _ _ k => ∀ c, Leaves P (k c)

theorem Leaves.bind {P : B → Prop} {q : A → Prot B} (h : ∀ a, Leaves P (q a)) :
    ∀ p : Prot A, Leaves P (p.bind q)
  | .done none => trivial
  | .done (some a) => h a
  | .send _ k => fun m => Leaves.bind h (k m)
  | .chal _ _ k => fun c => Leaves.bind h (k c)

theorem Leaves.check {P : A → Prop} {b : Prop} [Decidable b] {k : Prot A} (h : Leaves P k) :
    Leaves P (Prot.check b k) := by
  unfold Prot.check
  split
  · exact h
  · trivial

theorem Leaves.bind_congr {P : A → Prop} {q q' : A → Prot B} (h : ∀ a, P a → q a = q' a) :
    ∀ {p : Prot A}, Leaves P p → p.bind q = p.bind q'
  | .done none, _ => rfl
  | .done (some a), hp => h a hp
  | .send _ _, hp => congrArg (Prot.send _) (funext fun m => Leaves.bind_congr h (hp m))
  | .chal _ μ _, hp => congrArg (Prot.chal _ μ) (funext fun c => Leaves.bind_congr h (hp c))

end Trees

variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
  [Algebra E E4] [Algebra K E] (S : Sys K E E4)

theorem leaves_extend (hS : S.Ok) (rp : ℕ → E) (s : Fin 64 → E) :
    Leaves (fun c => c.2 = fun p => ∑ y ∈ range (2 ^ S.ly.mu), eqv S.ly.mu p y * c.2 (bitsOf y))
      (S.steps456 rp s) := by
  rw [steps456_eq]
  refine fun _ => Leaves.check (Leaves.bind (fun st => ?_) _)
  intro v
  refine Leaves.check ?_
  intro d
  refine Leaves.check ?_
  exact funext (aff_om0 S (lay_of_ok hS) _ _ _ _ _ _ _ _).extends

theorem check_eq (hS : S.Ok) (nz : ℕ) (cm : ℕ → K) (lvs : List Lv) (f : ℕ → ℕ → K) :
    S.check nz cm lvs f = outerCheck nz (fun x => algebraMap K E (cm x)) ⟨S.ly.mu, S.ly.sl, S.gm, lvs⟩
      (S.front (step3 S.ly)) fun x t => algebraMap K E (f x t) := by
  unfold Sys.check outerCheck Sys.front Prot.map
  congr 1
  funext pt
  congr 2
  funext hv
  rw [bind_assoc]
  congr 1
  funext o
  rw [bind_assoc]
  refine Leaves.bind_congr (fun c hc => ?_) (leaves_extend S hS o.1 o.2)
  conv_lhs => rw [hc]
  rfl

theorem top_le_phys {ly : Layout} (hlu : ly.lu + 6 ≤ ly.mu) (hcut : 64 * 2 ^ ly.lu ∣ ly.cut) {y : ℕ}
    (hy : ly.top ≤ y) : ly.top ≤ ly.phys y := by
  have h1 : 64 * 2 ^ ly.lu ∣ 2 ^ ly.mu := by
    rw [show 64 * 2 ^ ly.lu = 2 ^ (ly.lu + 6) by ring]
    exact pow_dvd_pow 2 hlu
  obtain ⟨t, ht⟩ : 64 * 2 ^ ly.lu ∣ ly.top := Nat.dvd_sub h1 hcut
  have h2 : t ≤ y / 64 / 2 ^ ly.lu := by
    rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity), mul_comm, ← ht]
    exact hy
  rw [ht]
  unfold Layout.phys
  have : 2 ^ ly.lu * (64 * t) ≤ 2 ^ ly.lu * (y % 64 + 64 * (y / 64 / 2 ^ ly.lu)) :=
    Nat.mul_le_mul_left _ (by omega)
  calc 64 * 2 ^ ly.lu * t = 2 ^ ly.lu * (64 * t) := by ring
    _ ≤ _ := this.trans (Nat.le_add_left _ _)

end Front

open Aggregate.Iop.Front

theorem core_tabLam : TabLamStmt := by
  intro K E E4 _ _ _ _ _ S ρ P
  have e : ∀ (n : ℕ) (p : ℕ → E) (j : ℕ),
      eqv n (fun b => algebraMap E E4 (p b)) j = algebraMap E E4 (eqv n p j) := fun n p j => by
    unfold eqv
    rw [map_prod]
    exact Finset.prod_congr rfl fun b _ => by split_ifs <;> simp
  have d : ∀ n, drop n (fun b => algebraMap E E4 (P b)) = fun b => algebraMap E E4 (drop n P b) :=
    fun _ => rfl
  simp only [Sys.tabLam, Sys.tab, lam_sum, d, e, ← map_mul, mul_comm _ (S.Ms _ _ _ _), lam_mul]

theorem core_of (hL : LayersStmt) : CoreStmt := by
  intro K E E4 _ _ _ _ _ _ _ _ _ _ S nz cols κ cm l rest f hS hF hC hLn hnz hlv hcm hf hLam
  rw [check_eq S hS]
  refine opening_sound K E nz cols κ cm ⟨S.ly.mu, S.ly.sl, S.gm, l :: rest⟩ l rest S.Witness _ f rfl hnz
    hlv hcm hf (fun W h0 hW => ?_) hLam
  refine front_front K E E4 S κ (Item5 S.β S.ly) _ W hS hLn
    (hL K E S.β S.ly κ W hF (hlv.2.1.2.2.2.2.2.2.2.2.2 _ (by simp [Lv.lines]))) fun h => hW ⟨?_, h⟩
  exact fun y hy => h0 _ (hC.1.le.trans (top_le_phys hF.2.2.2.1 hC.2 hy))

theorem core_complete_of (hL : LayersCompleteStmt) : CoreCompleteStmt := by
  intro K E E4 _ _ _ _ _ _ _ _ _ _ S nz κ ε cm l rest W f hS hF hlv hH hW h0 h1 h2 h3 h4 h5
  rw [check_eq S hS]
  exact opening_complete K E nz κ ε cm ⟨S.ly.mu, S.ly.sl, S.gm, l :: rest⟩ l rest _ W f rfl hlv hH h0
    h4 h5 (front_complete K E E4 S ε _ W hS hW.2.1 h0 h2 h3 (hL K E S.β S.ly ε W hF h0 h1 hW.2.2))

/-- `PinOk κ p kd` holds when the layout `p.ly` agrees with `kd` in `mu` and `sl` and these size tests pass: `mu` ≤ `MU`,
`m` ≤ `M`, `sl` ≤ `mu`, 2^`sl` is at most `top` and divides it, 4 ≤ `lu`, `lu` + 6 ≤ `mu` ≤ 29, `nn` ≤ `nb`, 1 ≤ `nb`
+ `na` ≤ 2^(`mu` - 6 - `lu`), 64 * 2^`lu` divides `cut`, and `cols` * 2^(`mu` - k) = `top`, where k is the fold count
of the first level of `kd`, or 0 if `kd` has no level. It also requires `kd.gm % 64` and `powG (p.ly.m + 7)` to be at
most 56. Last, each of the errors (`m` + 7) / 2^128 (step 4), 3 / 2^128 and 4 / 2^128 (the row rounds of step 5) and
(`sl` + 5) / 2^128 (step 6), times the chance that its nonce passes, is at most `κ`. -/
def PinOk (κ : ℚ) (p : Pin) (kd : Kind) : Prop :=
  p.ly.mu = kd.mu ∧ p.ly.sl = kd.sl ∧ p.ly.mu ≤ p.MU ∧ p.ly.m ≤ p.M ∧ p.ly.sl ≤ p.ly.mu ∧
    2 ^ p.ly.sl ≤ p.ly.top ∧ p.ly.lu + 6 ≤ p.ly.mu ∧ 2 ^ p.ly.sl ∣ p.ly.top ∧ kd.gm % 64 ≤ 56 ∧
    powG (p.ly.m + 7) ≤ 56 ∧
    (4 ≤ p.ly.lu ∧ 1 ≤ p.ly.nb + p.ly.na ∧ p.ly.mu ≤ 29 ∧ p.ly.lu + 6 ≤ p.ly.mu ∧ p.ly.nn ≤ p.ly.nb ∧
      p.ly.nb + p.ly.na ≤ 2 ^ (p.ly.mu - 6 - p.ly.lu)) ∧
    (p.cols * 2 ^ (p.ly.mu - (kd.levels.map Lv.k).headD 0) = p.ly.top ∧ 64 * 2 ^ p.ly.lu ∣ p.ly.cut) ∧
    ((p.ly.m + 7 : ℕ) : ℚ) / (2 ^ 128 : ℕ) * pass (powG (p.ly.m + 7)) ≤ κ ∧
    (3 : ℚ) / (2 ^ 128 : ℕ) * pass (powG 3) ≤ κ ∧ (4 : ℚ) / (2 ^ 128 : ℕ) * pass (powG 4) ≤ κ ∧
    ((p.ly.sl + 5 : ℕ) : ℚ) / (2 ^ 128 : ℕ) * pass kd.gm ≤ κ

instance (κ : ℚ) (p : Pin) (kd : Kind) : Decidable (PinOk κ p kd) := by
  unfold PinOk
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ (Nat.decidable_dvd _ _)
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _
      (@instDecidableAnd _ _ inferInstance (Nat.decidable_dvd _ _)) inferInstance)))))))))))

theorem pins_ok : ∀ pc ∈ pins.zip classes, PinOk target pc.1 pc.2.2 := by decide +kernel

theorem pinned_of (hL : LayersStmt) : PinnedStmt := by
  refine ⟨by decide +kernel, fun pc hpc => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := pins_ok pc hpc
  refine ⟨h1, h2, fun Ms stmt l rest f hl hs hf hLam => ?_⟩
  have hc := (classes_ok pc.2 (List.of_mem_zip hpc).2).2
  rw [hl, ← h1, ← fintypeCard_E2] at hc
  rw [hl] at h12
  rw [← fintypeCard_E2] at h13
  exact core_of hL _ _ _ (pc.1.sys pc.2.2.gm Ms stmt) 5 pc.1.cols target Fields.cm l rest f
    ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, hs, Nat.two_pow_pos _, h9, h10⟩ h11 h12 h13
    (by norm_num) hc cm_injOn_rows hf hLam

end Aggregate.Iop
