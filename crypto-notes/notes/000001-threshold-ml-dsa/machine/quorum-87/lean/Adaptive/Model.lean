import Adaptive.JDef
import Adaptive.Num
import Model.AG.Chain
set_option exponentiation.threshold 400
/-! From the typed game to the bounds. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AK E2E.AX E2E.AG E2E.Fig Spec Classical
noncomputable section

/-- The typed game for W and the budgets z, with e calls at the end, on the store S. -/
def typed (W : Num → Com) (z : Size) {α : Type} (B : RAdvA K α) (fin : EndA K α) (S : Codec → Nat → Nat → Sys (BQA K) (BAA K)) : Rat :=
  rplayA (setupOf W) z.cap z.n false BorneA B fin (S codec z.k z.r)
def Size.Holds (z : Size) (e : Nat) {α : Type} (B : RAdvA K α) : Prop :=
  WithinA B (z.q + 2 ^ 32 * (z.n + e)) (z.q + 2 ^ 32 * (z.n + e)) (2 * (z.n + e)) (z.n + e)
/-- What the join gives for the chance x on the code. -/
def JoinedA (x : Rat) (W : Num → Com) (z : Size) (e : Nat) {α : Type} (B : RAdvA K α) (fin : EndA K α) : Prop :=
  x ≤ 21 / 20 * (typed W z B fin (boxRA K) + byteLoss (z.all e)) ∧ z.Holds e B
/-- The adversary against ML-KEM, and the three solvers. -/
def kemOf (W : Num → Com) (z : Size) {α : Type} (B : RAdvA K α) : KemA := kemA codec (setupOf W) z.cap z.n false B
def redOf (simR : AG.SimR K) (sim : SimB) (W : Num → Com) (z : Size) (B : RAdvA K Out) : RedA :=
  let F := forgerA simR sim codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false a1025 B
  ⟨distOf F, solveOf F, kemOf W z B⟩
end

theorem setsOf {W : Num → Com} {ν : Nat} (h : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) : AL.Sets (setupOf W) ν := fun d => by
  rw [show setupOf W = setup W fun d => (h d).1 from dif_pos _]
  have n : (comAt W d).N ≤ 128 := (h _).1.2.2.2.1
  have l := List.Nodup.length_le_of_subset (List.nodup_range.filter (· ∈ (comAt W d).bad)) (l₂ := ((cmtOf (comAt W d) d).parties.filter
      (cmtOf (comAt W d) d).cor).map Fin.val) fun i m => have a : i < (comAt W d).N := List.mem_range.1 (List.mem_filter.1 m).1
    List.mem_map.2 ⟨⟨i, by omega⟩, List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true a⟩, (List.mem_filter.1 m).2⟩, rfl⟩
  rw [List.length_map] at l
  refine Nat.le_trans (E2E.AD.UB.B_more _ (m := (comAt W d).spare) ?_) (sets_eq _ _ ▸ (h _).2)
  show (2 * (comAt W d).f + 1 - 1) / 2 - ((cmtOf (comAt W d) d).parties.filter (cmtOf (comAt W d) d).cor).length ≤ _
  unfold Com.spare; omega
theorem arB {x a b y k l c D : Rat} (h1 : x ≤ 21 / 20 * (a + c)) (h2 : a ≤ b + (k + l)) (h3 : b ≤ y) (h4 : l + c ≤ D) :
    x ≤ 21 / 20 * (y + k + D) := by grind
variable {W : Num → Com} {z : Size} {γ x y : Rat}
theorem arJ {x t a b c l : Rat} (h : x ≤ 21 / 20 * (t + a) + b + c) (h0 : 0 ≤ b + c) (k : a + (b + c) ≤ l) : x ≤ 21 / 20 * (t + l) := by grind
theorem JoinedA.of {e N m : Nat} {α : Type} {B : RAdvA K α} {fin : EndA K α}
    (h : x ≤ 21 / 20 * (typed W z B fin (boxRA K) + (N : Rat) ^ 2 / 2 ^ 512) + 1 / 2 ^ 278 + m / 2 ^ 528) (hN : N ≤ z.all e) (hm : m ≤ z.all e)
    (b : z.Holds e B) : JoinedA x W z e B fin :=
  ⟨arJ h (Rat.add_nonneg (by decide +kernel) (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) (byteLoss_le hN hm), b⟩
theorem below_gen (H : StmtStoreA K) (hγ : Spread γ) {e : Nat} {α : Type} {B : RAdvA K α} (J : z.Holds e B) {a b : Rat}
    (h1 : x ≤ 21 / 20 * (a + byteLoss (z.all e))) (h2 : ∀ δ, K.toKem.Good δ γ → a ≤ b + (advOpen K z.k z.r (kemOf W z B) +
      roLossA ⟨z.n, z.k, z.r⟩ γ (z.q + 2 ^ 32 * (z.n + e)) (2 * (z.n + e)))) (h : b ≤ y) : Below x y (kemOf W z B) z e γ := by
  obtain ⟨δ, G⟩ := kem_good hγ
  obtain ⟨-, b, c⟩ := H codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false _ _ _ _ _ B J
  exact ⟨arB h1 (h2 δ G) h (smallA_le (SK.γ_nonneg G) (by unfold Size.all; omega)), b.mono (by omega), c.mono (by unfold Size.all; omega)⟩
/-- The terms of the store, for each end. -/
theorem below_of (H : StmtStoreA K) (hγ : Spread γ) (hn : z.n ≤ 2 ^ 59) {e : Nat} {α : Type} {B : RAdvA K α} {fin : EndA K α} (hf : OnlyHA fin)
    (J : JoinedA x W z e B fin) (h : typed W z B fin (boxLE K) ≤ y) : Below x y (kemOf W z B) z e γ :=
  below_gen H hγ J.2 J.1 (fun δ G => (H codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false _ _ _ _ _ B J.2).1 δ γ fin G (by dsimp only; omega) hf) h
theorem checks_eq (z : Size) (ν : Nat) : (z.cap.run : Rat) * (((ν + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) = checks z ν := by
  simp only [Size.cap, checks, Rat.div_def, Rat.mul_assoc]
theorem sets_wide {U : Setup} {ν : Nat} (h : AL.Sets U ν) (cap : Caps) : AL.Sets (wide U cap) ν := fun _ => h _
/-- The chain below the store, for each end of a forgery. -/
theorem parts_of {simR sim S} (H : HopsA K simR S sim) {ν : Nat} (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hn : z.n ≤ 2 ^ 59)
    {B : RAdvA K Out} (J : z.Holds 0 B) {G : End} (hG : G.Ok) :
    Parts G z.cap (callers simR sim codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false G B)
      (z.q + 2 ^ 32 * z.n + 600 * (2 * z.n) + 384 * (2 ^ 19 * (2 * z.n)) + 3) (8 * (2 ^ 19 * (2 * z.n)))
      (typed W z B (rforgedN G) (boxLE K)) (checks z ν) := by
  obtain ⟨a, ε, b, d⟩ := lower H.low hG (sets_wide (setsOf hW) z.cap) z.cap
    (H.refB codec (setupOf W) z.cap z.n z.k z.r false _ B _ _ _ _ J)
  have r := H.ref codec (setupOf W) z.cap z.n z.k z.r false (by omega) G B
  rw [checks_eq] at b
  exact ⟨a, ε, PG.weaken_le r Rat.le_refl |> fun t => Rat.le_trans t b, d⟩
theorem arC {t c c' g v s s' y : Rat} (hg : 0 ≤ g) (h : t - c ≤ g * (v + s)) (l : s ≤ s') (k : c ≤ c' + y) : t ≤ g * (v + s') + c' + y := by
  have := Rat.mul_le_mul_of_nonneg_left l hg
  grind
attribute [local irreducible] koAll2 in
/-- The lattice part, for any callers T of the functionality with the call chalIx. -/
theorem bounds_gen (hq : z.q ≤ 2 ^ 252) (hn : z.n ≤ 2 ^ 59) {T : Nat → Env → Adv2} {a b ν : Nat} {t c : Rat} (P : Parts .one z.cap T a b t c)
    (le : a + 1026 * b + 4 ≤ z.all 0) (hc : c ≤ checks z ν + y) {D : KemA} (h : ∀ v, t ≤ v → Below x v D z 0 γ) :
    Bounds x y ⟨distOf (koAll2 a1025 z.cap.blk z.cap.kg T), solveOf (koAll2 a1025 z.cap.blk z.cap.kg T), D⟩ z ν γ := by
  obtain ⟨w, ε, s, r⟩ := P
  simp only [succ3, prog3N_one] at r
  have m : z.all 0 ≤ 2 ^ 255 := by unfold Size.all; omega
  have u := tail holds1025 tier62 (n := z.cap.blk) (by simp only [Size.cap]; omega) (by omega) _ w ε s r
  exact ⟨h _ (arC Rat.natCast_nonneg u (seeds3_le (by omega)) hc), fun sb M v => ((asks2 a1025 _ _ w (Nat.le_refl _)).2.1 sb M v).mono (by omega)⟩
theorem forged_one : rforgedN (K := K) .one = rforgedA := by funext E o U s; exact rforgedN_one ..
theorem bounds_of {simR sim S} (H : HopsA K simR S sim) {ν : Nat} (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hγ : Spread γ)
    (hq : z.q ≤ 2 ^ 252) (hn : z.n ≤ 2 ^ 59) {B : RAdvA K Out} (J : JoinedA x W z 0 B rforgedA) : Bounds x 0 (redOf simR sim W z B) z ν γ :=
  bounds_gen hq hn (parts_of H hW hn J.2 End.one_ok) (by unfold Size.all; omega) (le_of_eq' (Rat.add_zero _).symm) fun _ h =>
    below_of H.store hγ hn (forged_one ▸ onlyH_forgedN .one) J (forged_one ▸ h)
end Threshold.Moulin
