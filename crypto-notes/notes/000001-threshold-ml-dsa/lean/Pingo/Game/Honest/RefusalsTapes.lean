import Pingo.Game.Honest.RefusalsDraws
import Pingo.Game.Honest.Random
import Pingo.Masks.Main

/-! # Pingo, an honest run: masks that are too long, over uniform tapes -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
open Pingo.Coin (rows)
open Relation (Fits Leaf Later masks)
open scoped ENNReal
variable {Γ : Family}

theorem unif_project {I κ : Type} {V : I → Type} [Fintype (∀ i, V i)] [Finite I] [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {s : κ → I} (hs : Injective s) [Fintype (∀ k, V (s k))] (F : (∀ k, V (s k)) → ℝ≥0∞) :
    mean (unif (∀ i, V i)) (fun f => F fun k => f (s k)) = mean (unif (∀ k, V (s k))) F := by
  have : Fintype (∀ i : {i // ¬ i ∈ Set.range s}, V i) := Fintype.ofFinite _
  let u : (∀ i, V i) ≃ (∀ k, V (s k)) × ∀ i : {i // ¬ i ∈ Set.range s}, V i :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range s) V).trans
      (((Equiv.ofInjective s hs).piCongrLeft fun i : Set.range s => V i).symm.prodCongr (.refl _))
  refine (mean_unif_congr u fun y => F y.1).trans ?_
  rw [mean_unif_prod]; simp only [mean_const]

/-- Some shift up to `2^(x.size + 13)` misses the length under the mask `x` of place `j`. -/
def Wide (T : Tapes Γ) (L : Layout Γ) (j : Place Γ) (x : Masked Γ) : Prop :=
  ∃ D : ℤ, |D| ≤ 2 ^ (x.size + 13) ∧ ¬ Fits (x.size + Γ.row.extra) (D + value (without j (piecesAt T L x)))
theorem size_le (x : Masked Γ) : x.size ≤ 63 := by
  rcases x with _ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩
  · exact (by decide : 14 ≤ 63)
  · cases e <;> simp [Masked.size, Leaf.size]
  · cases e <;> simp only [Masked.size, Later.size] <;> first | omega | (split_ifs <;> omega)
theorem wide_rare (hr : Γ.row ∈ rows) (L : Layout Γ) (j : Place Γ) {ι : Type} [Fintype ι] {nm : ι → Masked Γ} (inj : Injective nm)
    (few : Fintype.card ι ≤ 311) : mean (unif (Tapes Γ)) (fun T => ind (∃ e, Wide T L j (nm e))) ≤ 2⁻¹ ^ 51 := by
  have h := (Masks.overflowProof _ hr).2 j ι ι 256 id (fun e => (nm e).size) (fun _ => 0) few fun e => by
    have := size_le (nm e); simp only [Masks.width]; omega
  rw [← mean_ind, Masks.streams, mean_map'] at h
  have : Fintype (∀ p : Finset (Party Γ) × Cell Γ, p.2.Ans) := Fintype.ofFinite _
  let u : Tapes Γ ≃ ∀ p : Finset (Party Γ) × Cell Γ, p.2.Ans := ⟨fun T p => T p.1 p.2, fun f G c => f (G, c), fun _ => rfl, fun _ => rfl⟩
  let s (k : ι × Sets Γ.row.T Γ.row.f) : Finset (Party Γ) × Cell Γ := (L.group k.2, .piece (nm k.1))
  have hs : Injective s := fun k l e => Prod.ext (inj (Cell.piece.inj (congrArg Prod.snd e))) <|
    Subtype.ext <| Finset.ext fun p => by rw [← not_iff_not, ← mem_group L, ← mem_group L, show L.group k.2 = _ from congrArg Prod.fst e]
  let F (b : ι × Sets Γ.row.T Γ.row.f → Fin 256 → Bool) : ℝ≥0∞ := ind (∃ e D, |D| ≤ 2 ^ ((nm e).size + 13) ∧
    ¬ Fits ((nm e).size + Γ.row.extra) (D + Masks.mask j ((nm e).size + 43) (fun U => Masks.fill (b (e, U))) 0))
  have : Fintype (∀ k, (s k).2.Ans) := Fintype.ofFinite _
  have k₁ := mean_unif_congr u fun f => F fun k => f (s k)
  have k₂ := unif_project (V := fun p : Finset (Party Γ) × Cell Γ => p.2.Ans) hs F
  refine (k₁.trans k₂).trans_le ?_
  convert h using 2
  · congr 1; exact Subsingleton.elim _ _
  · rfl

variable {T : Tapes Γ} {L : Layout Γ} {j : Place Γ}
/-- Some mask of the proof with the name `n` is too long. -/
def Long (T : Tapes Γ) (L : Layout Γ) (j : Place Γ) (n : Name Γ) : Prop := (∃ t, Wide T L j (.kappa n.pid (turnOf j n.b) n.i t)) ∨
  (∃ e, Wide T L j (.leaf n.pid n.b n.i e)) ∨ ∃ e, Wide T L j (.later n.ct n.k n.i e)
theorem kappa_le {x : Part} (hr : Γ.row ∈ rows) (hx : x.Passes Γ.row) (t) : |x.kappa t| ≤ 2 ^ (Relation.kappaSize + 13) :=
  ((Squares.room _ _ hx).2.2.2.1 (Relation.allTuned _ hr).deviation t).le.trans (pow_le_pow_right₀ one_le_two (by omega))
theorem passes_congr {κ a u ϱ n s s' r c M σ o o'} (h : (⟨κ, a, u, ϱ, n, s⟩ : Squares.Secrets).Passes r ⟨c, M, σ, o⟩) :
    (⟨κ, a, u, ϱ, n, s'⟩ : Squares.Secrets).Passes r ⟨c, M, σ, o'⟩ := h
theorem later_le {x : Relation.Shared ℤ} {s : Fin 13 → ℤ} (tab : ∀ e, |Squares.distance s x e| ≤ 2 ^ (e.size + 4))
    (half : ∀ l, |x.later (.half l)| ≤ 2 ^ 13) (e : Later) : |x.later e - e.centre| ≤ 2 ^ (e.size + 13) := by
  have := (tab (.inr e)).trans (pow_le_pow_right₀ one_le_two (show e.size + 4 ≤ e.size + 13 by omega))
  cases e
  case half l => exact (sub_zero (x.later (.half l))).symm ▸ half l
  all_goals exact this
theorem half_le (hr : Γ.row ∈ rows) (n : Name Γ) (l) : |value (without j ((masksAt T L n j).sums l)) / 2| ≤ 2 ^ 13 := by
  have a := Relation.abs_mask_le (i := j) (k := 1) (p := (masksAt T L n j).sums l) fun U _ => by
    simp only [masksAt]; cases bitsAt T L n.pid n.b n.k j l U <;> simp
  have b := (Masks.overflowProof _ hr).1
  have z : 0 ≤ value (without j ((masksAt T L n j).sums l)) := sum_nonneg fun U _ => by
    unfold without; split_ifs; exacts [le_rfl, Int.natCast_nonneg _]
  rw [abs_le] at a ⊢; omega
theorem leaf_short (E : Exactly Γ) {l h} (leaf : (l, h) ∈ Γ.draws.fix.support) (t) : |l (.dir t)| ≤ 2 ^ 13 := by
  obtain ⟨r, _, tw, draws, _⟩ := Γ
  obtain rfl : draws = exact r tw := E.2.1
  exact leaf_le leaf t
attribute [local irreducible] value Fits in
theorem long_of_failing (E : Exactly Γ) {x : Part} (hx : x.Passes Γ.row) {w c o o'} (void : ¬ Γ.tw.void w) {n : Name Γ} {a : Secret Γ} {ϱ h}
    (leaf : (a.leaf, h) ∈ Γ.draws.fix.support) (fair : (secrets x a ϱ (masks j (masksAt T L n j))).Honest Γ.row (publicOf c w o))
    (pass : Enters x (publicOf c w o') a ϱ) (f : Failing T L j x n (publicOf c w o) a ϱ) : Long T L j n := by
  have short := leaf_short E leaf
  obtain ⟨hr, e, fit⟩ := E
  have pass' : (secrets x a ϱ (masks j (masksAt T L n j))).Passes Γ.row (publicOf c w o) := passes_congr pass
  have tab := (Squares.sizes Γ.row (publicOf c w o) (secrets x a ϱ (masks j (masksAt T L n j))) (Γ.tw.turn w)
    (masks j (masksAt T L n j)).sums (Relation.allTuned _ hr) ((fit w).2 void) fair short (fun _ => .inl rfl) pass').1.each
  by_contra k
  simp only [Long, Wide, not_or, not_exists, not_and, not_not] at k
  refine f.elim (· pass') fun f => f ⟨fun t => ?_, fun e => ?_, fun e => ?_⟩
  · exact k.1 t (x.kappa t) (kappa_le hr hx t)
  · exact k.2.1 e _ ((tab (.inl e)).trans (pow_le_pow_right₀ one_le_two (show e.size + 4 ≤ e.size + 13 by omega)))
  · exact k.2.2 e _ (later_le tab (half_le hr n) e)

theorem vaultRefuses : VaultRefuses := fun Γ g bad z part L j b A w c salt name' E ⟨hx, void, hc⟩ => by
  have first := (entriesFail Γ A _ w c salt 0 (fun _ _ _ _ => True) E ⟨hx, void, hc⟩).trans (mul_le_of_le_one_right' (PMF.coe_le_one _ _))
  rw [← mean_ind_true] at first ⊢
  simp only [failing, refusing, mean_bind', mean_pure', true_and] at first ⊢
  let name y : Name Γ := { name' y with b }
  have nb y : (name y).b = b := rfl
  have step (T) (a) (ha : a ∈ (attempt A (part (L.team b)) w c salt).support) : mean (fixed g ((prove part L j (name a)
      (publicOf (c a.nonce) w (Coin.shown a.score (Coin.mask j (bitsAt T L (name a).pid b (name a).k j)))) a).serve
      ((scheme Γ).link bad (L.S j)) { z with tapes := T })) (fun r => ind (r.1 = none)) ≤
      mean (Γ.draws.radius a.held) (fun ϱ => ind (¬ Enters (part (L.team b)) (publicOf (c a.nonce) w 0) a ϱ)) +
        ind (Long T L j (name a)) := by
    rw [← mean_map _ (fun r : Option Proof × Ideal Γ => r.1 = none) ind, refuses_proof, mean_map, ← mean_add_const, nb]
    refine mean_mono _ fun ϱ hϱ => (ind_mono fun f => or_iff_not_imp_left.2 fun p => ?_).trans (ind_or_le ..)
    obtain ⟨l, hl, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨y, hy, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨n, hn, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    refine long_of_failing E hx void hl ?_ (not_not.1 p) f
    have m := mask_sums T L (name ⟨l.1, salt, n.2, y.1, n.1⟩) j (part (L.team b)) ⟨l.1, salt, n.2, y.1, n.1⟩ ϱ
    rw [nb _] at m
    dsimp only
    rw [← m]
    exact exactDraws Γ A _ E.1 E.2.1 E.2.2 hx w _ void (hc _) l hl y hy n hn ϱ hϱ _
  refine (mean_mono _ fun T _ => (mean_mono _ (step T)).trans_eq (mean_add ..)).trans ?_
  rw [mean_add, mean_const, mean_comm]
  refine add_le_add first (mean_le _ fun a _ => ?_)
  let nm : Relation.Entry → Masked Γ := Sum.elim (.leaf (name a).pid (name a).b (name a).i)
    (.later (name a).ct (name a).k (name a).i)
  have inj : Injective nm := by rintro (e | e) (e' | e') h <;> cases h <;> rfl
  refine (mean_ind_or_le ..).trans ((add_le_add (wide_rare E.1 L j (fun _ _ h => by cases h; rfl) (by simp))
    ((mean_ind_mono _ fun T _ h => ?_).trans (wide_rare E.1 L j inj Relation.order.2.2.1.le))).trans_eq ?_)
  · exact h.elim (fun ⟨e, h⟩ => ⟨.inl e, h⟩) fun ⟨e, h⟩ => ⟨.inr e, h⟩
  · rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
end Pingo.Honest
