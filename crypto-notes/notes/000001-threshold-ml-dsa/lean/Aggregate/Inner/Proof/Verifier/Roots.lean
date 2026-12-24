import Aggregate.Inner.Proof.Verifier.Dense
import Aggregate.Inner.Proof.Verifier.RootsA
import Aggregate.Inner.Proof.Verifier.RootsB
import Aggregate.Inner.Proof.Verifier.RootsDefs
open Aggregate.Iop.Inner.Sum

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.XLink

open Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

attribute [local irreducible] blk pick wordNat

noncomputable def bitVal (m lr0 m1 : ℕ) (a b : Tab K) (row word bit : ℕ → E) : E :=
  ext3 10 (m + 8) 6 (fun i j l => if datP β m lr0 m1 a b j i l then 1 else 0) row word bit

noncomputable def linkVal (m lr0 : ℕ) (a : Tab K) (R bit low : ℕ → E) : E :=
  ext3 (m + 6) 10 6 (fun i j z => bitN β (slot (m + 6) lr0 a i (7168 + j)) z) (cat 4 (frm 2 bit) low)
    (cat 2 (frm 4 R) (cat 2 bit (frm 8 R))) (cat 2 (frm 6 R) R)

noncomputable def c2Val (m kp : ℕ) (b : Tab K) (R bit low : ℕ → E) (y : E) : E :=
  ext3 (8 - kp) (m + 7 + kp) 6 (fun c k z => bitN β (b c k) z) (frm (6 + kp) R)
    (cat 1 (fun _ => y) (cat m low R)) bit

theorem link_holds (m lr0 : ℕ) (a : Tab K) (R bit low : ℕ → E) (v : E) :
    (onBlockL R bit low v).Holds β (m + 6) lr0 10 a ↔ linkVal β m lr0 a R bit low = v := by
  refine Eq.congr_left (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [show (2 : ℕ) ^ 6 = 64 from rfl, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun z _ => ?_
  simp only [onBlockL, bitE_eq]
  ring

theorem c2_holds (m kp : ℕ) {g : Group} (hg : g.logMsg = m + 7 + kp) (hκ : 8 - kp ≤ g.kappa)
    (b : Tab K) (R bit low : ℕ → E) (y v : E) :
    (onC2 (m + 6) g R bit low y v).Holds β g b ↔ c2Val β m kp b R bit low y = v := by
  refine Eq.congr_left ?_
  have h := sum_eqv_pad hκ (P := cat (8 - kp) (frm (6 + kp) R) fun _ => 0) (y := frm (6 + kp) R)
    (fun k hk => cat_lt hk _ _) (fun k hk _ => if_neg (by omega)) fun c =>
      ∑ k ∈ range (2 ^ (m + 7 + kp)), eqv (m + 7 + kp) (cat 1 (fun _ => y) (cat m low R)) k *
        ∑ z ∈ range (2 ^ 6), eqv 6 bit z * bitN β (b c k) z
  rw [c2Val, ext3_nest, ← h]
  simp only [onC2, hg, show m + 7 + kp - 1 - (m + 6) = kp by omega, Nat.add_sub_cancel]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show (2 : ℕ) ^ 6 = 64 from rfl, ← Fin.sum_univ_eq_sum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [bitE_eq]
  ring

section Two
variable [CharP E 2]

theorem split_pt (m lr0 kp : ℕ) (hkp : kp ≤ 4) (a b : Tab K) (L : ℕ → E) :
    ext3 10 (m + 8) 6 (fun i j l => if datP β m lr0 (m + 6 + kp) a b j i l then 1 else 0)
        (fun k => L k) (fun k => L (sW m k)) (fun k => L (10 + k)) =
      (1 + L 20) * ext3 (m + 6) 10 6 (fun i j z => bitN β (slot (m + 6) lr0 a i (7168 + j)) z)
        (fun k => L (sPl k)) (fun k => L (sWd k)) (fun k => L (sBt k)) +
      L 20 * (1 + L (22 + m)) * (1 + L (22 + m + 1)) *
        ext3 (8 - kp) (m + 7 + kp) 6 (fun c k z => bitN β (b c k) z)
          (fun k => L (sPi (kp + k))) (fun k => L (sRow m k)) (fun k => L (10 + k)) := by
  have one (k : ℕ) : AffOn {k} fun p : ℕ → E => 1 + p k := (AffOn.const _ 1).add (AffOn.coord k)
  refine aff_ext (n := m + 24) (f := fun L => ext3 10 (m + 8) 6 _ (fun k => L ((fun k => k) k))
    (fun k => L (sW m k)) (fun k => L (10 + k))) (g := fun L => (1 + L 20) * ext3 (m + 6) 10 6 _
      (fun k => L (sPl k)) (fun k => L (sWd k)) (fun k => L (sBt k)) +
      L 20 * (1 + L (22 + m)) * (1 + L (22 + m + 1)) * ext3 (8 - kp) (m + 7 + kp) 6 _
        (fun k => L (sPi (kp + k))) (fun k => L (sRow m k)) (fun k => L (10 + k))) ?_ ?_
    (fun y _ => ?_) L
  · refine aff_ext3 _ (fun k => k) (sW m) (fun k => 10 + k) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> (try simp only [sW, Set.mem_Iio, ne_eq] at *) <;> (try split_ifs at *) <;> omega
  · refine AffOn.add (aff_mul (one 20) (aff_ext3 _ sPl sWd sBt {k | k < m + 24 ∧ k ≠ 20}
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_)
      (aff_mul (((AffOn.coord 20).mul (one (22 + m)) (Set.disjoint_singleton.2 (by omega))).mul
        (one (22 + m + 1)) (by simp; omega))
        (aff_ext3 _ (fun k => sPi (kp + k)) (sRow m) (fun k => 10 + k)
          {k | k < m + 24 ∧ k ≠ 20 ∧ k ≠ 22 + m ∧ k ≠ 22 + m + 1} ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        ?_ ?_ ?_) <;>
      intros <;> (try simp only [sPl, sWd, sBt, sPi, sRow, Set.mem_Iio, Set.mem_ofPred_eq,
        Set.mem_union, Set.mem_singleton_iff, ne_eq] at *) <;> (try split_ifs at *) <;> omega
  · beta_reduce
    rw [ext3_pick 10 (m + 8) 6 _ (fun k => k) (sW m) (fun k => 10 + k) y, ext3_pick _ _ _ _ sPl sWd sBt y,
      ext3_pick _ _ _ _ (fun k => sPi (kp + k)) (sRow m) (fun k => 10 + k) y]
    exact split_cube β m lr0 kp hkp a b y

theorem split_eq (m lr0 kp : ℕ) (hkp : kp ≤ 4) (a b : Tab K) (row word bit : ℕ → E) :
    bitVal β m lr0 (m + 6 + kp) a b row word bit =
      (1 + word (m + 6)) * linkVal β m lr0 a (cat 10 row (frm (m + 2) word)) bit word +
      word (m + 6) * (1 + word m) * (1 + word (m + 1)) *
        c2Val β m kp b (cat 10 row (frm (m + 2) word)) bit word (word (m + 6 + 1)) := by
  have h := split_pt β m lr0 kp hkp a b (cat 10 row (cat 6 bit (cat 6 (frm (m + 2) word) word)))
  have tac20 : cat 10 row (cat 6 bit (cat 6 (frm (m + 2) word) word)) 20 = word (m + 6) := rfl
  have tac22 : ∀ k, cat 10 row (cat 6 bit (cat 6 (frm (m + 2) word) word)) (22 + k) = word k :=
    fun k => by
      rw [show 22 + k = 10 + (6 + (6 + k)) by omega, cat_add, cat_add, cat_add]
  rw [tac20, tac22, add_assoc 22, tac22] at h
  rw [bitVal, linkVal, c2Val]
  refine (ext3_congr _ ?_ ?_ ?_).trans (h.trans (congrArg₂ (· + ·) (congrArg _ (ext3_congr _ ?_ ?_ ?_))
    (congrArg _ (ext3_congr _ ?_ ?_ ?_)))) <;>
  intro k hk <;> (try dsimp only [sW, sPl, sWd, sBt, sPi, sRow]) <;> (try split_ifs) <;>
    dsimp only [cat, frm] <;> split_ifs <;>
    first | omega | exact congrArg _ (by omega)

end Two

noncomputable def nibT (m lr0 m1 : ℕ) (G Gk : Fin 2 → ℕ → E) (a b : Tab K) : ℕ → ℕ → E := fun i p =>
  ∏ c ∈ range 4, if datP β m lr0 m1 a b (p / 16) i (4 * (p % 16) + c) then
    leafJ m G Gk (p / 16) (4 * (p % 16) + c) else 1

theorem top_nib (m lr0 m1 : ℕ) (G Gk : Fin 2 → ℕ → E) (a b : Tab K) {i : ℕ} (hi : i < 2 ^ 10)
    (q : ℕ) : top (m + 6) (nibT β m lr0 m1 G Gk a b) i q =
      planeRoot β (m + 6) lr0 m1 G Gk a b ⟨q / 32 % 2, Nat.mod_lt _ two_pos⟩
        (i / 64 + 16 * (q % 32)) (i % 64) := by
  have eπ : q / 16 / 2 % 2 = q / 32 % 2 := by omega
  rw [top_eq, planeRoot]
  by_cases hs : q / 16 % 2 = 0
  · rw [if_pos (show i / 64 + 16 * (q % 32) < 256 by omega)]
    refine prod_congr rfl fun x hx => prod_congr rfl fun c hc => ?_
    obtain ⟨e1, e2, e3⟩ := div16 m q x (mem_range.1 hx)
    have hc' := mem_range.1 hc
    simp only [datP, leafJ, leafS, e1, e2, e3, hs, if_true, eπ]
    rw [show 16 * (x / 16) + (4 * (x % 16) + c) / 4 = x by omega,
      show (4 * (x % 16) + c) % 4 = c by omega, show q % 16 = q % 32 by omega,
      show 64 * (x / 16) + (4 * (x % 16) + c) = 4 * x + c by omega]
  · rw [if_neg (show ¬ i / 64 + 16 * (q % 32) < 256 by omega),
      show i / 64 + 16 * (q % 32) - 256 = i / 64 + 16 * (q % 16) by omega]
    have e : 2 ^ (m + 4) = 16 * 2 ^ m := by ring
    have hsub : range (2 ^ (m + 4)) ⊆ range (2 ^ (m + 6)) :=
      range_subset_range.2 (Nat.pow_le_pow_right two_pos (by omega))
    rw [← prod_subset hsub fun x hx hx' => ?_]
    · conv_rhs => rw [show 2 ^ (m + 6) = 2 ^ (2 + (m + 4)) by rw [show 2 + (m + 4) = m + 6 by omega],
        prod_pow_add]
      refine prod_congr rfl fun x hx => prod_congr rfl fun c hc => ?_
      obtain ⟨e1, e2, e3⟩ := div16 m q x (mem_range.1 (hsub hx))
      have hx' : x / 16 < 2 ^ m := by have := mem_range.1 hx; omega
      simp only [datP, leafJ, leafS, e1, e2, e3, hs, if_false, eπ, hx', true_and, if_true]
      rw [show 64 * (x / 16) + (4 * (x % 16) + c) = 2 ^ 2 * x + c by omega]
    · refine prod_eq_one fun c _ => ?_
      obtain ⟨e1, e2, e3⟩ := div16 m q x (mem_range.1 hx)
      have hx' : ¬ x / 16 < 2 ^ m := by have := mem_range.not.1 hx'; omega
      simp only [datP, e1, e2, hs, if_false, hx', false_and]

theorem root_eq (m lr0 m1 : ℕ) (G Gk : Fin 2 → ℕ → E) (a b : Tab K) (p : ℕ → E) :
    ext2 10 6 (top (m + 6) (nibT β m lr0 m1 G Gk a b)) p =
      ext2 10 6 (fun i q => planeRoot β (m + 6) lr0 m1 G Gk a b ⟨q / 32 % 2, Nat.mod_lt _ two_pos⟩
        (i / 64 + 16 * (q % 32)) (i % 64)) p :=
  sum_congr rfl fun _ hi => sum_congr rfl fun _ _ => by
    rw [top_nib β m lr0 m1 G Gk a b (mem_range.1 hi)]

def back4 (n k : ℕ) : ℕ := if k < 4 then k else 4 + botBack n (k - 4)
def order4 (n k : ℕ) : ℕ := if k < 4 then k else 4 + botOrder n (k - 4)

theorem inv_back (m : ℕ) : Sum.Inv (m + 6 + 2) (botBack (m + 6)) (botOrder (m + 6)) := by
  constructor <;> intro k hk <;> simp only [botBack, botOrder] <;> split_ifs <;> omega

theorem inv_back4 (m : ℕ) : Sum.Inv (m + 6 + 2 + 4) (back4 (m + 6)) (order4 (m + 6)) := by
  constructor <;> intro k hk <;> simp only [back4, order4, botBack, botOrder] <;> split_ifs <;> omega

theorem pick_back4 (n w y : ℕ) : pick (w + 4) (back4 n) y / 16 = pick w (botBack n) (y / 16) ∧
    pick (w + 4) (back4 n) y % 16 = y % 16 := by
  have h := pick_step (n := w + 4) 4 w 0 (σ := back4 n) (fun k => 4 + botBack n k) y (by omega)
    (fun k hk => by simp [back4, hk]) fun k _ => by simp [back4]
  have h1 : blk 0 4 y = y % 2 ^ 4 :=
    eq_of_bits (blk_lt _ _ _) (Nat.mod_lt _ (by norm_num)) fun k hk => by
      rw [← pick_blk, testBit_pick hk, Nat.testBit_mod_two_pow]; simp [hk]
  have h2 : pick w (fun k => 4 + botBack n k) y = pick w (botBack n) (y / 2 ^ 4) :=
    eq_of_bits (pick_lt _ _ _) (pick_lt _ _ _) fun k hk => by
      rw [testBit_pick hk, testBit_pick hk, Nat.testBit_div_two_pow, add_comm]
  rw [h, h1, h2]
  norm_num only
  omega

theorem sum_eqv_perm {n : ℕ} {σ τ : ℕ → ℕ} (h : Sum.Inv n σ τ) (P : ℕ → E) (F : ℕ → E) :
    ∑ y ∈ range (2 ^ n), eqv n P y * F (pick n σ y) =
      ∑ x ∈ range (2 ^ n), eqv n (fun k => P (σ k)) x * F x := by
  rw [← sum_pick h fun x => eqv n (fun k => P (σ k)) x * F x]
  exact sum_congr rfl fun y _ => by rw [eqv_pick h]

noncomputable def datB (m lr0 m1 : ℕ) (a b : Tab K) (j i l : ℕ) : Bool :=
  decide (datP β m lr0 m1 a b (pick (m + 6 + 2) (botBack (m + 6)) j) i l)

noncomputable def leafH (m : ℕ) (G Gk : Fin 2 → ℕ → E) (x : ℕ) : E :=
  leafJ m G Gk (pick (m + 6 + 2) (botBack (m + 6)) (x / 64)) (x % 64)

theorem bot_in (m lr0 m1 : ℕ) (G Gk : Fin 2 → ℕ → E) (a b : Tab K) (p : ℕ → E) :
    ext2 10 (m + 6 + 2 + 4) (nibbles (datB β m lr0 m1 a b) (leafH m G Gk))
        (cat 14 p fun i => p (14 + botOrder (m + 6) i)) =
      ext2 10 (6 + (m + 6)) (nibT β m lr0 m1 G Gk a b) p := by
  rw [show 6 + (m + 6) = m + 6 + 2 + 4 by omega]
  refine sum_congr rfl fun i _ => ?_
  have hn : ∀ y, nibbles (datB β m lr0 m1 a b) (leafH m G Gk) i y =
      nibT β m lr0 m1 G Gk a b i (pick (m + 6 + 2 + 4) (back4 (m + 6)) y) := fun y => by
    obtain ⟨e1, e2⟩ := pick_back4 (m + 6) (m + 6 + 2) y
    unfold nibbles nibble nibT
    refine prod_congr rfl fun c hc => ?_
    have hc' := mem_range.1 hc
    simp only [datB, leafH, e1, e2, decide_eq_true_eq]
    rw [show (64 * (y / 16) + 4 * (y % 16) + c) / 64 = y / 16 by omega,
      show (64 * (y / 16) + 4 * (y % 16) + c) % 64 = 4 * (y % 16) + c by omega]
  rw [sum_congr rfl fun y _ => by rw [hn, mul_assoc], ← mul_sum, sum_eqv_perm (inv_back4 m),
    sum_congr rfl fun y _ => mul_assoc (eqv 10 p i) _ _, ← mul_sum,
    eqv_congr (p' := p) (fun k hk => cat_lt (by omega) _ _) i]
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  rw [eqv_congr (p' := fun k => p (10 + k)) fun k hk => ?_]
  have := (inv_back4 m).1 k hk
  simp only [cat, back4, order4] at this ⊢
  split_ifs at this ⊢ <;> first | rfl | omega | skip
  rw [show 10 + (4 + botBack (m + 6) (k - 4)) - 14 = 4 + botBack (m + 6) (k - 4) - 4 by omega]
  congr 1
  omega

theorem bot_bit (m lr0 m1 : ℕ) (a b : Tab K) (o : BotOut E) :
    o.BitHolds 10 (m + 6 + 2) (datB β m lr0 m1 a b) ↔
      bitVal β m lr0 m1 a b o.row (fun k => o.word (botBack (m + 6) k)) o.bit = o.value := by
  refine Eq.congr_left ?_
  rw [bitVal, ext3_nest]
  refine sum_congr rfl fun i _ => ?_
  rw [show m + 8 = m + 6 + 2 from rfl, ← sum_eqv_perm (inv_back m), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [datB, decide_eq_true_eq, mul_sum, mul_assoc]
  rfl

theorem cat_back4 (n : ℕ) (p : ℕ → E) :
    (cat 4 p fun k => p (4 + botBack n k)) = fun k => p (back4 n k) := by
  funext k; simp only [cat, back4]; split_ifs <;> rfl

theorem bot_table (m : ℕ) (G Gk : Fin 2 → ℕ → E) (o : BotOut E) :
    o.TableHolds (m + 6 + 2) (leafH m G Gk) ↔
      tabVal m G Gk o.rb (cat 4 o.tp fun k => o.tp (4 + botBack (m + 6) k))
        (cat 4 o.rt fun k => o.rt (4 + botBack (m + 6) k)) = o.dv := by
  refine Eq.congr_left ?_
  rw [tabVal, cat_back4, cat_back4, show m + 6 + 6 = m + 6 + 2 + 4 from rfl]
  refine Eq.trans (sum_congr rfl fun y _ => ?_) (sum_pick (inv_back4 m) _)
  obtain ⟨e1, e2⟩ := pick_back4 (m + 6) (m + 6 + 2) y
  rw [eqv_pick (inv_back4 m), eqv_pick (inv_back4 m), e1, e2]
  refine congrArg _ (prod_congr rfl fun c hc => ?_)
  have hc' := mem_range.1 hc
  rw [leafH, show (4 * y + c) / 64 = y / 16 by omega, show (4 * y + c) % 64 = 4 * (y % 16) + c by omega]

theorem sizes_cases {n : ℕ} {g : Group} (h : Sizes n g) : ∃ m kp, n = m + 6 ∧ kp ≤ 4 ∧
    g.logMsg = m + 7 + kp ∧ g.logMsg - 1 = m + 6 + kp ∧ 8 - kp ≤ g.kappa := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨n - 6, g.logMsg - 1 - n, by omega, by omega, by omega, by omega, by omega⟩

theorem roots_sound (hD : DenseStmt) (hB : BotStmt) : RootsStmt := by
  intro K E _ _ _ _ _ P κ hS hκ G Gk a b _ u pp y v h
  obtain ⟨m, kp, hn, hkp, hg, hg1, hk⟩ := sizes_cases hS
  unfold TailTrue
  unfold rootTab at h
  rw [hn, hg1, ← root_eq] at h
  rw [hn]
  refine Doomed.bind (fun l hl => Doomed.bind (fun o ho => ?_)
    (hB E 10 (m + 6 + 2) κ (datB P.β m P.lr0 (m + 6 + kp) a b) (leafH m G Gk) _ (by omega) (by omega)
      (le_four (d := 2) (by omega) hκ) (by rw [bot_in]; exact hl)))
    (hD E 10 6 (m + 6) κ _ _ (by omega) hκ h)
  refine doomed_send.2 fun w => doomed_check.2 fun hc => ?_
  by_cases hb : o.BitHolds 10 (m + 6 + 2) (datB P.β m P.lr0 (m + 6 + kp) a b)
  · refine Doomed.map (bases_sound m G Gk hκ _ _ _ _ fun e => ho ⟨hb, (bot_table m G Gk o).2 e⟩)
      fun t ht => ⟨ht.2.2.1, ht.2.2.2⟩
  · refine Doomed.map (doomed_of_false _ _) fun t ht => hb ?_
    rw [bot_bit, split_eq P.β m P.lr0 kp hkp, hc]
    have h1 := (link_holds P.β m P.lr0 a _ _ _ _).1 ht.1
    have h2 := (c2_holds P.β m kp hg hk b _ _ _ _ _).1 ht.2.1
    rw [← h1, ← h2]
    rfl

theorem roots_live (hD : DenseLiveStmt) (hB : BotLiveStmt) : RootsLiveStmt := by
  intro K E _ _ _ _ _ P δ hS h0 hδ G Gk a b _ u pp y v h
  obtain ⟨m, kp, hn, hkp, hg, hg1, hk⟩ := sizes_cases hS
  have h1 : δ < 1 := hδ.trans_le (sub_le_self _ (by positivity))
  unfold TailTrue
  unfold rootTab at h
  rw [hn, hg1, ← root_eq] at h
  rw [hn]
  refine nd_bind (fun l hl => nd_bind (fun o ho => ?_)
    (hB E 10 (m + 6 + 2) δ (datB P.β m P.lr0 (m + 6 + kp) a b) (leafH m G Gk) _ (by omega) (by omega)
      h0 hδ (by rw [bot_in]; exact hl)))
    (hD E Unit 10 6 (m + 6) δ _ _ (by omega) h0 h1 h).1
  refine nd_send (linkVal P.β m P.lr0 a (cat 10 o.row (frm (m + 2) fun k => o.word (botBack (m + 6) k)))
      o.bit fun k => o.word (botBack (m + 6) k),
    c2Val P.β m kp b (cat 10 o.row (frm (m + 2) fun k => o.word (botBack (m + 6) k))) o.bit
      (fun k => o.word (botBack (m + 6) k)) (o.word (botBack (m + 6) (m + 6 + 1)))) (nd_check ?_ ?_)
  · rw [← (bot_bit P.β m P.lr0 _ a b o).1 ho.1, split_eq P.β m P.lr0 kp hkp]
    rfl
  · refine nd_bind (fun t ht => ?_)
      (bases_live m G Gk h0 h1 _ _ _ _ (fun k hk' => ?_) ((bot_table m G Gk o).1 ho.2.1))
    · exact fun hn => doomed_ret.1 hn ⟨(link_holds P.β m P.lr0 a _ _ _ _).2 rfl,
        (c2_holds P.β m kp hg hk b _ _ _ _ _).2 rfl, ht.1, ht.2⟩
    · rw [cat_back4, cat_back4]
      exact ho.2.2 _ ((inv_back4 m).1 k hk').1

end Aggregate.Iop.Inner.XLink
