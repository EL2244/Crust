import Aggregate.Inner.Proof.Verifier.Roots
import Aggregate.Unregistered.Proof.Inner.RootsA
import Aggregate.Unregistered.Proof.Inner.RootsB
import Aggregate.Unregistered.Proof.Key.Side
import Aggregate.Unregistered.Statement.Inner.RootsDefs
open Aggregate.Circuit.Rounds.Circ.Slot

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Any.XLink

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.XLink (cat frm onC2 cat_lt cat_add le_four bitN bitE_eq ext3 ext3_nest ext3_congr aff_ext3 ext3_pick blk sWd sBt sPi c2Val c2_holds)
open Aggregate.Circuit.Unregistered (sigWord wordAt lane31)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

attribute [local irreducible] blk pick wordNat

noncomputable def bitVal (m lr0 m1 : ℕ) (a b : Tab K) (row word bit : ℕ → E) : E :=
  ext3 10 (m + 10) 6 (fun i j l => if datP β m lr0 m1 a b j i l then 1 else 0) row word bit

noncomputable def linkVal (m lr0 : ℕ) (a : Tab K) (R bit low : ℕ → E) : E :=
  ext3 (m + 6) 10 6 (fun i j z => bitN β (slot (m + 6) lr0 a i (sigWord (7168 + j))) z) (cat 4 (frm 2 bit) low)
    (cat 2 (frm 4 R) (cat 2 bit (frm 8 R))) (cat 2 (frm 6 R) R)

noncomputable def laneVal (m lr0 : ℕ) (a : Tab K) (R bit low : ℕ → E) (s0 : E) : E :=
  ext3 (m + 6) 12 6 (fun i j z => bitN β (slot (m + 6) lr0 a i (126976 + j)) z) (cat 3 (frm 3 bit) low)
    (cat 7 (cat 8 (frm 6 R) fun _ => s0) (cat 3 bit (frm 7 (cat 8 (frm 6 R) fun _ => s0)))) R

def rowStar (m : ℕ) (row word : ℕ → E) : ℕ → E := cat 10 row fun k => if k < 4 then word (m + 3 + k) else 0

theorem linkAt_ext3 (n lr0 : ℕ) (q : Fin 4) (a : Tab K) (pl bt wd : ℕ → E) (v : E) :
    LinkAt β n lr0 q ⟨pl, fun b w => eqv 6 bt b * eqv (linkLen q) wd w, v⟩ a ↔
      ext3 n (linkLen q) 6 (fun i j z => bitN β (slot n lr0 a i (linkBase q + j)) z) pl wd bt = v := by
  refine Eq.congr_left (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [show (2 : ℕ) ^ 6 = 64 from rfl, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun z _ => ?_
  simp only [bitE_eq]
  ring

theorem lane_holds (m lr0 : ℕ) (a : Tab K) (R bit low : ℕ → E) (s0 v : E) :
    LinkAt β (m + 6) lr0 2 (onLane R bit low s0 v) a ↔ laneVal β m lr0 a R bit low s0 = v :=
  linkAt_ext3 β (m + 6) lr0 2 a _ _ _ v

section Two
variable [CharP E 2]

theorem sum_blockL (f wd : ℕ → E) :
    ∑ w ∈ range (2 ^ 14), eqv 14 (cat 8 wd (cat 4 (fun _ => 1) (frm 8 wd))) w * f (114688 + w) =
      ∑ w ∈ range (2 ^ 10), eqv 10 wd w * f (sigWord (7168 + w)) := by
  have h := (Circuit.Unregistered.side_all.2.2 E f wd wd).1
  have e : ∀ n (x : ℕ → E) j, Each.eqN n x j = eqv n x j := fun n x j => by
    simp only [Each.eqN, eqv, CharTwo.sub_eq_add]
  simp only [Each.ext, e] at h
  rw [← h]
  refine sum_congr rfl fun w _ => congrArg (· * _) (eqv_congr (fun k hk => ?_) w)
  simp only [cat, frm]
  split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)

theorem link_holds (m lr0 : ℕ) (a : Tab K) (R bit low : ℕ → E) (v : E) :
    LinkAt β (m + 6) lr0 0 (onBlockL R bit low v) a ↔ linkVal β m lr0 a R bit low = v := by
  refine (linkAt_ext3 β (m + 6) lr0 0 a _ _ _ v).trans (Eq.congr_left ?_)
  rw [linkVal, ext3_nest, ext3_nest]
  exact sum_congr rfl fun i _ => congrArg _ (sum_blockL
    (fun j => ∑ l ∈ range (2 ^ 6), eqv 6 (cat 2 (frm 6 R) R) l * bitN β (slot (m + 6) lr0 a i j) l) _)

theorem aff_peel {u : Set ℕ} {f g : (ℕ → E) → E} {j : ℕ} (hf : AffOn {j} f) (hj : j ∈ u)
    (hg : AffOn {k | k ∈ u ∧ k ≠ j} g) : AffOn u fun p => f p * g p :=
  aff_mul hf hg (fun _ hk h => h.2 hk) (fun _ hk => hk ▸ hj) fun _ hk => hk.1

theorem split_pt (m lr0 kp : ℕ) (hkp : kp ≤ 8) (a b : Tab K) (L : ℕ → E) :
    ext3 10 (m + 10) 6 (fun i j l => if datP β m lr0 (m + 6 + kp) a b j i l then 1 else 0)
        (fun k => L k) (fun k => L (sW m k)) (fun k => L (10 + k)) =
      (1 + L 21) * ((1 + L 20) * ((1 + L (23 + (m + 2))) *
        ext3 (m + 6) 10 6 (fun i j z => bitN β (slot (m + 6) lr0 a i (sigWord (7168 + j))) z)
          (fun k => L (sPl k)) (fun k => L (sWd k)) (fun k => L (sBt k)))) +
      (1 + L 21) * (L 20 * ((1 + L (23 + m)) * ((1 + L (23 + (m + 1))) * ((1 + L (23 + (m + 2))) *
        ext3 (8 - kp) (m + 7 + kp) 6 (fun c k z => bitN β (b c k) z)
          (fun k => L (sPi (kp + k))) (fun k => L (sRow m k)) (fun k => L (10 + k)))))) +
      L 21 * ((1 + L 22) *
        ext3 (m + 6) 12 6 (fun i j z => bitN β (slot (m + 6) lr0 a i (126976 + j)) z)
          (fun k => L (sLp k)) (fun k => L (sLw k)) (fun k => L k)) := by
  have one (k : ℕ) : AffOn {k} fun p : ℕ → E => 1 + p k := (AffOn.const _ 1).add (AffOn.coord k)
  refine aff_ext (n := m + 26) (f := fun L => ext3 10 (m + 10) 6 _ (fun k => L ((fun k => k) k))
    (fun k => L (sW m k)) (fun k => L (10 + k)))
    (g := fun L => (1 + L 21) * ((1 + L 20) * ((1 + L (23 + (m + 2))) *
        ext3 (m + 6) 10 6 _ (fun k => L (sPl k)) (fun k => L (sWd k)) (fun k => L (sBt k)))) +
      (1 + L 21) * (L 20 * ((1 + L (23 + m)) * ((1 + L (23 + (m + 1))) * ((1 + L (23 + (m + 2))) *
        ext3 (8 - kp) (m + 7 + kp) 6 _
          (fun k => L (sPi (kp + k))) (fun k => L (sRow m k)) (fun k => L (10 + k)))))) +
      L 21 * ((1 + L 22) * ext3 (m + 6) 12 6 _
        (fun k => L (sLp k)) (fun k => L (sLw k)) (fun k => L ((fun k => k) k)))) ?_ ?_ (fun y _ => ?_) L
  · refine aff_ext3 _ (fun k => k) (sW m) (fun k => 10 + k) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> (try simp only [sW, Set.mem_Iio, ne_eq] at *) <;> (try split_ifs at *) <;> omega
  · refine (AffOn.add ?_ ?_).add ?_
    · refine aff_peel (one _) ?_ (aff_peel (one _) ?_ (aff_peel (one _) ?_
        (aff_ext3 _ sPl sWd sBt _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))) <;>
      intros <;> (try simp only [sPl, sWd, sBt, Set.mem_Iio, Set.mem_ofPred_eq, ne_eq] at *) <;>
        (try split_ifs at *) <;> omega
    · refine aff_peel (one _) ?_ (aff_peel (AffOn.coord _) ?_ (aff_peel (one _) ?_ (aff_peel (one _) ?_
        (aff_peel (one _) ?_ (aff_ext3 _ (fun k => sPi (kp + k)) (sRow m) (fun k => 10 + k) _
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))))) <;>
      intros <;> (try simp only [sPi, sRow, Set.mem_Iio, Set.mem_ofPred_eq, ne_eq] at *) <;>
        (try split_ifs at *) <;> omega
    · refine aff_peel (AffOn.coord _) ?_ (aff_peel (one _) ?_
        (aff_ext3 _ sLp sLw (fun k => k) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)) <;>
      intros <;> (try simp only [sLp, sLw, Set.mem_Iio, Set.mem_ofPred_eq, ne_eq] at *) <;>
        (try split_ifs at *) <;> omega
  · beta_reduce
    rw [ext3_pick 10 (m + 10) 6 _ (fun k => k) (sW m) (fun k => 10 + k) y, ext3_pick _ _ _ _ sPl sWd sBt y,
      ext3_pick _ _ _ _ (fun k => sPi (kp + k)) (sRow m) (fun k => 10 + k) y,
      ext3_pick _ _ _ _ sLp sLw (fun k => k) y]
    exact split_cube β m lr0 kp hkp a b y

theorem split_eq (m lr0 kp : ℕ) (hkp : kp ≤ 8) (a b : Tab K) (row word bit : ℕ → E) :
    bitVal β m lr0 (m + 6 + kp) a b row word bit =
      mix (m + 6) word (word (m + 6 + 1)) (word (m + 6 + 2)) (word (m + 6 + 3))
        (linkVal β m lr0 a (rowStar m row word) bit word)
        (c2Val β m kp b (rowStar m row word) bit word (word (m + 6 + 3)))
        (laneVal β m lr0 a (rowStar m row word) bit word (word (m + 6 + 1))) := by
  have h := split_pt β m lr0 kp hkp a b (cat 10 row (cat 6 bit (cat 7 (frm (m + 3) word) word)))
  have t20 : cat 10 row (cat 6 bit (cat 7 (frm (m + 3) word) word)) 20 = word (m + 6 + 1) := rfl
  have t21 : cat 10 row (cat 6 bit (cat 7 (frm (m + 3) word) word)) 21 = word (m + 6 + 2) := rfl
  have t22 : cat 10 row (cat 6 bit (cat 7 (frm (m + 3) word) word)) 22 = word (m + 6 + 3) := rfl
  have t23 : ∀ k, cat 10 row (cat 6 bit (cat 7 (frm (m + 3) word) word)) (23 + k) = word k :=
    fun k => by
      rw [show 23 + k = 10 + (6 + (7 + k)) by omega, cat_add, cat_add, cat_add]
  rw [t20, t21, t22, t23, t23, t23] at h
  rw [mix_eq, bitVal, linkVal, c2Val, laneVal]
  refine (ext3_congr _ ?_ ?_ ?_).trans (h.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg _ (congrArg _ (congrArg _ (ext3_congr _ ?_ ?_ ?_))))
    (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (ext3_congr _ ?_ ?_ ?_)))))))
    (congrArg _ (congrArg _ (ext3_congr _ ?_ ?_ ?_))))) <;>
  intro k hk <;> (try dsimp only [sW, sPl, sWd, sBt, sPi, sRow, sLp, sLw]) <;> (try split_ifs) <;>
    dsimp only [rowStar, cat, frm] <;> split_ifs <;>
    first | omega | exact congrArg _ (by omega)

end Two

variable (m lr0 m1 : ℕ) (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (a b : Tab K)

noncomputable def datB (j i l : ℕ) : Bool := decide (datP β m lr0 m1 a b j i l)

noncomputable def leafH (x : ℕ) : E := leafJ m G Gk Ga (x / 64) (x % 64)

theorem nib_eq (i q : ℕ) {x : ℕ} (hx : x < 2 ^ (m + 7)) :
    nibbles (datB β m lr0 m1 a b) (leafH m G Gk Ga) i (2 ^ (m + 7) * q + x) =
      ∏ c ∈ range 4, if datS β m lr0 m1 a b (q / 16) (q % 16) (x / 16) i (4 * (x % 16) + c) then
        leafS m G Gk Ga (q / 16) (x / 16) (4 * (x % 16) + c) else 1 := by
  obtain ⟨e1, e2, e3⟩ := div16' m q x hx
  unfold nibbles nibble
  refine prod_congr rfl fun c hc => ?_
  have hc' := mem_range.1 hc
  generalize (2 ^ (m + 7) * q + x) / 16 = j at e1 e2
  simp only [datB, leafH, leafJ, datP, decide_eq_true_eq, e3]
  rw [show (64 * j + 4 * (x % 16) + c) / 64 = j by omega,
    show (64 * j + 4 * (x % 16) + c) % 64 = 4 * (x % 16) + c by omega, e1, e2]

theorem top_nib {i : ℕ} (hi : i < 2 ^ 10) (q : ℕ) :
    top (m + 7) (nibbles (datB β m lr0 m1 a b) (leafH m G Gk Ga)) i q =
      planeRoot β (m + 6) lr0 m1 G Gk Ga a b ⟨q / 64 % 2, Nat.mod_lt _ two_pos⟩
        (i / 64 + 16 * (q % 64)) (i % 64) := by
  have eπ : q / 16 / 4 % 2 = q / 64 % 2 := by omega
  have sub : ∀ d ≤ 7, range (2 ^ (m + d)) ⊆ range (2 ^ (m + 7)) := fun d hd =>
    range_subset_range.2 (Nat.pow_le_pow_right two_pos (by omega))
  rw [top_eq, prod_congr rfl fun x hx => nib_eq β m lr0 m1 G Gk Ga a b i q (mem_range.1 hx), planeRoot]
  by_cases h0 : q / 16 % 4 = 0
  · have e : 2 ^ (m + 6) = 16 * 2 ^ (m + 2) := by ring
    rw [if_pos (show i / 64 + 16 * (q % 64) < 256 by omega), ← prod_subset (sub 6 (by norm_num)) fun x _ hx' => ?_]
    · refine prod_congr rfl fun x hx => prod_congr rfl fun c hc => ?_
      have hx' : x / 16 < 2 ^ (m + 2) := by have := mem_range.1 hx; omega
      have hc' := mem_range.1 hc
      simp only [datS, leafS, h0, if_true, eπ, hx', true_and]
      rw [show 16 * (x / 16) + (4 * (x % 16) + c) / 4 = x by omega,
        show (4 * (x % 16) + c) % 4 = c by omega, show q % 16 = q % 64 by omega,
        show 64 * (x / 16) + (4 * (x % 16) + c) = 4 * x + c by omega]
    · have hx' : ¬ x / 16 < 2 ^ (m + 2) := by have := mem_range.not.1 hx'; omega
      exact prod_eq_one fun c _ => by simp only [datS, h0, if_true, hx', false_and, if_false]
  rw [if_neg (show ¬ i / 64 + 16 * (q % 64) < 256 by omega)]
  by_cases h1 : q / 16 % 4 = 1
  · have e : 2 ^ (m + 4) = 16 * 2 ^ m := by ring
    rw [if_pos (show i / 64 + 16 * (q % 64) < 512 by omega),
      show i / 64 + 16 * (q % 64) - 256 = i / 64 + 16 * (q % 16) by omega,
      ← prod_subset (sub 4 (by norm_num)) fun x _ hx' => ?_]
    · conv_rhs => rw [show 2 ^ (m + 6) = 2 ^ (2 + (m + 4)) by rw [show 2 + (m + 4) = m + 6 by omega],
        prod_pow_add]
      refine prod_congr rfl fun x hx => prod_congr rfl fun c hc => ?_
      have hx' : x / 16 < 2 ^ m := by have := mem_range.1 hx; omega
      simp only [datS, leafS, h1, one_ne_zero, if_false, if_true, eπ, hx', true_and]
      rw [show 64 * (x / 16) + (4 * (x % 16) + c) = 2 ^ 2 * x + c by omega]
    · have hx' : ¬ x / 16 < 2 ^ m := by have := mem_range.not.1 hx'; omega
      exact prod_eq_one fun c _ => by simp only [datS, h1, one_ne_zero, if_true, hx', false_and, if_false]
  rw [if_neg (show ¬ i / 64 + 16 * (q % 64) < 512 by omega)]
  by_cases hπ : q / 64 % 2 = 0
  · let F : ℕ → E := fun y =>
      if laneBit β (m + 6) lr0 a (y / 8) (y % 8) (i / 64 + 16 * (q % 64) - 512) (i % 64) then Ga y else 1
    rw [if_pos (Fin.ext hπ)]
    refine Eq.trans ?_ ((prod_pow_add 2 (m + 7) F).symm.trans ?_)
    · refine prod_congr rfl fun x _ => prod_congr rfl fun c hc => ?_
      have hc' : c < 4 := mem_range.1 hc
      simp only [datS, leafS, h0, h1, if_false, if_true, eπ, hπ, true_and, F]
      rw [show 8 * (x / 16) + (4 * (x % 16) + c) / 8 = (2 ^ 2 * x + c) / 8 by omega,
        show (4 * (x % 16) + c) % 8 = (2 ^ 2 * x + c) % 8 by omega,
        show i / 64 + 16 * (q % 16) + 256 * (q / 16 % 2) = i / 64 + 16 * (q % 64) - 512 by omega,
        show 64 * (x / 16) + (4 * (x % 16) + c) = 2 ^ 2 * x + c by omega]
    · rw [show 2 + (m + 7) = 3 + (m + 6) by omega, prod_pow_add]
      refine prod_congr rfl fun j _ => prod_congr rfl fun k hk => ?_
      have hk' : k < 8 := mem_range.1 hk
      simp only [F]
      rw [show (2 ^ 3 * j + k) / 8 = j by omega, show (2 ^ 3 * j + k) % 8 = k by omega]
      rfl
  · rw [if_neg fun e => hπ (congrArg Fin.val e)]
    exact prod_eq_one fun x _ => prod_eq_one fun c _ => by
      simp only [datS, h0, h1, if_false, eπ, hπ, false_and]

theorem root_eq (p : ℕ → E) :
    ext2 10 7 (top (m + 6 + 1) (nibbles (datB β m lr0 m1 a b) (leafH m G Gk Ga))) p =
      ext2 10 7 (fun i q => planeRoot β (m + 6) lr0 m1 G Gk Ga a b ⟨q / 64 % 2, Nat.mod_lt _ two_pos⟩
        (i / 64 + 16 * (q % 64)) (i % 64)) p :=
  sum_congr rfl fun _ hi => sum_congr rfl fun _ _ => by
    rw [top_nib β m lr0 m1 G Gk Ga a b (mem_range.1 hi)]

variable [Fintype E] [CharP E 2]

theorem bot_bit (o : BotOut E) : o.BitHolds 10 (m + 6 + 4) (datB β m lr0 m1 a b) ↔
    bitVal β m lr0 m1 a b o.row o.word o.bit = o.value := by
  simp only [BotOut.BitHolds, bitVal, ext3, datB, decide_eq_true_eq]
  rfl

theorem bot_table (o : BotOut E) : o.TableHolds (m + 6 + 4) (leafH m G Gk Ga) ↔
    tabVal m G Gk Ga o.rb o.tp o.rt = o.dv := by
  refine Eq.congr_left (sum_congr rfl fun y _ => congrArg _ (prod_congr rfl fun c hc => ?_))
  have hc' := mem_range.1 hc
  rw [leafH, show (4 * y + c) / 64 = y / 16 by omega, show (4 * y + c) % 64 = 4 * (y % 16) + c by omega]

theorem sizes_cases {n : ℕ} {g : Group} (h : Sizes n g) : ∃ m kp, n = m + 6 ∧ kp ≤ 8 ∧
    g.logMsg = m + 7 + kp ∧ g.logMsg - 1 = m + 6 + kp ∧ 8 - kp ≤ g.kappa := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨n - 6, g.logMsg - 1 - n, by omega, by omega, by omega, by omega, by omega⟩

theorem roots_sound (hD : DenseStmt) (hB : BotStmt) : RootsStmt := by
  intro K E _ _ _ _ _ P κ hS hκ G Gk Ga a b u pp y v om h
  obtain ⟨m, kp, hn, hkp, hg, hg1, hk⟩ := sizes_cases hS
  by_cases hom : om.Holds P.data
  swap
  · exact Doomed.bind (fun l _ => Doomed.bind (fun o _ => doomed_send.2 fun w => doomed_check.2 fun _ =>
      Doomed.map (doomed_of_false _ _) fun t ht => hom ht.2.2.2.1) (doomed_of_false _ _)) (doomed_of_false _ _)
  replace h := fun e => h ⟨e, hom⟩
  unfold Parts.LinkOutTrue
  unfold rootTab at h
  rw [hn, hg1, ← root_eq] at h
  rw [hn]
  refine Doomed.bind (fun l hl => Doomed.bind (fun o ho => ?_)
    (hB E 10 (m + 6 + 4) κ (datB P.β m P.lr0 (m + 6 + kp) a b) (leafH m G Gk Ga) _ (by omega) (by omega)
      (le_four (d := 2) (by omega) hκ) (by rw [show m + 6 + 4 + 4 = 7 + (m + 6 + 1) by omega]; exact hl)))
    (hD E 10 7 (m + 6 + 1) κ _ _ (by omega) hκ h)
  refine doomed_send.2 fun w => doomed_check.2 fun hc => ?_
  by_cases hb : o.BitHolds 10 (m + 6 + 4) (datB P.β m P.lr0 (m + 6 + kp) a b)
  · exact Doomed.map (bases_sound m G Gk Ga hκ _ _ _ _ fun e => ho ⟨hb, (bot_table m G Gk Ga o).2 e⟩)
      fun t ht => ht.2.2.2.2
  · refine Doomed.map (doomed_of_false _ _) fun t ht => hb ?_
    have h1 : linkVal P.β m P.lr0 a (rowStar m o.row o.word) o.bit o.word = w.1 :=
      (link_holds P.β m P.lr0 a _ _ _ _).1 ht.1
    have h2 : c2Val P.β m kp b (rowStar m o.row o.word) o.bit o.word (o.word (m + 6 + 3)) = w.2.1 :=
      (c2_holds P.β m kp hg hk b _ _ _ _ _).1 ht.2.2.1
    have h3 : laneVal P.β m P.lr0 a (rowStar m o.row o.word) o.bit o.word (o.word (m + 6 + 1)) = w.2.2 :=
      (lane_holds P.β m P.lr0 a _ _ _ _ _).1 ht.2.1
    rw [bot_bit, split_eq P.β m P.lr0 kp hkp, hc, h1, h2, h3]

theorem roots_live (hD : DenseLiveStmt) (hB : BotLiveStmt) : RootsLiveStmt := by
  intro K E _ _ _ _ _ P δ hS h0 hδ G Gk Ga a b u pp y v om h hom
  obtain ⟨m, kp, hn, hkp, hg, hg1, hk⟩ := sizes_cases hS
  have h1 : δ < 1 := hδ.trans_le (sub_le_self _ (by positivity))
  unfold Parts.LinkOutTrue
  unfold rootTab at h
  rw [hn, hg1, ← root_eq] at h
  rw [hn]
  refine nd_bind (fun l hl => nd_bind (fun o ho => ?_)
    (hB E 10 (m + 6 + 4) δ (datB P.β m P.lr0 (m + 6 + kp) a b) (leafH m G Gk Ga) _ (by omega) (by omega)
      h0 hδ (by rw [show m + 6 + 4 + 4 = 7 + (m + 6 + 1) by omega]; exact hl)))
    (hD E Unit 10 7 (m + 6 + 1) δ _ _ (by omega) h0 h1 h).1
  refine nd_send (linkVal P.β m P.lr0 a (rowStar m o.row o.word) o.bit o.word,
    c2Val P.β m kp b (rowStar m o.row o.word) o.bit o.word (o.word (m + 6 + 3)),
    laneVal P.β m P.lr0 a (rowStar m o.row o.word) o.bit o.word (o.word (m + 6 + 1))) (nd_check ?_ ?_)
  · rw [← (bot_bit P.β m P.lr0 _ a b o).1 ho.1, split_eq P.β m P.lr0 kp hkp]
  · refine nd_bind (fun t ht => ?_)
      (bases_live m G Gk Ga h0 h1 _ _ _ _ ho.2.2 ((bot_table m G Gk Ga o).1 ho.2.1))
    exact fun hn => doomed_ret.1 hn ⟨(link_holds P.β m P.lr0 a _ _ _ _).2 rfl,
      (lane_holds P.β m P.lr0 a _ _ _ _ _).2 rfl, (c2_holds P.β m kp hg hk b _ _ _ _ _).2 rfl, hom, ht⟩

end Aggregate.Iop.Inner.Any.XLink
