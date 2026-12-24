import Honest.Chance
import Honest.PTrue
import Model.PE.Hist
/-! A zero source or a bad coin in a batch. -/
namespace E2E.Hon.CP
open Lean.Grind MM Fields Classical E2E.PP
open MM.Packed (Layout dealPoly fixSet Open)

/-- δ is added to all streams of the dealer i. -/
def bump (i : Id) (δ : FP) (w : Ix → FP) : Ix → FP := fun x => w x + if x.2.2.1 = i then δ else 0
theorem bump_inj (i : Id) (δ : FP) (a b : Ix → FP) (h : bump i δ a = bump i δ b) : a = b := funext fun x => by
  have := congrFun h x
  unfold bump at this; grind
theorem lane_rd (w : Ix → FP) (i j : Id) (l : Lab) (n : Nat) : lane w i l i j n = rdS w (.inl ()) l i j n :=
  P.lane_eq (w, fun _ => 0, fun _ => 0) i j l n
theorem lane_bump (i0 : Id) (δ : FP) (w : Ix → FP) (i j : Id) (l : Lab) {n : Nat} (hn : n < 2 ^ 22) :
    lane (bump i0 δ w) i l i j n = lane w i l i j n + if i = i0 then δ else 0 := by
  rw [lane_rd, lane_rd]; unfold rdS; rw [dif_pos hn, dif_pos hn]; rfl
/-- A dealt value takes a given value with chance 1/P. -/
theorem one {S G B : List Id} {dg : Nat} (hS : S.Nodup) (ne : S ≠ []) (hG : Distinct ptP G) (ho : Open G B dg) (l : Lab) {n : Nat}
    (hn : n < 2 ^ 22) (e : Nat) (y c : FP) :
    PrLe (fun w : Ix → FP => lsum S (fun i => ptP i ^ e * dealPoly ptP G B i (fun j => lane w i l i j n) y) = c) 1 16291530649 := by
  obtain ⟨i0, hi⟩ := List.exists_mem_of_ne_nil S ne
  have nz : ptP i0 ^ e ≠ 0 := by
    have p : ptP i0 ≠ 0 := placePt_ne (by decide) i0
    induction e with
    | zero => rw [Semiring.pow_zero]; exact LK.one_ne_zero_P
    | succ e ih => rw [Semiring.pow_succ]; grind
  have mv : ∀ δ w, lsum S (fun i => ptP i ^ e * dealPoly ptP G B i (fun j => lane (bump i0 δ w) i l i j n) y) =
      lsum S (fun i => ptP i ^ e * dealPoly ptP G B i (fun j => lane w i l i j n) y) + ptP i0 ^ e * δ := fun δ w => by
    have s := lsum_single (f := fun i => ptP i ^ e * if i = i0 then δ else 0) hS hi fun b _ hb => by rw [if_neg hb]; grind
    rw [if_pos rfl] at s
    rw [← s, ← lsum_add]
    refine lsum_congr fun i _ => ?_
    have d : Distinct ptP (fixSet G B i) := hG.filter _
    simp only [lane_bump i0 δ w i _ l hn, dealPoly]
    rw [interp_add, interp_const d (by rw [Packed.length_fixSet ho]; omega)]; grind
  have := averaging (Δ := FP) (fun w : Ix → FP => lsum S (fun i => ptP i ^ e * dealPoly ptP G B i (fun j => lane w i l i j n) y) = c)
    (bump i0) (bump_inj i0) 1 fun w => by
      refine cnt_le_of_list [(ptP i0 ^ e)⁻¹ * (c - lsum S fun i => ptP i ^ e * dealPoly ptP G B i (fun j => lane w i l i j n) y)] fun δ h => ?_
      rw [mv] at h
      rw [List.mem_singleton, ← h]
      generalize ptP i0 ^ e = t at nz
      grind
  rwa [card_Zp] at this
theorem union {α : Type} [FinT α] {p : Nat → α → Prop} {a b : Nat} : ∀ n, (∀ u, u < n → PrLe (p u) a b) →
    PrLe (fun x => ∃ u, u < n ∧ p u x) (n * a) b
  | 0, _ => by unfold PrLe; rw [cnt_eq_zero fun x ⟨u, h, _⟩ => by omega]; omega
  | n + 1, h => by
    rw [Nat.succ_mul]
    refine ((union n fun u hu => h u (by omega)).or (h n (by omega))).mono fun x ⟨u, hu, e⟩ => ?_
    by_cases c : u = n
    · exact .inr (c ▸ e)
    · exact .inl ⟨u, by omega, e⟩

variable {R : Par} (h : R.Ok) (k : R.pk)
include h k
theorem pl_ne : R.places ≠ [] := fun e => by have := (fb_eq h k).2.2.2.2; rw [e] at this; simp at this
theorem src_one {u : Nat} (hu : u < R.task.R) (g : Nat) :
    PrLe (fun w => dealt0 R w (R.task.wd * R.task.nmx + u) g = 0) 1 16291530649 := by
  have b := (bounds h k).1
  refine one (pl_nodup h k) (pl_ne h k) (sepP h k).party (openS h k _) _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ?_) _ _ _
  unfold Index.Task.n0 at b; omega
theorem elt_one {e : Nat} (he : e < 4) (c : EP) : PrLe (fun w => eltP R w e = c) 1 16291530649 := by
  have bw := Layout.baseW_eq (T := R.task)
  have b := (bounds h k).2.1
  have lt : Layout.iel R.task e 0 < Packed.Lay.baseW R.task := by unfold Layout.iel; omega
  have s : Layout.srcWN R.task (Layout.iel R.task e 0) = some (Layout.iel R.task e 0) := if_pos lt
  have dS : Distinct ptP R.S := (sepP h k).party.subset (PE.S_nodup h) (List.subset_append_left _ _)
  refine (one (pl_nodup h k) (pl_ne h k) dS (openW h k (Layout.iel R.task e 0 / R.task.wd)) (.point true)
    (n := Layout.iel R.task e 0 / R.task.wd) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by unfold Packed.Lay.baseW at lt; omega))
    (Layout.iel R.task e 0 % R.task.wd) 0 (XP.coord c 0)).mono fun w hw => ?_
  have := XP.coord_ofCoords (fun t => dealt1 R w ((Layout.srcWN R.task (Layout.iel R.task e (0 + t))).getD 0)) 0
    (by rw [Setting.dimP]; decide)
  rw [← hw]
  refine Eq.trans ?_ this.symm
  show _ = dealt1 R w ((Layout.srcWN R.task (Layout.iel R.task e 0)).getD 0)
  rw [s]; rfl
theorem count : R.task.R * (R.kap * 1) + (1 + R.task.M2 * 1) ≤ 1369000 := by
  have f := fb_eq h k
  have t := (task_eq h k).2.2.1
  have m := (M_facts h k).2.1
  have a := Index.mul_cdiv_le 256 R.kap
  have b := Index.mul_cdiv_le 80 R.kap
  have e : R.task.R * (R.kap * 1) = 4128 * (R.kap * Index.cdiv 256 R.kap) + 356 * (R.kap * Index.cdiv 80 R.kap) := by
    unfold Index.Task.R Index.Task.c Index.Task.G nKit; rw [t]; grind
  omega
theorem few : PrLe (FewP R) 1 (2 ^ 13) := by
  have a := union (p := fun u w => ∃ g, g < R.kap ∧ dealt0 R w (R.task.wd * R.task.nmx + u) g = 0) R.task.R
    fun u hu => union R.kap fun g _ => src_one h k hu g
  have c := union (p := fun j w => eltP R w 3 = XP.emb (nat (j + 1))) R.task.M2 fun j _ => elt_one h k (by decide) _
  have n := count h k
  refine ((a.or ((elt_one h k (e := 1) (by decide) 0).or c)).mono fun w hw => ?_).weaken (by decide) (by omega)
  rcases hw with ⟨u, g, hu, hg, e⟩ | e | ⟨j, h1, h2, e⟩
  · exact .inl ⟨u, hu, g, hg, e⟩
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨j - 1, by omega, by rwa [Nat.sub_add_cancel h1]⟩)
end E2E.Hon.CP

namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel

theorem fewP_le (R : Par) (h : AllHonest R) (k : R.kind = .batch) : (unifT (Ix → FP)).Pr (fun w => decide (FewP R w)) ≤ 1 / 2 ^ 13 := by
  haveI : Nonempty (Ix → FP) := ⟨fun _ => 0⟩
  have := PE.pr_of_prLe (by decide) (CP.few h.1 ⟨k, (h.1.K_ok k).2⟩)
  have e : ((1 : Nat) : Rat) / ((2 ^ 13 : Nat) : Rat) = 1 / 2 ^ 13 := by decide +kernel
  rwa [e] at this
end Threshold.Moulin.Hon
