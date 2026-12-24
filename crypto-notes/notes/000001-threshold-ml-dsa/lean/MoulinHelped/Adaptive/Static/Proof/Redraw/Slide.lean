-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Slide`.
import MoulinHelped.Adaptive.Static.Proof.Packed.SumAll
import MoulinHelped.Adaptive.Static.Proof.Packed.SumSeats
import MoulinHelped.Adaptive.Static.Proof.Redraw.Agree
import MoulinHelped.Adaptive.Static.Proof.Redraw.Law
import MoulinHelped.Adaptive.Static.Proof.Redraw.SwapBase
open Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

theorem slide_nth {V : Type} [AddCommGroup V] {n : ℕ} (a b : Fin n → V) (k : ℕ) : nth (a + b) k = nth a k + nth b k := by
  simp only [nth_eq]; split_ifs <;> simp
theorem slide_flat {V : Type} [AddCommGroup V] (a b : Both V) (k : ℕ) : flat (a + b) k = flat a k + flat b k := by
  simp only [flat, Prod.fst_add, Prod.snd_add, slide_nth]; split_ifs <;> rfl
def flatL (V : Type) [AddCommGroup V] (k : ℕ) : Both V →+ V := .mk' (flat · k) fun a b => slide_flat a b k
def unliftL (r : Row) : Pair →+ Both Fp := .mk' (unlift r) fun a b => by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [unlift, add_div]
theorem flat_sub' (a b : Pair) (k : ℕ) : flat (a - b) k = flat a k - flat b k := (flatL ℤ k).map_sub a b
theorem flat_add' (a b : Pair) (k : ℕ) : flat (a + b) k = flat a k + flat b k := (flatL ℤ k).map_add a b
theorem flat_neg' (a : Pair) (k : ℕ) : flat (-a) k = -flat a k := (flatL ℤ k).map_neg a
theorem rounded_shift {t : Task G} (hc : G.params t.committee = .c32) (x : ℕ → Fp) (d ρ : Pair) :
    rounded t (fun g => x g + flat (unlift t.row ρ) g) d = rounded t x (d + ρ) - ρ := by
  have e : both (fun g => x g + flat (unlift t.row ρ) g) = both x - (0 - unlift t.row ρ) := by
    rw [zero_sub, sub_neg_eq_add]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [both, flat, nth_fin]
  rw [rounded, rounded, e, ← Round.residue_shift hc, sub_zero]; abel
def slid (r : Row) : (ℕ → Pair) →+ Vals := .mk' (fun D n => -(flat (unlift r (D (n / 2816))) (n % 2816),
    ((flat (D (n / 2816)) (n % 2816) : ℤ) : Fq))) fun a b => funext fun n => by
  have e := (unliftL r).map_add (a (n / 2816)) (b (n / 2816))
  change unlift r _ = unlift r _ + unlift r _ at e
  simp only [Pi.add_apply, e, slide_flat, Int.cast_add, Prod.neg_mk, Prod.mk_add_mk, neg_add]
theorem slid_at (r : Row) (D : ℕ → Pair) (c : ℕ) {g : ℕ} (hg : g < 2816) :
    (slid r D (2816 * c + g)).1 = flat (unlift r (-D c)) g ∧ (slid r D (2816 * c + g)).2 = -((flat (D c) g : ℤ) : Fq) := by
  have e := ((flatL Fp g).comp (unliftL r)).map_neg (D c)
  change flat (unlift r _) g = -flat (unlift r _) g at e
  rw [e]
  show (-flat (unlift r (D ((2816 * c + g) / 2816))) ((2816 * c + g) % 2816) = _) ∧
    (-((flat (D ((2816 * c + g) / 2816)) ((2816 * c + g) % 2816) : ℤ) : Fq) = _)
  rw [show (2816 * c + g) / 2816 = c by omega, show (2816 * c + g) % 2816 = g by omega]
  exact ⟨rfl, rfl⟩

theorem each_pick {α : Type} [AddCommMonoid α] (q : PMF α) : ∀ (n : ℕ) (S : Finset (Fin n)),
    (each n fun _ => q).map (fun e => ∑ i ∈ S, e i) = Round.sumLaw q #S
  | 0, S => by
    obtain rfl : S = ∅ := Subsingleton.elim _ _
    rw [card_empty, Round.sumLaw_zero]
    show (PMF.pure _).map _ = _
    rw [PMF.pure_map, sum_empty]
  | n + 1, S => by
    let S' : Finset (Fin n) := {i | i.succ ∈ S}
    have all {β : Type} [AddCommMonoid β] (f : Fin (n + 1) → β) : ∑ i ∈ S, f i = (if 0 ∈ S then f 0 else 0) + ∑ i ∈ S', f i.succ := by
      rw [← Fintype.sum_ite_mem S, Fin.sum_univ_succ, sum_filter]
    have sum (a : α) (v : Fin n → α) : ∑ i ∈ S, (Fin.cons a v : Fin (n + 1) → α) i = (if 0 ∈ S then a else 0) + ∑ i ∈ S', v i := all _
    have card : #S = #S' + if 0 ∈ S then 1 else 0 := by rw [card_eq_sum_ones, all, card_eq_sum_ones, add_comm]
    show (q.bind fun a => (each n fun _ => q).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → α)).map _ = _
    simp only [PMF.map_bind, PMF.pure_map, sum, card]
    split_ifs
    · rw [Round.sumLaw_succ, Round.conv, ← each_pick q n S']
      simp only [PMF.map_comp]; rfl
    · rw [add_zero, ← each_pick q n S']
      simp only [zero_add, PMF.bind_const]; rfl
theorem each_sumLaw {α : Type} [AddCommMonoid α] (p : PMF α) (m : ℕ) : ∀ n,
    Round.sumLaw (each m fun _ => p) n = each m fun _ => Round.sumLaw p n
  | 0 => by
    rw [Round.sumLaw_zero, Round.sumLaw_zero]
    induction m with
    | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
    | succ m ih =>
      show _ = (PMF.pure (0 : α)).bind fun a => (each m fun _ => PMF.pure 0).bind fun v => PMF.pure (Fin.cons a v : Fin (m + 1) → α)
      rw [← ih, PMF.pure_bind, PMF.pure_bind]
      exact congrArg _ (funext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> rfl)
  | n + 1 => by rw [Round.sumLaw_succ, Round.sumLaw_succ, Round.each_conv, each_sumLaw p m n]
def freshLaw (t : Task G) : PMF (Party G → Fin 32 → Pair) := each G.n fun _ => each 32 fun _ => dither t.roundingRow
theorem summed_law {t : Task G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) :
    (each 32 fun _ => t.summed) = (freshLaw t).map fun e => ∑ i ∈ t.leastHonest, e i := by
  rw [freshLaw, each_pick, firsts_card hG ht hn, each_sumLaw]; rfl

namespace Scene
section
variable (X : Scene G) (ω : Draw G) (e : Party G → Fin 32 → Pair)
abbrev live : List ℕ := lives X.d.task (X.d.reply 3)
def newDith (j : Party G) : Fin 64 → Pair := if j ∈ X.d.task.leastHonest then swapIn X.live (ω.2 j) (e j) else ω.2 j
def backE (j : Party G) : Fin 32 → Pair := if j ∈ X.d.task.leastHonest then swapOut X.live (ω.2 j) (e j) else e j
def gain (j : Party G) (c : ℕ) : Pair := nth (X.newDith ω e j) c - nth (ω.2 j) c
def rise : ℕ → Pair := ∑ i ∈ (X.d.task.rounders \ G.corrupt).erase X.h, X.gain ω e i
def slide (j : Party G) : Vals := slid X.d.task.row (X.gain ω e j)
def drift (j : Party G) : ℕ → Pair := if j = X.h then -X.rise ω e else X.gain ω e j
def lone (c : ℕ) : Pair := nth (X.newDith ω e X.h) c + X.rise ω e c
end
variable {X : Scene G} {ω ω' : Draw G} {e : Party G → Fin 32 → Pair} {j : Party G}
theorem lean_slide : X.lean (X.slide ω e) j = slid X.d.task.row (X.drift ω e j) := by
  unfold lean drift
  split_ifs
  · rw [map_neg, rise, map_sum]; rfl
  · rfl
theorem gain_off {c : ℕ} (h : c ∉ X.live) (j : Party G) : X.gain ω e j c = 0 := by
  unfold gain newDith; split_ifs
  · rw [nth_swapIn_off _ _ h, sub_self]
  · exact sub_self _
theorem lone_off {c : ℕ} (h : c ∉ X.live) : X.lone ω e c = nth (ω.2 X.h) c := by
  rw [lone, rise, Finset.sum_apply, sum_eq_zero fun i _ => gain_off h i, add_zero, ← sub_eq_zero]; exact gain_off h _
theorem dith_round (hj : j ∈ X.d.task.honest) (hR : j ∈ X.d.task.rounders) (K : X.d.task.attempts ≠ 0) (ω : Draw G) :
    (X.holds ω j).dither = nth (ω.2 j) := by rw [dith_eq hj, if_pos ⟨hR, K⟩]; rfl
variable (hc : G.params X.d.task.committee = .c32) (hd : ω'.2 = X.newDith ω e)
include hc hd in
theorem y_slide (hj : j ∈ X.d.task.honest) (hR : j ∈ X.d.task.rounders) (K : X.d.task.attempts ≠ 0) (c : ℕ) (x : ℕ → Fp)
    (share : ∀ g < 2816, X.P.additiveShare X.d.task j (X.holds ω' j) (2816 * c + g) =
      X.P.additiveShare X.d.task j (X.holds ω j) (2816 * c + g) + x g + (X.lean (X.slide ω e) j (2816 * c + g)).1) :
    X.P.roundedShare X.d.task j (X.holds ω' j) c = rounded X.d.task (fun g => X.P.additiveShare X.d.task j (X.holds ω j) (2816 * c + g) + x g)
      (if j = X.h then X.lone ω e c else nth (ω.2 j) c) + X.drift ω e j c := by
  rw [Plan.roundedShare, dith_round hj hR K, hd, rounded_congr _ (x := fun g => X.P.additiveShare X.d.task j (X.holds ω j) (2816 * c + g) + x g +
    flat (unlift X.d.task.row (-X.drift ω e j c)) g) (fun g hg => by rw [after, share g hg, lean_slide, (slid_at _ _ c hg).1]),
    rounded_shift hc, sub_neg_eq_add]
  congr 2
  unfold drift lone gain
  split_ifs with h
  · subst h; simp
  · simp
variable (L : X.live.Nodup ∧ X.live.length ≤ 32 ∧ ∀ c ∈ X.live, c < 64)
include hd L
theorem newDith_back : X.newDith ω' (X.backE ω e) = ω.2 := by
  funext j
  simp only [newDith, hd, backE]
  split_ifs
  exacts [swapIn_back _ _ L, rfl]
theorem backE_back : X.backE ω' (X.backE ω e) = e := by
  funext j
  simp only [newDith, hd, backE]
  split_ifs
  exacts [swapOut_back _ _ L, rfl]
theorem gain_back (j : Party G) : X.gain ω' (X.backE ω e) j = -X.gain ω e j := by
  funext c; rw [gain, newDith_back hd L, hd, Pi.neg_apply, gain, neg_sub]
theorem slide_back : X.slide ω' (X.backE ω e) = -X.slide ω e := by
  funext j; rw [slide, gain_back hd L, map_neg]; rfl
theorem lone_back (c : ℕ) : X.lone ω' (X.backE ω e) c = nth (ω.2 X.h) c - X.rise ω e c := by
  simp only [lone, newDith_back hd L, rise, gain_back hd L, sum_neg_distrib, Pi.neg_apply, sub_eq_add_neg]
theorem sum_back (hG : G.Ok) (ok : X.d.task.Ok) (lead : X.d.task.IsLeader X.h) (hn : X.d.task.receivers = ∅) (K : X.d.task.attempts ≠ 0) {τ : ℕ}
    (lt : τ < X.live.length) : nth (∑ i ∈ X.d.task.leastHonest, X.backE ω e i) τ - X.others ω' (X.live.getD τ 0) =
      nth (ω.2 X.h) (X.live.getD τ 0) - X.rise ω e (X.live.getD τ 0) := by
  set c := X.live.getD τ 0
  have sub := firsts_subset hG ok
  have a : nth (∑ i ∈ X.d.task.leastHonest, X.backE ω e i) τ = ∑ i ∈ X.d.task.leastHonest, nth (ω.2 i) c := by
    rw [nth_eq, dif_pos (by omega : τ < 32), Finset.sum_apply]
    exact sum_congr rfl fun i hi => by rw [backE, if_pos hi, swapOut, if_pos lt]
  have b : X.others ω' c = ∑ i ∈ X.d.task.leastHonest.erase X.h, nth (X.newDith ω e i) c := sum_congr rfl fun i hi => by
    have m := mem_of_mem_erase hi
    rw [dith_round (honest_eq hn ▸ firsts_honest m) (mem_sdiff.1 (sub m)).1 K, hd]
  have r : X.rise ω e c = ∑ i ∈ X.d.task.leastHonest.erase X.h, X.gain ω e i c := by
    rw [rise, Finset.sum_apply]
    refine (sum_subset (erase_subset_erase _ sub) fun i hi hi' => ?_).symm
    rw [gain, newDith, if_neg fun m => hi' (mem_erase.2 ⟨(mem_erase.1 hi).1, m⟩), sub_self]
  rw [a, b, r, ← add_sum_erase _ _ lead.mem_firsts]
  simp only [gain, sum_sub_distrib]
  abel
omit hd in
theorem mass_swap (ok : X.d.task.Ok) (T : Table G) :
    drawLaw (T, X.newDith ω e) * freshLaw X.d.task (X.backE ω e) = drawLaw ω * freshLaw X.d.task e := by
  simp only [drawLaw_mass, freshLaw, PMF.uniformOfFintype_apply, each_apply, mul_assoc, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun j _ => ?_)
  unfold newDith backE
  split_ifs with h
  · rw [narrow_home ok (mem_sdiff.1 (firsts_honest h)).1]; exact prod_swap _ _ L _
  · rfl
end Scene
end MoulinHelped.Adaptive
