-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Moved`.
import MoulinHelped.Adaptive.Static.Proof.Check.Affine
import MoulinHelped.Adaptive.Static.Proof.Redraw.Turn
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

theorem core_sub (t : Task G) (b : Bool) : t.core b ⊆ (t.dealtTo b).toFinset \ G.corrupt := fun j hj => by
  have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  exact mem_sdiff.2 ⟨List.mem_toFinset.2 this.1, by simpa using this.2⟩
theorem core_card {t : Task G} (hG : G.Ok) (ht : t.Ok) (b : Bool) (hd : b = true ∨ t.receivers = ∅) : #(t.core b) = t.degree b + 1 := by
  obtain ⟨K, hK, e⟩ := exists_core_seats hG ht b hd
  have nd : ((t.dealtTo b).filter (· ∉ G.corrupt)).Nodup := (seats_nodup t b).filter _
  have : K ⊆ ((t.dealtTo b).filter (· ∉ G.corrupt)).toFinset := fun j hj => by simpa using hK hj
  have le := card_le_card this
  rw [List.toFinset_card_of_nodup nd] at le
  rw [Task.core, List.toFinset_card_of_nodup (nd.sublist (List.take_sublist _ _)), List.length_take]
  omega
theorem core_total {t : Task G} (hn : t.receivers = ∅) (ht : t.Ok) :
    t.core true = (((t.parties \ G.corrupt).sort (· ≤ ·)).take (t.f + 1)).toFinset := by
  have e : (t.parties.sort (· ≤ ·)).filter (· ∉ G.corrupt) = (t.parties \ G.corrupt).sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) ((Finset.pairwise_sort _ _).filter _) (Finset.pairwise_sort _ _) ?_
    rw [List.perm_ext_iff_of_nodup ((sort_nodup _ _).filter _) (sort_nodup _ _)]
    simp
  simp only [Task.core, Task.dealtTo, hn, if_true, e, degree_of ht true (.inr hn)]
theorem roster_weights (hG : G.Ok) {ρ : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ) (hf : G.f ρ + 1 ≤ #s) :
    ∑ j ∈ s, weight G.point s j 0 * vanishing ρ j = 1 :=
  (through_deg ((point_injOn hG ρ).mono (coe_subset.2 hs)) (fun j _ => (point_le hG j).2) hf (zAt_deg hG ρ) 0).trans (zAt_zero ρ)
theorem against_apply (s : Finset (Party G)) (h : Party G) (v : Party G → Vals) (j : Party G) {n : ℕ} (lt : n < 2 ^ 21) :
    against s h v j n = (if j = h then -∑ i ∈ (s \ G.corrupt).erase h, v i else v j) n := by
  simp only [against, cut, lt, if_true]
theorem rounder_weights {t : Task G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : ∑ j ∈ t.rounders \ G.corrupt, weightIn t.rounders j * vanishing t.committee j = 1 := by
  have sub := (rounders_subset hG ht).trans ((dealers_subset _).trans (old_subset ht))
  rw [← roster_weights hG sub (by rw [rounders_card hG ht hn]; show t.f + 1 ≤ _; omega)]
  refine (sum_congr rfl fun j hj => ?_).trans (sum_subset sdiff_subset fun j hj hC => ?_)
  · rw [weightIn, if_pos (mem_sdiff.1 hj).1]
  · rw [Z_corrupt hG (mem_inter.2 ⟨sub hj, by simpa [hj] using hC⟩), mul_zero]
theorem honest_eq {t : Task G} (hn : t.receivers = ∅) : t.honest = t.parties \ G.corrupt := by simp [Task.honest, hn]

namespace Scene
variable {X : Scene G} {y : Course} {ω ω' : Draw G} {δ : Bool → Vals} {π : Table G} {ε : Party G → Vals} {j : Party G}
theorem pads_old (h : j ∉ X.d.task.receivers) : X.pads j = X.d.task.holders \ G.corrupt := by
  rw [pads, filter_true_of_mem fun _ _ e => absurd e h, Task.side_old h]
theorem pads_of_new (hn : X.d.task.receivers = ∅) (j : Party G) : X.pads j = X.d.task.holders \ G.corrupt := pads_old (by rw [hn]; exact notMem_empty j)
def tot (X : Scene G) (ω : Draw G) : Dealt := fun b n => (X.dealt ω b n).1
abbrev step (X : Scene G) (δ : Bool → Vals) (b : Bool) : Vals := cut (X.P.count X.d.task b) (δ b)
theorem keys_eq (hj : j ∈ X.d.task.honest) : (X.holds ω j).streams = (X.crew.holds ω.1 j).streams := by rw [holds, if_pos hj]
theorem points_eq (hj : j ∈ X.d.task.honest) (b : Bool) :
    X.P.points X.d.task j (X.holds ω j) b = X.P.points X.d.task j (X.crew.holds ω.1 j) b := by rw [holds, if_pos hj]; rfl
theorem entry_eq (hj : j ∈ X.d.task.honest) (b : Bool) :
    X.P.entry X.d.task j (X.holds ω j) b = X.P.entry X.d.task j (X.crew.holds ω.1 j) b := by rw [holds, if_pos hj]; rfl
theorem vals_eq (hj : j ∈ X.d.task.honest) : X.P.vals X.d.task j (X.holds ω j) = X.P.vals X.d.task j (X.crew.holds ω.1 j) := by
  funext b n; simp only [Plan.vals, points_eq hj]
theorem dith_eq (hj : j ∈ X.d.task.honest) :
    (X.holds ω j).dither = if j ∈ X.d.task.rounders ∧ X.d.task.attempts ≠ 0 then ω.dith j else (X.own j).2 := by rw [holds, if_pos hj]
def lean (X : Scene G) (ε : Party G → Vals) (j : Party G) : Vals := if j = X.h then -∑ i ∈ (X.d.task.rounders \ G.corrupt).erase X.h, ε i else ε j
variable (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers = ∅) (hM : X.Moved y δ π ε ω.1 ω'.1)
include hn in
theorem seats_honest {b : Bool} (hj : j ∈ X.d.task.dealtTo b) (hC : j ∉ G.corrupt) : j ∈ X.d.task.honest :=
  honest_eq hn ▸ mem_sdiff.2 ⟨seats_subset_old hn b (List.mem_toFinset.2 hj), hC⟩
include hn in
theorem mem_kept (hj : j ∈ X.d.task.honest) : j ∈ X.d.task.dealtTo true := by
  simpa [Task.dealtTo, hn] using (mem_sdiff.1 (honest_eq hn ▸ hj)).1
include hM in
theorem points_move {b : Bool} (hj : j ∈ X.d.task.honest) (hb : j ∈ X.d.task.dealtTo b) : X.P.points X.d.task j (X.holds ω' j) b =
    X.P.points X.d.task j (X.holds ω j) b + vanishing X.d.task.committee j • X.step δ b := by
  rw [points_eq hj, points_eq hj]; exact hM.points j (mem_sdiff.1 hj).2 b hb
include hG hX hn in
theorem core_roster (b : Bool) : X.d.task.core b ⊆ G.members X.d.task.committee ∧ G.f X.d.task.committee + 1 ≤ #(X.d.task.core b) :=
  ⟨(core_sub _ b).trans (sdiff_subset.trans ((seats_subset_old hn b).trans (old_subset hX.ok))),
    by rw [core_card hG hX.ok b (.inr hn), degree_of hX.ok b (.inr hn)]; rfl⟩
include hG hX hn hM in
theorem dealt_move (b : Bool) : X.dealt ω' b = X.dealt ω b + X.step δ b := by
  have e := roster_weights hG (core_roster hG hX hn b).1 (core_roster hG hX hn b).2
  rw [dealt, dealt, through, through, ← one_smul Twin (X.step δ b), ← e, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have m := mem_sdiff.1 (core_sub _ b hj)
  have s := List.mem_toFinset.1 m.1
  rw [points, points_move hM (seats_honest hn s m.2) s, smul_add, mul_smul, points]
include hG hX hn hM in
theorem tot_move (b n) : X.tot ω' b n = X.tot ω b n + (X.step δ b n).1 := by
  simp only [tot, dealt_move hG hX hn hM, Pi.add_apply, Prod.fst_add]
include hG hX hn hM in
theorem vals_move {b : Bool} (hj : j ∈ X.d.task.honest) (hb : j ∈ X.d.task.dealtTo b) (n : ℕ) : X.P.vals X.d.task j (X.holds ω' j) b n =
    (X.P.vals X.d.task j (X.holds ω j) + (vanishing X.d.task.committee j).1 • (X.tot ω' - X.tot ω)) b n := by
  simp only [Plan.vals, points_move hM hj hb, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, tot_move hG hX hn hM, smul_eq_mul,
    Prod.fst_add, Prod.fst_mul, add_sub_cancel_left]

include hG hX hn in
theorem sum_rounders : ∑ j ∈ X.d.task.rounders \ G.corrupt, weightIn X.d.task.rounders j * vanishing X.d.task.committee j = 1 := rounder_weights hG hX.ok hn
include hG hX hn hM in
theorem round_move (hj : j ∈ X.d.task.rounders \ G.corrupt) {n : ℕ} (lt : n < 2 ^ 21) :
    X.P.additiveShare X.d.task j (X.holds ω' j) n = X.P.additiveShare X.d.task j (X.holds ω j) n + (if j = X.h then (X.step δ true n).1 else 0) + (X.lean ε j n).1 ∧
    (padOver j X.d.task.rounders (X.holds ω' j).streams .rounding n - X.P.weightedMask X.d.task j (X.holds ω' j) n).2 =
      (padOver j X.d.task.rounders (X.holds ω j).streams .rounding n - X.P.weightedMask X.d.task j (X.holds ω j) n).2 -
        (if j = X.h then (X.step δ true n).2 else 0) + (X.lean ε j n).2 := by
  have hh : j ∈ X.d.task.honest := honest_eq hn ▸ sdiff_subset_sdiff ((rounders_subset hG hX.ok).trans (dealers_subset _)) subset_rfl hj
  have one := sum_rounders hG hX hn
  simp only [Plan.additiveShare, Plan.weightedMask, Plan.cx_plain hX.fits.plain, keys_eq hh, hM.round j hj, points_move hM hh (mem_kept hn hh),
    Pi.add_apply, against_apply _ _ _ _ lt, Pi.smul_apply, smul_eq_mul]
  by_cases e : j = X.h
  · subst e
    rw [← add_sum_erase _ _ hj] at one
    have one1 := congrArg Prod.fst one; have one2 := congrArg Prod.snd one
    simp only [Prod.fst_add, Prod.fst_sum, Prod.snd_add, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one] at one1 one2
    simp only [if_true, lean, roundMove, Pi.neg_apply, Finset.sum_apply, Pi.add_apply, sum_add_distrib, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_mul, Prod.snd_mul, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum, ← sum_mul]
    constructor
    · linear_combination (X.step δ true n).1 * one1
    · linear_combination -(X.step δ true n).2 * one2
  · simp only [e, if_false, lean, roundMove, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.snd_sub]
    constructor <;> ring

def outOn (X : Scene G) (y : Course) (v : Dealt) (x : Vals) : OutputShares := fun z k => (y.out.shared z k v, match z with
  | .tieMask => if X.d.task.attempts = 0 ∧ k < 1301 then (x k).2 else 0
  | .macKeys => let n := if X.d.task.attempts = 0 then (1301, 1328) else (5632 * X.d.task.attempts, X.d.task.macCount.2)
    if k < n.2 then (x (n.1 + k)).2 else 0
  | .tagTest => if X.d.task.attempts = 0 ∧ k < 112 then (x (2629 + k)).2 else 0
  | .nonce τ => if (y.out.revealed τ).isSome ∧ k < 2816 then (x (2816 * candidateOf X.d.task (X.d.reply 3) τ + k)).2 else 0
  | _ => 0)
variable (hy : X.Ran y)
include hG hX hn hy in
theorem totals_eq (ω : Draw G) : X.totals ω = X.outOn y (X.tot ω) (X.dealt ω true) := by
  funext z k
  have R := core_roster hG hX hn true
  have one := weights_sum (card_pos.1 (by omega : 0 < #(X.d.task.core true))) ((point_injOn hG _).mono (coe_subset.2 R.1))
    (fun j _ => (point_le hG j).2) 0
  simp only [totals, hn, ne_eq, not_true, and_false, if_false, secretOf, Task.holders_plain hX.fits.plain, ← core_total hn hX.ok, through, Finset.sum_apply,
    Pi.smul_apply, hy.out, smul_eq_mul, outOn]
  refine Prod.ext ?_ ?_
  · have c := (read_affine (y.out.shared z k)).comb (X.d.task.core true) (fun j => (weight G.point (X.d.task.core true) j 0).1)
      (by rw [← Prod.fst_sum, one]; rfl) fun j => X.P.vals X.d.task j (X.holds ω j)
    simp only [read, smul_eq_mul] at c
    simp only [Prod.fst_sum, Prod.fst_mul, ← c]
    refine (hy.kept z k _ _ fun b n lt => ?_).symm
    cases b
    · simp at lt
    · simp [tot, dealt, through, Finset.sum_apply, Prod.fst_sum, points, Plan.vals]
  · simp only [Prod.snd_sum, Prod.snd_mul]
    cases z <;> simp only [mul_zero, sum_const_zero]
    all_goals split_ifs <;> simp [dealt, through, Finset.sum_apply, Prod.snd_sum, points]
include hG hX hn hM hy in
theorem out_move (hj : j ∈ X.d.task.honest) (z : Output) : X.κ.out j (X.holds ω' j) z =
    X.κ.out j (X.holds ω j) z + vanishing X.d.task.committee j • (X.totals ω' z - X.totals ω z) := by
  funext k
  simp only [totals_eq hG hX hn hy, hy.out, outOn, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · have c := (read_affine (y.out.shared z k)).move (X.P.vals X.d.task j (X.holds ω j)) (X.tot ω) (X.tot ω') (vanishing X.d.task.committee j).1
    simp only [read, smul_eq_mul] at c
    simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_sub, ← c]
    refine hy.kept z k _ _ fun b n lt => ?_
    cases b
    · simp at lt
    · exact vals_move hG hX hn hM hj (mem_kept hn hj) n
  · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_sub]
    cases z <;> simp only [sub_zero, mul_zero, add_zero]
    all_goals split_ifs <;> simp [points_move hM hj (mem_kept hn hj), dealt_move hG hX hn hM]
include hG hX hn hM hy in
theorem takes_back (hj : j ∈ X.d.task.honest) : X.takes ω 0 j = X.takes ω' (X.added ω' (X.totals ω) (-π)) j := by
  have ho := honest_eq hn ▸ hj
  have aim (z : Output) : shiftTo X.d.task (X.totals ω') (X.totals ω) j z = vanishing X.d.task.committee j • (X.totals ω z - X.totals ω' z) := by
    have := (new_eq_empty hX.ok).1 hn
    revert this
    cases X.d.task with
    | reshare S k ρ => exact fun h => absurd rfl (h S k ρ)
    | _ => exact fun _ => rfl
  have neg : padOver j (X.d.task.parties \ G.corrupt) (fun i => ((-π) j i, (-π) i j)) .online =
      -padOver j (X.d.task.parties \ G.corrupt) (fun i => (π j i, π i j)) .online := by
    simp only [padOver, if_pos ho, Pi.neg_apply, nth_neg_fun, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> rfl
  funext z
  simp only [takes, carried, added, pads_of_new hn, Task.side_of_new hn, Task.holders_plain hX.fits.plain, Pi.add_apply, Pi.zero_apply, keys_eq hj, hM.late j ho, out_move hG hX hn hM hy hj, aim, neg,
    Pi.single_apply, smul_sub]
  split_ifs <;> abel
end Scene
end MoulinHelped.Adaptive
