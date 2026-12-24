-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Agree`.
import MoulinHelped.Adaptive.Static.Proof.Check.Change
import MoulinHelped.Adaptive.Static.Proof.Redraw.Moved
import MoulinHelped.Adaptive.Static.Proof.Redraw.Quad
open Common MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

theorem rounded_congr (t : Task G) {x x' : ℕ → Moulin.Fp} (h : ∀ g < 2816, x' g = x g) (d : Pair) : rounded t x' d = rounded t x d := by
  have e : both x' = both x := Prod.ext (funext fun k => h k (by omega)) (funext fun k => h _ (by omega))
  rw [rounded, rounded, e]
theorem curve_zero (f : ℕ) (c : ℕ → Vals) : curve f c 0 = c 0 := by simp [curve, sum_range_succ']
namespace Scene
variable {X : Scene G} {y : Course} {ω ω' : Draw G} {δ : Bool → Vals} {π : Table G} {ε : Party G → Vals} {j : Party G}
def body (X : Scene G) (b : Bool) : ℕ × ℕ := if b then (X.P.kept, X.P.keptModQ) else ((X.P.count X.d.task false).1 - 8, 0)
structure Fair (X : Scene G) (y : Course) (ω ω' : Draw G) (δ : Bool → Vals) (ε : Party G → Vals) : Prop where
  changed : X.P.Changed (X.tot ω) y.seen y.r₀.1 y.r₁ y.r₂ (X.tot ω') (X.tot ω')
  met : Met (X.tot ω') y.seen
  blind : ∀ b, fitSum (X.body b) y.r₀ (X.step δ b) = 0
  plain : ∀ n, (X.step δ false n).2 = 0
  audited : ∀ c ∈ (X.d.reply 3).audited, (∀ g < 2816, X.step δ true (2816 * c + g) = 0) ∧ ∀ j, ω'.dith j c = ω.dith j c
  field : ∀ j ∈ X.d.task.rounders \ G.corrupt, ∀ n < 5632 * X.d.task.attempts, ((flat (X.P.roundedShare X.d.task j (X.holds ω' j) (n / 2816)) (n % 2816) : ℤ) : Fq) -
    (flat (X.P.roundedShare X.d.task j (X.holds ω j) (n / 2816)) (n % 2816) : ℤ) = (if j = X.h then (X.step δ true n).2 else 0) - (X.lean ε j n).2
variable (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers = ∅) (hy : X.Ran y) (hM : X.Moved y δ π ε ω.1 ω'.1) (hs : X.Sound ω)
  (hF : X.Fair y ω ω' δ ε)
include hy in
theorem reads : X.P.Reads y.seen := by
  have out {x : Affine} (h : Below X.P.top x) : X.P.Outside x := fun v v' e => h v v' fun b k lt => e b k fun t => by
    rw [t.1] at lt; exact absurd t.2.1 (by simpa [Plan.top] using lt)
  exact fun c hc => ⟨fun z hz => ⟨out ((hy.below c hc).2 z hz).1, out ((hy.below c hc).2 z hz).2⟩, out (hy.below c hc).1⟩
include hX hn hy hs in
theorem met_tot : Met (X.tot ω) y.seen := let ⟨_, e⟩ := hy.trace; (hs.1 hX.fits.plain hn).2 _ e
include hG in
theorem curve_step (c : ℕ → Vals) (b : Bool) : ∃ c', ∀ e, curve X.d.task.f c' e = curve X.d.task.f c e + zAt G X.d.task.committee e • X.step δ b :=
  let ⟨c', h⟩ := (Deg.of_curve _ c).add ((zAt_deg hG _).map (LinearMap.toSpanSingleton Twin Vals (X.step δ b)))
  ⟨c', fun e => (h e).symm⟩
include hG hX hn hy hM hs hF in
theorem sound_move : X.Sound ω' := ⟨fun _ _ => ⟨fun b => by
    obtain ⟨c, hc⟩ := (hs.1 hX.fits.plain hn).1 b
    obtain ⟨c', e⟩ := curve_step (X := X) (δ := δ) hG c b
    exact ⟨c', fun j hj hC => by rw [points, points_move hM (seats_honest hn hj hC) hj, e, ← hc j hj hC]; rfl⟩,
  fun z hz => by
    obtain ⟨_, e⟩ := hy.trace
    obtain rfl := Option.some.inj (e.symm.trans hz)
    exact hF.met⟩, fun h => absurd hX.fits.plain h⟩
include hX hn hy hs hF in
theorem term_tot (m k : ℕ) : y.term X.P m (X.tot ω') k = y.term X.P m (X.tot ω) k := by
  simp only [Course.term, flatten]
  split_ifs with h1 h2 h3 h4
  · rw [hF.changed.field2 (reads hy) _ (by omega)]
  · rfl
  · rw [hF.changed.field4 (reads hy) hX.fits.sized _ _ (by omega)]
  · rfl
  · rcases e : (y.flights.getD (m - 3) [])[k]? with _ | c
    · simp only [Option.elim]
    have hc := List.mem_of_getElem? e
    have hl : y.flights.getD (m - 3) [] ∈ y.flights := by
      rw [List.getD_eq_getElem?_getD] at hc ⊢
      rcases e' : y.flights[m - 3]? with _ | l
      · simp [e'] at hc
      · exact List.mem_of_getElem? e'
    obtain ⟨v, hv⟩ := hy.flights.2 _ hl c hc
    exact (hF.met _ hv).trans (met_tot hX hn hy hs _ hv).symm
include hG hX hn in
theorem dealt_curve {b : Bool} {c : ℕ → Vals} (h : ∀ j ∈ X.d.task.dealtTo b, j ∉ G.corrupt → X.points ω b j = curve X.d.task.f c (G.point j)) :
    X.dealt ω b = c 0 := by
  have R := core_roster hG hX hn b
  rw [← curve_zero X.d.task.f c, ← through_curve ((point_injOn hG _).mono (coe_subset.2 R.1)) (fun j _ => (point_le hG j).2)
    (f := X.d.task.f) R.2 c 0, dealt, through, through]
  refine sum_congr rfl fun j hj => ?_
  have m := mem_sdiff.1 (core_sub _ b hj)
  rw [h j (List.mem_toFinset.1 m.1) m.2]
include hG hX hn hy hM hs hF in
theorem term_honest (m k : ℕ) : let D := X.d.task.dealers.toFinset
    ∑ i ∈ D \ G.corrupt, (weightIn D i).1 * y.term X.P m (X.P.vals X.d.task i (X.crew.holds ω'.1 i)) k =
      ∑ i ∈ D \ G.corrupt, (weightIn D i).1 * y.term X.P m (X.P.vals X.d.task i (X.crew.holds ω.1 i)) k := by
  intro D
  choose c hc using (hs.1 hX.fits.plain hn).1
  choose c' hc' using fun b => curve_step (X := X) (δ := δ) hG (c b) b
  have sub : D ⊆ G.members X.d.task.committee := (dealers_subset _).trans (old_subset hX.ok)
  have seat {i} (hi : i ∈ D) (b) : i ∈ X.d.task.dealtTo b := (dealer_mem_seats hX.ok (List.mem_toFinset.1 hi) b).2 (.inr hn)
  have on' (b) (j) (hj : j ∈ X.d.task.dealtTo b) (hC : j ∉ G.corrupt) : X.points ω' b j = curve X.d.task.f (c' b) (G.point j) := by
    rw [points, points_move hM (seats_honest hn hj hC) hj, hc', ← hc b j hj hC]; rfl
  have all (ω : Draw G) (c : Bool → ℕ → Vals) (h : ∀ b, ∀ j ∈ X.d.task.dealtTo b, j ∉ G.corrupt → X.points ω b j = curve X.d.task.f (c b) (G.point j)) :
      ∑ i ∈ D ∩ G.corrupt, (MoulinMajority.weight G.point D i 0).1 * y.term X.P m (fun b n => (curve X.d.task.f (c b) (G.point i) n).1) k +
      ∑ i ∈ D \ G.corrupt, (weightIn D i).1 * y.term X.P m (X.P.vals X.d.task i (X.crew.holds ω.1 i)) k = y.term X.P m (X.tot ω) k := by
    have e := y.term_sum X.P ((point_injOn hG _).mono (coe_subset.2 sub)) (fun j _ => (point_le hG j).2) (f := X.d.task.f)
      (by rw [List.toFinset_card_of_nodup (dealers_nodup _)]; exact dealers_ge hG hX.ok hn) c m k
    rw [show X.tot ω = fun b n => (c b 0 n).1 from funext fun b => funext fun n => by rw [tot, dealt_curve hG hX hn (h b)], ← e,
      ← sum_inter_add_sum_sdiff D G.corrupt]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    have m := mem_sdiff.1 hi
    rw [weightIn, if_pos m.1, ← vals_eq (seats_honest hn (seat m.1 true) m.2)]
    congr 2; funext b n; exact congrArg (fun v : Vals => (v n).1) (h b i (seat m.1 b) m.2)
  have e := (all ω' c' on').trans ((term_tot hX hn hy hs hF m k).trans (all ω c hc).symm)
  rwa [sum_congr rfl fun i hi => by
    simp only [hc', ← Z_eq, Z_corrupt hG (mem_inter.2 ⟨sub (mem_inter.1 hi).1, (mem_inter.1 hi).2⟩), zero_smul, add_zero]; rfl,
    add_right_inj] at e
include hG hX hn hy hM hs hF in
theorem sums_move (hj : j ∈ X.d.task.honest) {m : ℕ} (hm : m < 32) :
    (X.holds ω j).padded X.d.task j m (2 ^ 21) (y.term X.P m (X.P.vals X.d.task j (X.holds ω j))) =
      (X.holds ω' j).padded X.d.task j m (2 ^ 21) (y.term X.P m (X.P.vals X.d.task j (X.holds ω' j))) := by
  simp only [PartyState.padded, keys_eq hj, vals_eq hj]
  by_cases hD : j ∈ X.d.task.dealers.toFinset
  swap
  · simp only [weightIn, padOver, if_neg hD, zero_smul]
  have hj' := mem_sdiff.2 ⟨hD, (mem_sdiff.1 hj).2⟩
  have sum := term_honest hG hX hn hy hM hs hF m
  funext n
  simp only [cut, Nat.not_lt_zero, if_false]
  split_ifs with lt
  swap
  · rfl
  simp only [hM.shows _ j hj', Pi.add_apply, against_apply _ _ _ _ lt, Fin.val_ofNat, Nat.mod_eq_of_lt hm]
  refine Prod.ext ?_ rfl
  dsimp only
  by_cases e : j = X.h
  · subst e
    have s := sum n
    dsimp only at s
    rw [← add_sum_erase _ _ hj', ← add_sum_erase _ _ hj'] at s
    simp only [if_true, showMove, ofP, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.fst_add,
      Prod.fst_mul, Prod.fst_neg, Prod.fst_sum, mul_sub, sum_sub_distrib]
    linear_combination -s
  · simp only [e, if_false, showMove, ofP, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.fst_add, Prod.fst_mul]
    ring
include hG hX hn hM hF in
theorem field_move (hj : j ∈ X.d.task.honest) : X.P.roundingMessage X.d.task j (X.holds ω j) = X.P.roundingMessage X.d.task j (X.holds ω' j) := by
  simp only [Plan.roundingMessage, Task.cands_plain hX.fits.plain]
  split_ifs with hR
  swap
  · rfl
  have hj' := mem_sdiff.2 ⟨hR, (mem_sdiff.1 hj).2⟩
  have cap : 5632 * X.d.task.attempts ≤ 2 ^ 18 := hX.fits.parts.2.2.1.trans hX.fits.counts.2.2.2.2
  funext n
  simp only [cut, Nat.not_lt_zero, if_false]
  split_ifs with lt
  swap
  · rfl
  have e := (round_move hG hX hn hM hj' (n := n) (by omega)).2
  refine Prod.ext rfl ?_
  simp only [Pi.add_apply, Pi.sub_apply, ofQ, Prod.snd_add, Prod.snd_sub] at e ⊢
  linear_combination -e - hF.field j hj' n (by omega)
include hX hn hy hM hF in
theorem audit_move (hj : j ∈ X.d.task.honest) :
    X.P.audit X.d.task j (X.holds ω j) (X.d.reply 3) = X.P.audit X.d.task j (X.holds ω' j) (X.d.reply 3) := by
  simp only [Plan.audit, Message.mk.injEq, true_and, and_true, Plan.cx_plain hX.fits.plain, Task.audits_plain hX.fits.plain]
  constructor
  · refine congrArg (cut _) (funext fun g => ?_)
    refine sum_congr rfl fun n hn' => ?_
    have lt : n / 2816 < ((X.d.reply 3).audited.sort (· ≤ ·)).length := by
      have := mem_range.1 (mem_filter.1 hn').1
      rw [length_sort, hy.audited.1]; omega
    have mem : ((X.d.reply 3).audited.sort (· ≤ ·)).getD (n / 2816) 0 ∈ (X.d.reply 3).audited := by
      rw [List.getD_eq_getElem _ _ lt]; exact (mem_sort _).1 (List.getElem_mem lt)
    rw [points_move hM hj (mem_kept hn hj), Pi.add_apply, Pi.smul_apply, (hF.audited _ mem).1 _ (Nat.mod_lt _ (by omega)),
      smul_zero, add_zero]
  · funext c
    split_ifs with h
    · simp only [dith_eq hj]; split_ifs
      · rw [(hF.audited c h.2).2 j]
      · rfl
    · rfl
include hG hX hn hy hM hs hF in
theorem agree (hj : j ∈ X.d.task.honest) : y.Agree X.P X.d j (X.holds ω j) (X.holds ω' j) := by
  have whole (hD : j ∈ X.d.task.dealers) : X.P.vals X.d.task j (X.holds ω' j) =
      X.P.vals X.d.task j (X.holds ω j) + (vanishing X.d.task.committee j).1 • (X.tot ω' - X.tot ω) :=
    funext fun b => funext fun n => vals_move hG hX hn hM hj ((dealer_mem_seats hX.ok hD b).2 (.inr hn)) n
  have fit (b) (hb : j ∈ X.d.task.dealtTo b) : fitSum (X.body b) y.r₀ (X.P.points X.d.task j (X.holds ω j) b) =
      fitSum (X.body b) y.r₀ (X.P.points X.d.task j (X.holds ω' j) b) := by
    rw [points_move hM hj hb, ← fitSumL_apply, ← fitSumL_apply, map_add, map_smul, fitSumL_apply _ _ (X.step δ b), hF.blind,
      smul_zero, add_zero]
  refine ⟨fun b => ?_, fun m hm => sums_move hG hX hn hy hM hs hF hj hm, field_move hG hX hn hM hF hj,
    fun _ => audit_move hX hn hy hM hF hj, ?_, fit true (mem_kept hn hj), fun hD => ⟨?_, fit false hD⟩⟩
  · rw [entry_eq hj, entry_eq hj, hM.entry j (mem_sdiff.1 hj).2]
  · by_cases hD : j ∈ X.d.task.dealers
    · refine ⟨fun n lt => ?_, ?_⟩
      · rw [whole hD, (X.P.coin_affine n).move, hF.changed.coin n lt, sub_self, smul_zero, add_zero]
      · rw [points_move (b := false) hM hj hD, wide_add, wide_smul, Prod.snd_add]
        simp [wide, hF.plain, Pi.zero_def.symm]
    · have zero (o : PartyState G) : X.P.points X.d.task j o false = 0 := if_neg hD
      exact ⟨fun n _ => by simp [Plan.coin, Plan.quad, read, cell, Plan.vals, zero], by rw [zero, zero]⟩
  · rw [whole hD, (X.P.ends_affine ..).move, hF.changed.ends_met (reads hy) hX.fits.sized _ _ hy.products (met_tot hX hn hy hs) hF.met hy.far,
      sub_self, smul_zero, add_zero]
include hG hX hn hy hM hs hF in
theorem same_move : X.Same ω ω' := fun j hj => hy.agree j hj _ _ (agree hG hX hn hy hM hs hF hj)
end Scene
end MoulinHelped.Adaptive
