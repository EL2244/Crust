import MoulinHelped.Live.Proof.Entries
/-! # With honest rounding parties, the drawn nonce lifts to an integer vector near x / (2 g) -/
open MoulinMajority
open Moulin MoulinHelped.Correct MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.FirstBatch
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles}

def nonceOf (z : Fin 8 → FirstBatch.Drawn) (τ : ℕ) : Pair := Proof.slice (z (.ofNat 8 (τ / 4))).1.nonce (.ofNat 4 τ)
section
variable (w : World G) (a : PrepRun G) (κ : PrepResult G) (h : Party G) (τ : ℕ)
def restP (n : ℕ) : Fp := (w.secrets a κ (.nonce τ) n).1 - a.transcript.task.plan.additiveShare a.transcript.task h (w.holds a.transcript h) (2816 * roundingPair a.transcript τ + n)
def restQ : Both Fq := both (fun k => (w.secrets a κ (.nonce τ) k).2 -
  (flat (a.transcript.task.plan.roundedShare a.transcript.task h (w.holds a.transcript h) (roundingPair a.transcript τ)) k : ℤ)) + pubOf w a.transcript κ.revealed τ
def newPart (x e : Pair) : Pair :=
  rounded a.transcript.task (fun n => flat (modP x) n - restP w a κ h τ n) (e - w.otherDithers a.transcript h (roundingPair a.transcript τ))
end

theorem both_cast (y : Pair) : both (fun n => ((flat y n : ℤ) : Fq)) = (modq y.1, modq y.2) := by
  conv_rhs => rw [← both_flat y]
  rfl
theorem both_congr {α : Type} {x y : ℕ → α} (h : ∀ k < 2816, x k = y k) : both x = both y :=
  Prod.ext (funext fun k => h _ (by have := k.2; omega)) (funext fun k => h _ (by have := k.2; omega))

variable {w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {h : Party G} {τ c : ℕ}
theorem drawn_vals (ho : (κ.revealed τ).isSome) (z : World G × State G × Bool) (m : Fin 2816 → Fp) (β : Fin 8 → FirstBatch.Drawn)
    (δ : Fin 32 → Pair) : let u := (β (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ); let r := newPart w a κ h τ (nonceOf β τ) (nth δ τ)
    (drawnOf z w a κ (aimL w a κ h m β δ)).vals τ = some ⟨nonceOf β τ, u.1.gn + u.2, u.2.val / 2 ^ 37,
      centredP fun i => (keyTotal z.2.1 a.transcript.task i).1, restQ w a κ h τ + (modq r.1, modq r.2)⟩ := by
  intro u r
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ho
  have e : both (w.mq Task.plan a κ h τ (flat (modP (nonceOf β τ))) (nth δ τ)) + pubOf w a.transcript κ.revealed τ =
      restQ w a κ h τ + (modq r.1, modq r.2) := by
    rw [restQ, add_right_comm, ← both_cast r]; rfl
  rw [← e]
  show (κ.revealed τ).map _ = _
  rw [hx, Option.map_some]
  exact congrArg some (of_aimL ho _ _)

theorem pair_lift (t : Task G) {ι : Type} (R : Finset ι) (X : ι → ℕ → Fp) (d : ι → Pair) (x : Pair) : ∃ y : Pair,
    (let r := rounded t (fun n => flat (modP x) n - ∑ i ∈ R, X i n) 0;
      ((modq y.1, modq y.2) : Both Fq) = ∑ i ∈ R, (modq (rounded t (X i) (d i)).1, modq (rounded t (X i) (d i)).2) + (modq r.1, modq r.2)) ∧
    Correct.Near t.row.sc1 (#R + 1) x.1 (∑ i ∈ R, d i).1 y.1 ∧ Correct.Near t.row.sc2 (#R + 1) x.2 (∑ i ∈ R, d i).2 y.2 := by
  obtain ⟨y₁, a1, b1⟩ := Correct.part_lift (Correct.row_eq t).1 R (fun i (k : Fin (5 * 256)) => X i k) (fun i => (d i).1) x.1
  obtain ⟨y₂, a2, b2⟩ := Correct.part_lift (Correct.row_eq t).2 R (fun i (k : Fin (6 * 256)) => X i (1280 + k)) (fun i => (d i).2) x.2
  have f1 (k : Fin (5 * 256)) : flat (modP x) k = (x.1 k : ℤ) := by rw [flat, if_pos k.2, nth_fin]; rfl
  have f2 (k : Fin (6 * 256)) : flat (modP x) (1280 + k) = (x.2 k : ℤ) := by
    rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
  refine ⟨(y₁, y₂), Prod.ext (funext fun k => ?_) (funext fun k => ?_), by rw [Prod.fst_sum]; exact b1, by rw [Prod.snd_sum]; exact b2⟩
  · rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
    refine (a1 k).trans ?_
    rw [← f1]; rfl
  · rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    refine (a2 k).trans ?_
    rw [← f2]; rfl

theorem firsts_subset (hG : G.Ok) {t : Task G} (ok : t.Ok) (hn : t.receivers = ∅) (honest : Disjoint t.rounders G.corrupt) : t.leastHonest ⊆ t.rounders := by
  have e : (t.holders.sort (· ≤ ·)).filter (· ∉ G.corrupt) = (t.holders \ G.corrupt).sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) ((Finset.pairwise_sort _ _).filter _) (Finset.pairwise_sort _ _) ?_
    rw [List.perm_ext_iff_of_nodup ((sort_nodup _ _).filter _) (sort_nodup _ _)]
    simp
  have len : t.f + 1 ≤ ((t.holders.sort (· ≤ ·)).take (2 * t.f + 1)).length := by
    have := (rounders_card hG ok hn).symm.trans_le (List.toFinset_card_le _)
    omega
  intro j hj
  rw [Task.leastHonest, ← e, ← List.take_append_drop (2 * t.f + 1) (t.holders.sort (· ≤ ·)), List.filter_append,
    List.filter_eq_self.2 fun i hi => decide_eq_true (disjoint_left.1 honest (List.mem_toFinset.2 hi)),
    List.take_append_of_le_length len] at hj
  exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
theorem lead_firsts {t : Task G} (hh : (t.holders \ G.corrupt).min = some h) : h ∈ t.leastHonest := by
  have m : h ∈ (t.holders \ G.corrupt).sort (· ≤ ·) := (mem_sort _).2 (Finset.mem_of_min hh)
  have p := Finset.pairwise_sort (t.holders \ G.corrupt) (· ≤ ·)
  rw [Task.leastHonest]
  rcases e : (t.holders \ G.corrupt).sort (· ≤ ·) with _ | ⟨b, l⟩
  · rw [e] at m; cases m
  have hb : h ≤ b := Finset.min_le_of_eq ((mem_sort (· ≤ ·)).1 (e ▸ List.mem_cons_self)) hh
  rw [e] at m p
  obtain rfl : h = b := (List.mem_cons.1 m).elim id fun m' => le_antisymm hb ((List.pairwise_cons.1 p).1 h m')
  simp

variable {S : Finset (Party G)} {key : KeyInfo} {K : Size}
theorem cx_sound (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .batch S key K) (sound : w.Sound Task.plan a.transcript) :
    ∃ cc, ∀ j ∈ a.transcript.task.holders \ G.corrupt,
    cut (2816 * a.transcript.task.candidates, 2816 * a.transcript.task.candidates) (a.transcript.task.plan.nonceMask a.transcript.task j (w.holds a.transcript j)) = curve a.transcript.task.f cc (G.point j) := by
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨cc, h⟩ := (sound.1 h0 hn).1 true
    refine ⟨fun m => cutL (2816 * a.transcript.task.candidates, 2816 * a.transcript.task.candidates) (cc m), fun j hj => ?_⟩
    rw [Task.holders_plain h0] at hj
    rw [← map_curve, Plan.cx_plain h0, ← h j (by simpa [Task.dealtTo, hn] using (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2]; rfl
  · obtain ⟨cc, h'⟩ := (sound.2 h0).1 true
    have h (j) (hj : j ∈ a.transcript.task.holders \ G.corrupt) : cut (Packed.place a.transcript.task true 11, (count a.transcript.task true).2 - 16) (w.pointsK a.transcript true j) =
      curve a.transcript.task.f cc (G.point j) := h' j ((Finset.mem_sort _).2 (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2
    have hS := sizes G _ ⟨hG, ok, h0⟩
    refine ⟨fun m => cut (2816 * a.transcript.task.candidates, 2816 * a.transcript.task.candidates) fun n => ((cc m (Redraw.cxAt a.transcript.task n)).1, (cc m n).2), fun j hj => ?_⟩
    funext n
    by_cases lt : n < 2816 * a.transcript.task.candidates
    · have l1 := (Redraw.cx_lt hS lt).2
      have l2 := Redraw.count_le_place (t := a.transcript.task) true (show 3 ≤ 11 by omega)
      have l3 : rest a.transcript.task true ≤ (count a.transcript.task true).1 := by simp only [count, if_true]; omega
      have l4 : n < (count a.transcript.task true).2 - 16 := by simp only [count, if_true]; omega
      have e1 := congrArg Prod.fst (congrFun (h j hj) (Redraw.cxAt a.transcript.task n))
      have e2 := congrArg Prod.snd (congrFun (h j hj) n)
      simp only [cut, if_pos (show Redraw.cxAt a.transcript.task n < Packed.place a.transcript.task true 11 by omega), if_pos l4, curve_fst, curve_snd] at e1 e2
      refine Prod.ext ?_ ?_
      · simp only [cut, if_pos lt, curve_fst, ← e1, Plan.cx_packed h0]; rfl
      · simp only [cut, if_pos lt, curve_snd, ← e2, Plan.cx_packed h0]; rfl
    · exact Prod.ext (by simp [cut, lt, curve_fst]) (by simp [cut, lt, curve_snd])

theorem totals_sound (hG : G.Ok) (W : Well w g s ds) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) (ht : a.transcript.task = .batch S key K)
    (sound : w.Sound Task.plan a.transcript) (honest : Disjoint a.transcript.task.rounders G.corrupt) (ho : (κ.revealed τ).isSome) {k : ℕ} (hk : k < 2816) :
    let t := a.transcript.task
    (if t.slots = 0 then (κ.revealed τ).getD 0 k else Correct.handed w a.transcript τ k) = (w.secrets a κ (.nonce τ) k).1 -
      ∑ i ∈ t.rounders, t.plan.additiveShare t i (w.holds a.transcript i) (2816 * roundingPair a.transcript τ + k) ∧
    (w.secrets a κ (.nonce τ) k).2 + roundedSum w a.transcript τ k =
      ∑ i ∈ t.rounders, ((flat (t.plan.roundedShare t i (w.holds a.transcript i) (roundingPair a.transcript τ)) k : ℤ) : Fq) := by
  intro t
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ho
  have ok : t.Ok := (W.sane.runs c a hc).task.1
  have hn : t.receivers = ∅ := by simp only [t, ht]; rfl
  have ok' : t.afterCommit.Ok := ok.after hG
  have old : t.afterCommit.parties = t.holders := Task.after_old _
  have nw : t.afterCommit.receivers = ∅ := by rw [Task.after_new, hn]
  have ff : t.afterCommit.f = t.f := Task.after_f _
  obtain ⟨cc, fit⟩ := cx_sound hG ok ht sound
  have pos : 0 < t.attempts := by have := ok.2.2.2; simp only [t, ht] at this ⊢; show 0 < K.attempts; omega
  have lt : 2816 * roundingPair a.transcript τ + k < 2816 * t.candidates := by
    have := live_lt_cands t (a.transcript.reply 3) pos τ; simp only [roundingPair]; nlinarith
  have kp {i} (hi : i ∈ t.rounders) : i ∈ t.holders \ G.corrupt := mem_sdiff.2 ⟨Find.rounders_holders hG ok hn hi, disjoint_left.1 honest hi⟩
  have ko {i} (hi : i ∈ t.holders \ G.corrupt) : i ∈ t.parties \ G.corrupt := sdiff_subset_sdiff (Task.holders_subset _) (Subset.refl _) hi
  have swap : ∀ i ∈ t.rounders, ∀ j ∈ t.rounders, i ≠ j → (w.holds a.transcript i).streams j = ((w.holds a.transcript j).streams i).swap :=
    fun i hi j hj _ => Correct.keys_swap hG W hc hκ ht (ko (kp hi)) (ko (kp hj))
  let E (j : Party G) : OutputShares := (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b)
  have tot : w.secrets a κ (.nonce τ) = secretOf t.afterCommit.parties t.afterCommit.f E (.nonce τ) := by
    rw [World.secrets, if_neg (by simp), old, ff]
  have at' (j) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : ∃ δ : Fp, E j (.nonce τ) k =
      curve t.afterCommit.f cc (G.point j) (2816 * roundingPair a.transcript τ + k) + (δ, 0) ∧ (t.slots = 0 → δ = x k) ∧ (t.slots ≠ 0 → δ = ((w.holds a.transcript j).received true j
        (Packed.place t true 6 + (t.slots * (polysPerUnit t * (11 * τ + k / 256) + k % 256 % polysPerUnit t) + k % 256 / polysPerUnit t))).1) := by
    obtain ⟨δ, h1, h2, h3⟩ := Correct.nx_form hG W.sane hc hκ ht hx hk
    refine ⟨δ j (w.holds a.transcript j), ?_, fun h => h2 h _ _, fun h => h3 h j (mem_sdiff.1 hj).1 _⟩
    obtain ⟨b, -, hb, -⟩ := Correct.mate_of hG W hc hκ (ko (old ▸ hj))
    have e : E j = κ.out j (w.holds a.transcript j) := by simp only [E, World.holds, hb, Option.elim]
    rw [e, h1, ff, ← fit j (old ▸ hj)]
    simp only [cut, if_pos (show _ < 2816 * a.transcript.task.candidates from lt)]
  refine ⟨?_, ?_⟩
  · rw [Correct.sum_share hG ok hn (fun i hi => fit i (kp hi)) swap lt, tot]
    split_ifs with h0
    · rw [Correct.tot_fst hG ok' nw (E := E) (y := .nonce τ) (k := k) (x := x k) (c := cc) (n := 2816 * roundingPair a.transcript τ + k) fun j hj => by
        obtain ⟨δ, h1, h2, -⟩ := at' j hj; rw [h1, ← h2 h0]; rfl, hx, Option.getD_some]
      ring
    · let H (j : Party G) : OutputShares := fun _ => (w.peerRun a.transcript j).elim 0 (·.own.1.received true j)
      let e := Packed.place t true 6 + (t.slots * (polysPerUnit t * (11 * τ + k / 256) + k % 256 % polysPerUnit t) + k % 256 / polysPerUnit t)
      have z := Correct.tot_fst hG ok' nw (E := fun j _ _ => ((E j (.nonce τ) k).1 - (H j .keyMask e).1, 0)) (y := .keyMask) (k := 0) (x := 0) (c := cc)
        (n := 2816 * roundingPair a.transcript τ + k) fun j hj => by
          obtain ⟨δ, h1, -, h3⟩ := at' j hj
          obtain ⟨b, -, hb, -⟩ := Correct.mate_of hG W hc hκ (ko (old ▸ hj))
          simp only [h1, h3 h0, H, World.holds, hb, Option.elim, Prod.fst_add, add_zero]; exact add_sub_cancel_right ..
      have u := (Correct.total_fst hG ok' nw H .keyMask e).1
      rw [(Correct.total_fst hG ok' nw _ _ _).1] at z
      simp only [mul_sub, sum_sub_distrib, ← u, add_zero] at z
      rw [(Correct.total_fst hG ok' nw E _ _).1, ← z, Correct.handed, ← ff]
      exact (sub_sub_cancel ..).symm
  · rw [tot, Correct.tot_snd hG ok' nw (c := cc) (n := 2816 * roundingPair a.transcript τ + k) fun j hj => by
      obtain ⟨δ, h1, -⟩ := at' j hj; rw [h1]; exact add_zero _, roundedSum,
      sum_congr rfl fun i hi => Correct.field_sent hG W hc hκ ht (ko (kp hi)) _,
      Correct.sum_field hG ok hn (fun i hi => fit i (kp hi)) swap lt lt,
      show (2816 * roundingPair a.transcript τ + k) / 2816 = roundingPair a.transcript τ by omega, show (2816 * roundingPair a.transcript τ + k) % 2816 = k by omega]
    ring

theorem lift_well (hG : G.Ok) (W : Well w g s ds) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) (ht : a.transcript.task = .batch S key K)
    (sound : w.Sound Task.plan a.transcript) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) (honest : Disjoint a.transcript.task.rounders G.corrupt)
    (ho : (κ.revealed τ).isSome) (x e : Pair) : let r := newPart w a κ h τ x e
    ∃ y : Pair, restQ w a κ h τ + (modq r.1, modq r.2) = (modq y.1, modq y.2) ∧
      Correct.Near a.transcript.task.row.sc1 (#a.transcript.task.rounders + 1) x.1 (e + restOf w a.transcript τ).1 y.1 ∧
      Correct.Near a.transcript.task.row.sc2 (#a.transcript.task.rounders + 1) x.2 (e + restOf w a.transcript τ).2 y.2 := by
  intro r
  have T (k) (hk : k < 2816) := totals_sound hG W hc hκ ht sound honest ho hk
  have sub := firsts_subset hG (W.sane.runs c a hc).task.1 (by rw [ht]; rfl) honest
  have hF := lead_firsts hh
  have hR := sub hF
  let t := a.transcript.task; let n := roundingPair a.transcript τ
  let X (i : Party G) (k : ℕ) : Fp := if i = h then flat (modP x) k - restP w a κ h τ k else t.plan.additiveShare t i (w.holds a.transcript i) (2816 * n + k)
  let d (i : Party G) : Pair := if i = h then e - w.otherDithers a.transcript h n else (w.holds a.transcript i).dither n
  let Y (i : Party G) : Both Fq := (modq (t.plan.roundedShare t i (w.holds a.transcript i) n).1, modq (t.plan.roundedShare t i (w.holds a.transcript i) n).2)
  obtain ⟨y, hy, b⟩ := pair_lift t t.rounders X d x
  have dith (i) : ((w.peerRun a.transcript i).elim 0 fun b => b.own.2 n) = (w.holds a.transcript i).dither n := by
    unfold World.holds; cases w.peerRun a.transcript i <;> rfl
  have sumd : ∑ i ∈ t.rounders, d i = e + restOf w a.transcript τ := by
    have h1 := sum_sdiff (f := fun i => (w.holds a.transcript i).dither n) sub
    rw [← add_sum_erase _ _ hF, ← add_sum_erase _ _ hR] at h1
    have h2 : ∑ i ∈ t.rounders.erase h, d i = ∑ i ∈ t.rounders.erase h, (w.holds a.transcript i).dither n :=
      sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ hR, h2, show d h = e - w.otherDithers a.transcript h n from if_pos rfl, World.otherDithers, restOf]
    simp only [show roundingPair a.transcript τ = n from rfl, dith]
    rw [← add_left_cancel ((add_left_comm ..).symm.trans h1)]
    abel
  have shown : rounded t (fun k => flat (modP x) k - ∑ i ∈ t.rounders, X i k) 0 =
      rounded t (fun k => if t.slots = 0 then (κ.revealed τ).getD 0 k else Correct.handed w a.transcript τ k) 0 := by
    unfold rounded
    rw [both_congr fun k hk => ?_]
    have h2 : ∑ i ∈ t.rounders.erase h, X i k = ∑ i ∈ t.rounders.erase h, t.plan.additiveShare t i (w.holds a.transcript i) (2816 * n + k) :=
      sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)
    rw [(T k hk).1, ← add_sum_erase _ _ hR, ← add_sum_erase _ _ hR, h2, show X h k = _ from if_pos rfl, restP]
    ring
  have parts : ∑ i ∈ t.rounders, (modq (rounded t (X i) (d i)).1, modq (rounded t (X i) (d i)).2) =
      (modq r.1, modq r.2) + ∑ i ∈ t.rounders.erase h, Y i := by
    rw [← add_sum_erase _ _ hR]
    refine congrArg₂ (· + ·) (by simp only [X, d, if_true]; rfl) (sum_congr rfl fun i hi => ?_)
    simp only [X, d, if_neg (ne_of_mem_erase hi)]; rfl
  have old : both (fun k => (w.secrets a κ (.nonce τ) k).2 - (flat (t.plan.roundedShare t h (w.holds a.transcript h) n) k : ℤ)) + both (roundedSum w a.transcript τ) =
      ∑ i ∈ t.rounders.erase h, Y i := by
    have e1 : both (fun k => ∑ i ∈ t.rounders.erase h, ((flat (t.plan.roundedShare t i (w.holds a.transcript i) n) k : ℤ) : Fq)) = ∑ i ∈ t.rounders.erase h, Y i := by
      simp only [Y, ← both_cast]
      exact Prod.ext (by rw [Prod.fst_sum]; funext k; rw [Finset.sum_apply]; rfl) (by rw [Prod.snd_sum]; funext k; rw [Finset.sum_apply]; rfl)
    rw [← e1]
    refine both_congr (x := fun k => (w.secrets a κ (.nonce τ) k).2 - (flat (t.plan.roundedShare t h (w.holds a.transcript h) n) k : ℤ) + roundedSum w a.transcript τ k)
      fun k hk => ?_
    rw [sub_add_eq_add_sub, (T k hk).2, ← add_sum_erase _ _ hR, add_sub_cancel_left]
  refine ⟨y, ?_, sumd ▸ b⟩
  dsimp only at hy
  rw [hy, parts, shown, ← old, restQ, pubOf]
  abel

theorem lift_pass (hG : G.Ok) {z : St (Mid G g)} (hz : Reached z) (un : z.2.2 = false) {I : SessionId G}
    (P : z.1.Passing z.2.1.takes w a κ I) (lk : z.1.committed.lookup I = none) (ht : a.transcript.task = .batch S key K)
    (sound : w.Sound Task.plan a.transcript) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) (honest : Disjoint a.transcript.task.rounders G.corrupt)
    (ho : (κ.revealed τ).isSome) (x e : Pair) : let r := newPart w a κ h τ x e
    ∃ y : Pair, restQ w a κ h τ + (modq r.1, modq r.2) = (modq y.1, modq y.2) ∧
      Correct.Near a.transcript.task.row.sc1 (#a.transcript.task.rounders + 1) x.1 (e + restOf w a.transcript τ).1 y.1 ∧
      Correct.Near a.transcript.task.row.sc2 (#a.transcript.task.rounders + 1) x.2 (e + restOf w a.transcript τ).2 y.2 := by
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM hz un
  have R := ((kept_holds G g hG).2 _ _ ds W).2.1 w a κ I P
  rw [lk, if_neg (by simp)] at R
  obtain ⟨c, hc⟩ := List.getElem?_of_mem P.run.1
  exact lift_well (w := w.with I _) hG (R sound 0 0 0).well hc P.run.2.1 ht sound hh honest ho x e

end MoulinHelped.Live
