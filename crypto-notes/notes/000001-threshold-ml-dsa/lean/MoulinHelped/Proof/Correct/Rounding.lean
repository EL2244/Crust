import MoulinHelped.Proof.Blame.Glob
import MoulinHelped.Proof.Correct.Nonce
import MoulinHelped.Proof.Correct.Phase
import MoulinHelped.Proof.Findings.DealAudit
open Moulin Moulin.Proof MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {c τ : ℕ}

def Drawn (D : Due G) : Prop := ∀ τ, (D.told τ).isSome → ∃ (β : Block) (i : Fin 4), ∀ k < 2816,
  (secretOf D.base.afterCommit.task.parties D.base.afterCommit.task.f D.raw (.nonce τ) k).1 = flat (modP (Proof.slice β.nonce i)) k
theorem tot_snd (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) {E : Party G → OutputShares} {y : Output} {k n : ℕ} {c : ℕ → Vals}
    (h : ∀ j ∈ t.parties \ G.corrupt, (E j y k).2 = (curve t.f c (G.point j) n).2) : (secretOf t.parties t.f E y k).2 = (c 0 n).2 := by
  have := curve_total hG ht hn (E := E) (L := fun o => ofQ fun _ => (o y k).2) (c := fun m => ofQ fun _ => (c m n).2) (.ofQ fun _ => .snd y k)
    fun j hj => funext fun i => Prod.ext (by simp [curve_fst, ofQ]) (by simp only [curve_snd, ofQ, h j hj])
  exact (congrArg Prod.snd (congrFun this 0)).symm
theorem tot_fst (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) {E : Party G → OutputShares} {y : Output} {k n : ℕ} {c : ℕ → Vals} {x : Fp}
    (h : ∀ j ∈ t.parties \ G.corrupt, (E j y k).1 = (curve t.f c (G.point j) n).1 + x) : (secretOf t.parties t.f E y k).1 = (c 0 n).1 + x := by
  have := curve_total hG ht hn (E := E) (L := fun o => ofP fun _ => (o y k).1) (c := fun m => ofP fun _ => (c m n).1 + if m = 0 then x else 0)
    (.ofP fun _ => .fst y k) fun j hj => funext fun i => Prod.ext (by
      simp [curve_fst, ofP, h j hj, mul_add, sum_add_distrib]) (by simp [curve_snd, ofP])
  simpa [ofP] using (congrArg Prod.fst (congrFun this 0)).symm
section
variable {t : Task G} {o : Party G → PartyState G} {cc : ℕ → Vals} {M m : ℕ} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅)
  (hc : ∀ j ∈ t.rounders, cut (M, M) (t.plan.nonceMask t j (o j)) = curve t.f cc (G.point j))
  (hA : ∀ i ∈ t.rounders, ∀ j ∈ t.rounders, i ≠ j → (o i).streams j = ((o j).streams i).swap) (hm : m < M)
include hG ht hn hc hm
theorem sum_rounding : ∑ i ∈ t.rounders, t.plan.weightedMask t i (o i) m = cc 0 m := by
  obtain ⟨-, hRc, hRn⟩ := Find.rounders_facts hG ht hn
  have e : ∑ i ∈ t.rounders, t.plan.weightedMask t i (o i) m = through G.point t.rounders (fun i => curve t.f cc (G.point i)) 0 m := by
    rw [through, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Plan.weightedMask, weightIn, if_pos hi, ← hc i hi]
    simp [cut, hm]
  rw [e, Find.through_curve hRn (by omega) cc 0]
  simp [curve, Finset.sum_range_succ']
include hA
theorem sum_share : ∑ i ∈ t.rounders, t.plan.additiveShare t i (o i) m = (cc 0 m).1 := by
  have e : ∑ i ∈ t.rounders, (t.plan.weightedMask t i (o i) m + padOver i t.rounders (o i).streams .rounding m) = cc 0 m := by
    rw [Finset.sum_add_distrib, sum_rounding hG ht hn hc hm, ← Finset.sum_apply, Find.pads_cancel_of hA .rounding]
    simp
  simp only [Plan.additiveShare]
  rw [← Prod.fst_sum, e]
theorem sum_field (hm' : m < 2816 * t.candidates) : ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (o i) m).2 =
    ∑ i ∈ t.rounders, ((flat (t.plan.roundedShare t i (o i) (m / 2816)) (m % 2816) : ℤ) : Fq) - (cc 0 m).2 := by
  have e : ∀ i ∈ t.rounders, (t.plan.roundingMessage t i (o i) m).2 =
      ((flat (t.plan.roundedShare t i (o i) (m / 2816)) (m % 2816) : ℤ) : Fq) - (t.plan.weightedMask t i (o i) m).2 +
        (padOver i t.rounders (o i).streams .rounding m).2 := by
    intro i hi
    simp [Plan.roundingMessage, hi, cut, ofQ, hm']
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Prod.snd_sum, ← Prod.snd_sum,
    sum_rounding hG ht hn hc hm, ← Finset.sum_apply, Find.pads_cancel_of hA .rounding]
  simp
end
theorem row_eq (t : Task G) : Moulin.P = 2 * t.row.sc1 * q * t.row.lift1 + 1 ∧ Moulin.P = 2 * t.row.sc2 * q * t.row.lift2 + 1 := by
  unfold Task.row; cases G.params t.committee <;> exact ⟨by decide, by decide⟩
theorem part_lift {ι : Type} {n sc Λ : ℕ} (hP : Moulin.P = 2 * sc * q * Λ + 1) (R : Finset ι) (X : ι → Fin n → Fp) (e : ι → Fin n → ℤ)
    (x : Fin n → ℤ) : ∃ y : Fin n → ℤ, (∀ k, (y k : Fq) = ∑ i ∈ R, ((e i k + (-(q * Λ) * X i k - e i k : Fp).valMinAbs : ℤ) : Fq) +
      ((0 + (-(q * Λ) * ((x k : Fp) - ∑ i ∈ R, X i k) - (0 : ℤ) : Fp).valMinAbs : ℤ) : Fq)) ∧ Near sc (#R + 1) x (∑ i ∈ R, e i) y := by
  choose y h1 h2 using fun k => lifts hP R.insertNone (fun i => i.elim ((x k : Fp) - ∑ i ∈ R, X i k) (X · k)) (fun i => i.elim 0 (e · k))
    (x k) (by rw [sum_insertNone]; simp)
  refine ⟨y, fun k => ?_, fun k => ?_⟩
  · rw [← h1 k, sum_insertNone, add_comm]; rfl
  · have := h2 k
    simpa only [card_insertNone, sum_insertNone, Option.elim, zero_add, Finset.sum_apply] using this

variable (hG : G.Ok) (W : Well w g s ds) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) {S key K} (ht : a.transcript.task = .batch S key K)
include hG W hc hκ ht
omit ht in
theorem mate_of {j} (hj : j ∈ a.transcript.task.parties \ G.corrupt) : ∃ (b : PrepRun G) (cb : ℕ), w.peerRun a.transcript j = some b ∧ w.runs[cb]? = some b ∧ b.party = j ∧ b.transcript.task = a.transcript.task ∧
    b.transcript.sid = a.transcript.sid ∧ b.log.length = a.transcript.past.length := by
  obtain ⟨b, hb, -, len, -⟩ := passed G _ w hG (planned G hG) W.sane a (List.mem_of_getElem? hc) κ hκ j
    (sdiff_subset_sdiff subset_union_left (Subset.refl _) hj)
  obtain ⟨m1, m2, m3, m4⟩ := mate_spec hb
  obtain ⟨cb, h⟩ := List.getElem?_of_mem m1
  exact ⟨b, cb, hb, h, m2, Transcript.t_of_rid m3 m4, m4, len⟩
omit ht in
theorem raw_eq {no : ℕ} {D : Due G} (hD : ds[no]? = some D) (len : a.transcript.past.length = D.base.past.length + 1) (up : a.transcript.upto D.base.past.length = D.base)
    {j} (hj : j ∈ a.transcript.task.holders \ G.corrupt) : D.raw j (.nonce τ) = κ.out j (w.holds a.transcript j) (.nonce τ) := by
  have P := Up.owes_get W.owes hD
  have bt : D.base.task = a.transcript.task := by rw [← up]; rfl
  have hj' : j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt := sdiff_subset_sdiff ((Task.holders_subset _).trans subset_union_left) (Subset.refl _) hj
  obtain ⟨b, hb, -, l, u, κ', -, raw, f⟩ := P.seats j (bt ▸ hj')
  obtain ⟨b', hb', -, -, -, f'⟩ := passed G _ w hG (planned G hG) W.sane a (List.mem_of_getElem? hc) κ hκ j hj'
  have m : w.peerRun D.base j = w.peerRun a.transcript j := Up.mate_of_rid w (by rw [← up, Transcript.rid_upto _ P.long.1]) j
  obtain rfl : b = b' := Option.some.inj ((m ▸ hb : w.peerRun a.transcript j = some b).symm.trans hb')
  obtain ⟨cb, h⟩ := List.getElem?_of_mem (mate_spec hb').1
  obtain ⟨-, k, fl⟩ := log_flight W.sane.toTidy h (n := D.base.past.length) (List.getElem?_eq_getElem (by simp; omega))
  have e1 := f {} 0 k _ (u ▸ fl)
  have e2 := f' {} 0 k _ (by rw [len, Nat.add_sub_cancel]; exact fl)
  have kp := mem_union_left a.transcript.task.receivers (mem_sdiff.1 hj).1
  rw [if_pos (bt ▸ kp)] at e1; rw [if_pos kp] at e2
  cases e1.symm.trans e2
  rw [← raw, World.holds, Option.mem_def.1 hb', Pi.add_apply, Pi.single_eq_of_ne (show Output.nonce τ ≠ .pad from nofun), add_zero]; rfl
theorem keys_swap {i j} (hi : i ∈ a.transcript.task.parties \ G.corrupt) (hj : j ∈ a.transcript.task.parties \ G.corrupt) :
    (w.holds a.transcript i).streams j = ((w.holds a.transcript j).streams i).swap := by
  have one {i j} (hi : i ∈ a.transcript.task.parties \ G.corrupt) (hj : j ∈ a.transcript.task.parties \ G.corrupt) : (w.holds a.transcript i).streams j =
      ((a.transcript.sid.bind (w.tables.lookup ·)).getD 0 i j, (a.transcript.sid.bind (w.tables.lookup ·)).getD 0 j i) := by
    obtain ⟨b, cb, hb, h, rfl, bt, rid, -⟩ := mate_of hG W hc hκ hi
    have nm : b.own.1.named j = none := by_contra fun n => by
      have := (W.sane.runs cb b h).early.2.2.2 j (mem_sdiff.1 hj).2 n
      rw [bt, ht] at this; simp [Task.receivers] at this
    simp only [World.holds, hb, Option.elim, World.own, nm, Option.getD_none, if_neg (mem_sdiff.1 hj).2, rid]
  rw [one hi hj, one hj hi]; rfl
theorem field_sent {i} (hi : i ∈ a.transcript.task.parties \ G.corrupt) (n : ℕ) :
    ((w.peerRun a.transcript i).elim 0 fun b => b.log.reverse[2]?.elim 0 fun y => (y.2.toCoordinator n).2) = (a.transcript.task.plan.roundingMessage a.transcript.task i (w.holds a.transcript i) n).2 := by
  obtain ⟨b, cb, hb, h, rfl, bt, rid, len⟩ := mate_of hG W hc hκ hi
  have long := (Glob.kept_spec W.sane.toTidy (List.mem_of_getElem? hc) (by rw [hκ]; rfl)).2
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[2]? = some y := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  have e := W.sane.seen b (List.mem_of_getElem? h) y (List.mem_reverse.1 (List.mem_of_getElem? hy))
  simp only [hb, hy, Option.elim, World.holds, e]
  by_cases h0 : b.transcript.task.slots = 0
  · obtain ⟨σ, hσ, e'⟩ := fine_stage W.sane.toTidy h h0 hy
    have two := (log_flight W.sane.toTidy h hy).1
    obtain ⟨r₁, r₂, e2⟩ : ∃ r₁ r₂, (b.transcript.upto 2).gots = [r₁, r₂] := List.length_eq_two.1 (by rw [Transcript.length_gots, Transcript.length_upto two])
    rw [e2] at hσ
    simp only [Plan.stage, if_pos (show b.transcript.task.receivers = ∅ by rw [bt, ht]; rfl), Plan.engineStage, Option.some.injEq, Sum.inl.injEq] at hσ
    subst hσ
    rw [e', ← bt]; rfl
  · rw [(fine_sent hG W.sane.toTidy h h0 hy).2.2, ← bt]; rfl
omit W hκ in
theorem cx_fits {l : Bool} (Gl : Glob g (w, s, l)) (hl : l = false) (hk : a.result.isSome) : ∃ cc, ∀ j ∈ a.transcript.task.holders \ G.corrupt,
    cut (2816 * a.transcript.task.candidates, 2816 * a.transcript.task.candidates) (a.transcript.task.plan.nonceMask a.transcript.task j (w.holds a.transcript j)) = curve a.transcript.task.f cc (G.point j) := by
  have ha := List.mem_of_getElem? hc
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨cc, h⟩ := Gl.firm hl a ha hk (by rw [ht]; rfl) h0
    refine ⟨fun m => cutL (2816 * a.transcript.task.candidates, 2816 * a.transcript.task.candidates) (cc m), fun j hj => ?_⟩
    rw [← map_curve, Plan.cx_plain h0, ← h j (Task.holders_plain h0 ▸ hj)]; rfl
  · obtain ⟨cc, h⟩ := Gl.packed hl a ha hk h0
    have hS := sizes G _ ⟨hG, (Gl.sane.runs c a hc).task.1, h0⟩
    refine ⟨fun m => cut (2816 * a.transcript.task.candidates, 2816 * a.transcript.task.candidates) fun n => ((cc m (Redraw.cxAt a.transcript.task n)).1, (cc m n).2), fun j hj => ?_⟩
    funext n
    by_cases lt : n < 2816 * a.transcript.task.candidates
    · have l1 := (Redraw.cx_lt hS lt).2
      have l2 := Redraw.count_le_place (t := a.transcript.task) true (show 3 ≤ 11 by omega)
      have l3 : rest a.transcript.task true ≤ (count a.transcript.task true).1 := by simp only [count, if_true]; omega
      have l4 : n < (count a.transcript.task true).2 - 16 := by simp only [count, if_true]; omega
      have e1 := congrArg Prod.fst (congrFun (h j hj) (Redraw.cxAt a.transcript.task n))
      have e2 := congrArg Prod.snd (congrFun (h j hj) n)
      simp only [cut, if_pos (show Redraw.cxAt a.transcript.task n < place a.transcript.task true 11 by omega), if_pos l4, curve_fst, curve_snd] at e1 e2
      refine Prod.ext ?_ ?_
      · simp only [cut, if_pos lt, curve_fst, ← e1, Plan.cx_packed h0]; rfl
      · simp only [cut, if_pos lt, curve_snd, ← e2, Plan.cx_packed h0]; rfl
    · exact Prod.ext (by simp [cut, lt, curve_fst]) (by simp [cut, lt, curve_snd])
omit hc hκ ht in
theorem lifts_of {v : Phase G} {E A p σ ok D'} {l : Bool} (T : Tied w ds v E D') (Gl : Glob g (w, s, l)) (hl : l = false)
    (N : ∀ D ∈ ds, Drawn D) (H : v.Ready (w, s) A a) (mem : v.τ ∈ v.attempts) : v.Lifts (w, s) A a E p σ ok := by
  unfold Phase.Lifts
  intro t shown r honest
  obtain ⟨D, κ, hD, hκ, told, told', len, up⟩ := held_due hG W H
  obtain rfl : D = D' := Option.some.inj (hD.symm.trans T.due)
  obtain ⟨aft, S', K', hv⟩ := H.task
  obtain ⟨c, hc⟩ := List.getElem?_of_mem H.passed.1
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, a.transcript.task = .batch S key K := by
    rw [aft] at hv
    rcases e : a.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · rw [e] at hv; cases hv
    · exact ⟨_, _, _, rfl⟩
    · rw [e] at hv; cases hv
  have ok := (W.sane.runs c a hc).task.1
  have hn : t.receivers = ∅ := by simp only [t, ht]; rfl
  have hC : (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) := by rw [Up.crowds_get, hD]; rfl
  have ct : D.base.afterCommit.task = v.d.task := by rw [Transcript.after_t, ← up, aft]; rfl
  have ok' : v.d.task.Ok := ct ▸ W.tidy.ok hC
  have old : v.d.task.parties = t.holders := by rw [aft, Task.after_old]
  have ff : v.d.task.f = t.f := by rw [aft]; exact Task.after_f _
  have un := T.under; have at3 := T.three; have tries := T.tries
  have ts : v.attempts = (Up.crowdOf w v.no D).ts v.d := ts_eq un at3
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ((tries ⟨by show D.base.afterCommit.task matches .batch ..; rw [ct, hv], at3.ge⟩).2.2 _ (ts ▸ mem))
  have hxκ : κ.revealed v.τ = some x := by rw [told', ← told]; exact hx
  have raw (j) (hj : j ∈ v.d.task.parties \ G.corrupt) : E j (.nonce v.τ) = D.raw j (.nonce v.τ) := by
    have z : (w.committed[v.no]?.elim 0 (·.2 j) : OutputShares) = 0 := by
      cases h : w.committed[v.no]? with
      | none => rfl
      | some y => exact congrFun (Gl.zero y (List.mem_of_getElem? h)) j
    rw [T.own j hj (.nonce v.τ) nofun nofun]
    show fill D.base.afterCommit.task j _ (D.raw j + w.committed[v.no]?.elim 0 (·.2 j)) _ = _
    rw [ct, hv, z, add_zero]; simp only [fill]; exact Function.update_of_ne (show Output.nonce v.τ ≠ .key from nofun) ..
  obtain ⟨β, i, hβ⟩ := N D (List.mem_of_getElem? hD) v.τ (by rw [show D.told v.τ = some x from hx]; rfl)
  have hx' (k) (hk : k < 2816) : v.x E k = flat (modP (Proof.slice β.nonce i)) k := by
    rw [← hβ k hk, Phase.x, ct, total_congr raw]
  obtain ⟨cc, fit⟩ := cx_fits hG hc ht Gl hl (by rw [hκ]; rfl)
  have pos : 0 < t.attempts := by have := ok.2.2.2; simp only [t, ht] at this ⊢; show 0 < K.attempts; omega
  have lt (k) (hk : k < 2816) : 2816 * roundingPair a.transcript v.τ + k < 2816 * t.candidates := by
    have := live_lt_cands t (a.transcript.reply 3) pos v.τ; simp only [roundingPair]; nlinarith
  have kp {i} (hi : i ∈ t.rounders) : i ∈ t.holders \ G.corrupt := mem_sdiff.2 ⟨Find.rounders_holders hG ok hn hi, disjoint_left.1 honest hi⟩
  have od {i} (hi : i ∈ t.rounders) : i ∈ t.parties \ G.corrupt := sdiff_subset_sdiff (Task.holders_subset _) (Subset.refl _) (kp hi)
  have swap : ∀ i ∈ t.rounders, ∀ j ∈ t.rounders, i ≠ j → (w.holds a.transcript i).streams j = ((w.holds a.transcript j).streams i).swap :=
    fun i hi j hj _ => keys_swap hG W hc hκ ht (od hi) (od hj)
  have at' (k) (hk : k < 2816) (j) (hj : j ∈ v.d.task.parties \ G.corrupt) : ∃ δ : Fp, E j (.nonce v.τ) k =
      curve v.d.task.f cc (G.point j) (2816 * roundingPair a.transcript v.τ + k) + (δ, 0) ∧ (t.slots = 0 → δ = x k) ∧ (t.slots ≠ 0 → δ = ((w.holds a.transcript j).received true j
        (place t true 6 + (t.slots * (polysPerUnit t * (11 * v.τ + k / 256) + k % 256 % polysPerUnit t) + k % 256 / polysPerUnit t))).1) := by
    obtain ⟨δ, h1, h2, h3⟩ := nx_form hG W.sane hc hκ ht hxκ hk
    refine ⟨δ j (w.holds a.transcript j), ?_, fun h => h2 h _ _, fun h => h3 h j (aft ▸ (mem_sdiff.1 hj).1) _⟩
    rw [raw j hj, raw_eq hG W hc hκ hD len up (old ▸ hj), h1, ff, ← fit j (old ▸ hj)]
    simp only [cut, if_pos (show _ < 2816 * a.transcript.task.candidates from lt k hk)]
  have msk (k) : mask w a.transcript v.τ k = ∑ i ∈ t.rounders, t.plan.additiveShare t i (w.holds a.transcript i) (2816 * roundingPair a.transcript v.τ + k) :=
    sum_congr rfl fun i hi => by obtain ⟨b, -, hb, -⟩ := mate_of hG W hc hκ (od hi); simp only [World.holds, hb, Option.elim]; rfl
  refine ⟨fun k hk => ?_, fun pub => ?_⟩
  · split_ifs with h0
    · have e := tot_fst hG ok' (by rw [hv]; rfl) (E := E) (y := .nonce v.τ) (k := k) (x := x k) (c := cc) (n := 2816 * roundingPair a.transcript v.τ + k) fun j hj => by
        obtain ⟨δ, h1, h2, -⟩ := at' k hk j hj; rw [h1, ← h2 h0]; rfl
      simp only [shown, Phase.x, e, msk, ← told', hxκ, Option.getD_some]
      rw [sum_share hG ok hn (fun i hi => fit i (kp hi)) swap (lt k hk)]; ring
    · let H (j : Party G) : OutputShares := fun _ => (w.peerRun a.transcript j).elim 0 (·.own.1.received true j)
      let e := place t true 6 + (t.slots * (polysPerUnit t * (11 * v.τ + k / 256) + k % 256 % polysPerUnit t) + k % 256 / polysPerUnit t)
      have nw : v.d.task.receivers = ∅ := by rw [hv]; rfl
      have z := tot_fst hG ok' (by rw [hv]; rfl) (E := fun j _ _ => ((E j (.nonce v.τ) k).1 - (H j .keyMask e).1, 0)) (y := .keyMask) (k := 0) (x := 0) (c := cc)
        (n := 2816 * roundingPair a.transcript v.τ + k) fun j hj => by
          obtain ⟨δ, h1, -, h3⟩ := at' k hk j hj
          obtain ⟨b, -, hb, -⟩ := mate_of hG W hc hκ (sdiff_subset_sdiff (Task.holders_subset _) (Subset.refl _) (old ▸ hj))
          simp only [h1, h3 h0, H, World.holds, hb, Option.elim, Prod.fst_add, add_zero]; exact add_sub_cancel_right ..
      have u := (total_fst hG ok' nw H .keyMask e).1
      rw [(total_fst hG ok' nw _ _ _).1] at z
      simp only [mul_sub, sum_sub_distrib, ← u, add_zero] at z
      simp only [shown, Phase.x, msk]
      rw [sum_share hG ok hn (fun i hi => fit i (kp hi)) swap (lt k hk), (total_fst hG ok' nw E _ _).1, ← z, handed, ← aft, ← ff]
      exact sub_sub_cancel ..
  have dth : dithers w a.transcript v.τ = ∑ i ∈ t.rounders, (w.holds a.transcript i).dither (roundingPair a.transcript v.τ) :=
    sum_congr rfl fun i hi => by obtain ⟨b, -, hb, -⟩ := mate_of hG W hc hκ (od hi); simp only [World.holds, hb, Option.elim]; rfl
  have sum (k) (hk : k < 2816) : (secretOf v.d.task.parties v.d.task.f E (.nonce v.τ) k).2 + roundedSum w a.transcript v.τ k =
      ∑ i ∈ t.rounders, ((flat (t.plan.roundedShare t i (w.holds a.transcript i) (roundingPair a.transcript v.τ)) k : ℤ) : Fq) := by
    rw [tot_snd hG ok' (by rw [hv]; rfl) (c := cc) (n := 2816 * roundingPair a.transcript v.τ + k) fun j hj => by
      obtain ⟨δ, h1, -⟩ := at' k hk j hj; rw [h1]; exact add_zero _, roundedSum,
      sum_congr rfl fun i hi => field_sent hG W hc hκ ht (od hi) _, sum_field hG ok hn (fun i hi => fit i (kp hi)) swap (lt k hk) (lt k hk),
      show (2816 * roundingPair a.transcript v.τ + k) / 2816 = roundingPair a.transcript v.τ by omega, show (2816 * roundingPair a.transcript v.τ + k) % 2816 = k by omega]
    ring
  have f1 {α : Type} [Zero α] (u : Both α) (k : Fin (5 * 256)) : flat u k = u.1 k := by rw [flat, if_pos k.2, nth_fin]
  have f2 {α : Type} [Zero α] (u : Both α) (k : Fin (6 * 256)) : flat u (1280 + k) = u.2 k := by
    rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]
  obtain ⟨y₁, a1, b1⟩ := part_lift (row_eq t).1 t.rounders (fun i (k : Fin (5 * 256)) => t.plan.additiveShare t i (w.holds a.transcript i) (2816 * roundingPair a.transcript v.τ + k))
    (fun i => ((w.holds a.transcript i).dither (roundingPair a.transcript v.τ)).1) (Proof.slice β.nonce i).1
  obtain ⟨y₂, a2, b2⟩ := part_lift (row_eq t).2 t.rounders
    (fun i (k : Fin (6 * 256)) => t.plan.additiveShare t i (w.holds a.transcript i) (2816 * roundingPair a.transcript v.τ + (1280 + k)))
    (fun i => ((w.holds a.transcript i).dither (roundingPair a.transcript v.τ)).2) (Proof.slice β.nonce i).2
  have x1 (k : Fin (5 * 256)) : v.x E k = ((Proof.slice β.nonce i).1 k : ℤ) := by rw [hx' k (by have := k.2; omega), f1]; rfl
  have x2 (k : Fin (6 * 256)) : v.x E (1280 + k) = ((Proof.slice β.nonce i).2 k : ℤ) := by rw [hx' _ (by have := k.2; omega), f2]; rfl
  refine ⟨β, i, (y₁, y₂), Prod.ext (funext x1) (funext x2), Prod.ext (funext fun k => ?_) (funext fun k => ?_),
    by rw [dth, Prod.fst_sum]; exact b1, by rw [dth, Prod.snd_sum]; exact b2⟩
  · have := sum k (by have := k.2; omega)
    simp only [f1] at this
    show (secretOf _ _ E _ k).2 + v.pub.1 k = (y₁ k : Fq)
    rw [pub, a1 k, ← x1, ← msk]
    show _ + (roundedSum w a.transcript v.τ k + _) = _
    rw [← add_assoc, this]; rfl
  · have := sum (1280 + k) (by have := k.2; omega)
    simp only [f2] at this
    show (secretOf _ _ E _ (1280 + k)).2 + v.pub.2 k = (y₂ k : Fq)
    rw [pub, a2 k, ← x2, ← msk]
    show _ + (roundedSum w a.transcript v.τ (1280 + k) + _) = _
    rw [← add_assoc, this]; rfl
end MoulinHelped.Correct
