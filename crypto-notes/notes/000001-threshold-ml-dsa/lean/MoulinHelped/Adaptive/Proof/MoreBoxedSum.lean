import MoulinHelped.Adaptive.Proof.MoreTurn
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
/-! # What the message and the mask of a round read -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}

/-- A vector with m values for each attempt of L. -/
def perAttempt (L : List ℕ) (m : ℕ × ℕ) (x : ℕ → Vals) : Vals :=
  cut (m.1 * L.length, m.2 * L.length) fun k => (byAttempt L m.1 (fun τ g => (x τ g).1) k, byAttempt L m.2 (fun τ g => (x τ g).2) k)
theorem Round.cases (r : Round C d) : C.at d = 3 ∨ C.at d = 4 ∨ C.at d = 5 ∨ C.at d = 6 := by
  have := r.short.1.2; have := r.most; omega
theorem Round.mat (r : Round C d) : (poolAt g C d).A = mat g C.t := by
  have := r.short.1.1
  unfold poolAt More.mat keyOf
  generalize C.t = t at this
  cases t <;> first | rfl | cases this
theorem Round.request (r : Round C d) : d.past.getD (C.at d - 3) {} = C.rep d 3 := by
  let _ : Bad := ⟨fun _ => False⟩
  have := r.under.length
  have := r.short.1.2
  simp only [Crowd.rep, Transcript.reply, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega)]; congr 2; omega
theorem sumOf_three (h : C.at d = 3) (o : OutputShares) : sumOf g C d o = perAttempt (C.ts d) (0, 1536) (fieldW (poolAt g C d).A o) := by
  unfold sumOf; rw [h]; rfl
theorem sumOf_four (h : C.at d = 4) (o : OutputShares) : sumOf g C d o = perAttempt (liveAt g C d) (1, 8)
    (fieldGv C.t (poolAt g C d).maskedKey (chal g C d) (C.ts d) (C.rep d 4).sum o) := by
  unfold sumOf; rw [h]; rfl
theorem sumOf_five (h : C.at d = 5) (o : OutputShares) : sumOf g C d o = perAttempt (liveAt g C d) (4, 8 * #C.t.signers)
    (fieldAcc C.t (chal g C d) (liveAt g C d) (C.rep d 5).sum o) := by
  unfold sumOf; rw [h]; rfl
theorem sumOf_six (h : C.at d = 6) (o : OutputShares) : sumOf g C d o = perAttempt (liveAt g C d) (1280, 0)
    (fieldShut C.t (chal g C d) (liveAt g C d) (C.rep d 6).sum o) := by
  unfold sumOf; rw [h]; rfl
theorem stepOf_three (h : C.at d = 3) : stepOf g C d = .w (poolAt g C d).A ((poolAt g C d).on (C.ts d)) := by
  unfold stepOf; rw [h]; rfl
theorem stepOf_four (h : C.at d = 4) : stepOf g C d = .testValue (chal g C d) := by
  unfold stepOf; rw [h]; rfl
theorem stepOf_five (h : C.at d = 5) : stepOf g C d = .accept (gvOf (liveAt g C d) (C.rep d 5).sum) := by
  unfold stepOf; rw [h]; rfl
theorem stepOf_six (h : C.at d = 6) : stepOf g C d = .release (gvOf (liveAt g C d) (C.rep d 5).sum) := by
  unfold stepOf; rw [h]; rfl
theorem perAttempt_congr {L : List ℕ} {m : ℕ × ℕ} {x x' : ℕ → Vals} (h : ∀ k ∈ L, x' k = x k) : perAttempt L m x' = perAttempt L m x := by
  have one {V : Type} [Zero V] {a : ℕ} {f f' : ℕ → ℕ → V} (h : ∀ k ∈ L, f' k = f k) : byAttempt L a f' = byAttempt L a f := by
    funext k
    unfold byAttempt
    rcases e : L[k / a]? with _ | b
    · rfl
    · simp only [Option.elim, h b (List.mem_of_getElem? e)]
  unfold perAttempt
  rw [one (f' := fun k g => (x' k g).1) (f := fun k g => (x k g).1) fun k hk => by rw [h k hk],
    one (f' := fun k g => (x' k g).2) (f := fun k g => (x k g).2) fun k hk => by rw [h k hk]]
theorem live_sub {k : ℕ} (h : k ∈ liveAt g C d) : k ∈ C.ts d := (List.mem_filter.1 h).1
theorem sumOf_add (r : Round C d) (h : Hidden (mat g C.t) (rank C d) e) (o : OutputShares) : sumOf g C d (o + e) = sumOf g C d o := by
  have flat {x : Output} (h1 : ∀ k, x ≠ .nonce k) (h2 : ∀ k, x ≠ .noise k) : (o + e) x = o x := by rw [Pi.add_apply, h.other x h1 h2, add_zero]
  have keys : (o + e) .macKeys = o .macKeys := flat nofun nofun
  have part : (o + e) .part = o .part := flat nofun nofun
  have key : (o + e) .key = o .key := flat nofun nofun
  have dep (k) : depositOf C.t k (o + e) = depositOf C.t k o := by unfold depositOf; rw [part]
  have kof (k) : macOf C.t k (o + e) = macOf C.t k o := by unfold macOf; rw [keys]
  have times (k x) : macTimes C.t k (o + e) x = macTimes C.t k o x := by unfold macTimes; rw [kof]
  have lv {k} (hk : k ∈ C.ts d) : rank C d k = min 3 (C.at d - 2) := if_pos hk
  rcases r.cases with a | a | a | a
  · rw [sumOf_three a, sumOf_three a]
    refine perAttempt_congr fun k hk => ?_
    have := image_add (mat g C.t) (fun m => (o (.nonce k) m).2) fun m => (e (.nonce k) m).2
    rw [(h.nonce k).2.1 (by rw [lv hk, a]; omega), add_zero] at this
    unfold fieldW imaged
    rw [r.mat, ← this]; rfl
  · rw [sumOf_four a, sumOf_four a]
    refine perAttempt_congr fun k hk => ?_
    have test (v c) : testShare C.t v c k (o + e) = testShare C.t v c k o := by
      simp only [testShare, key, flat (x := .cross k) nofun nofun]
      simp only [Pi.add_apply, Prod.fst_add, (h.nonce k).1, (h.noise k).1 (by rw [lv (live_sub hk), a]; omega), add_zero]
    simp only [fieldGv, dep, kof, keys, test]
  · rw [sumOf_five a, sumOf_five a]
    refine perAttempt_congr fun k _ => ?_
    simp only [fieldAcc, testGap, dep, kof, times, keys, part]
  · rw [sumOf_six a, sumOf_six a]
    refine perAttempt_congr fun k hk => ?_
    have nonce : (o + e) (.nonce k) = o (.nonce k) := by rw [Pi.add_apply, (h.nonce k).2.2 (by rw [lv (live_sub hk), a]; omega), add_zero]
    simp only [fieldShut, MoulinHelped.Adaptive.lifted, dep, times, nonce, key]
theorem mask_add (r : Round C d) (h : Hidden (mat g C.t) (rank C d) e) (o : OutputShares) (n : Notes G) :
    n.mask d (o + e) (stepOf g C d) = n.mask d o (stepOf g C d) := by
  rcases r.cases with a | a | a | a
  · rw [stepOf_three a]; rfl
  · rw [stepOf_four a]; rfl
  · rw [stepOf_five a]; rfl
  rw [stepOf_six a]
  simp only [Notes.mask]
  generalize hL : List.filter _ (d.past.getD 3 {}).request.1 = L
  funext k
  simp only [cut]
  by_cases hk : k < 1280 * L.length
  swap
  · simp only [if_neg hk, Nat.not_lt_zero, if_false]
  have mem : L.getD (k / 1280) 0 ∈ L := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have live : L.getD (k / 1280) 0 ∈ liveAt g C d := by
    generalize L.getD (k / 1280) 0 = b at mem
    rw [← hL] at mem
    have := of_decide_eq_true (List.mem_filter.1 mem).2
    by_contra no
    exact this (by rw [gvOf, List.idxOf?_eq_none_iff.2 no]; rfl)
  have noise : (o + e) (.noise (L.getD (k / 1280) 0)) = o (.noise (L.getD (k / 1280) 0)) := by
    rw [Pi.add_apply, (h.noise _).2 (by rw [rank, if_pos (live_sub live), a]; omega), add_zero]
  simp only [noise]
theorem sum_blind (r : Round C d) (h : Hidden (mat g C.t) (rank C d) e) (i : Party G) (o : OutputShares) (n : Notes G) :
    sumOf g C d (additiveShares C.t i (o + e)) = sumOf g C d (additiveShares C.t i o) ∧
    sumOf g C d (update (o + e) .part 0) = sumOf g C d (update o .part 0) ∧ n.mask d (o + e) (stepOf g C d) = n.mask d o (stepOf g C d) := by
  have part : e .part = 0 := h.other _ nofun nofun
  refine ⟨?_, ?_, mask_add r h o n⟩
  · rw [← sumOf_add r (h.smul (weightIn C.t.signers i)) (additiveShares C.t i o)]
    congr 1
    funext x
    simp only [additiveShares, Pi.add_apply, Pi.smul_apply]
    split_ifs with q
    · rw [q, part, smul_zero]
    · rw [smul_add]
  · rw [← sumOf_add r h (update o .part 0)]
    congr 1
    funext x
    by_cases q : x = .part
    · rw [q, Pi.add_apply, update_self, update_self, part, add_zero]
    · rw [Pi.add_apply, update_of_ne q, update_of_ne q, Pi.add_apply]
/-- No round reads a pad of the commit point. -/
theorem sumOf_pad (i : Party G) (o : OutputShares) (v : Vals) :
    sumOf g C d (additiveShares C.t i (o + Pi.single .pad v)) = sumOf g C d (additiveShares C.t i o) := by
  have e (x : Output) (h : x ≠ .pad) : additiveShares C.t i (o + Pi.single .pad v) x = additiveShares C.t i o x := by
    simp only [additiveShares, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  generalize additiveShares C.t i (o + Pi.single .pad v) = a, additiveShares C.t i o = b at e
  have keys := e .macKeys nofun
  have part := e .part nofun
  have key := e .key nofun
  have nonce (k) := e (.nonce k) nofun
  have noise (k) := e (.noise k) nofun
  have cross (k) := e (.cross k) nofun
  unfold sumOf
  dsimp only
  split <;> simp only [briefSent, fieldW, fieldGv, fieldAcc, fieldShut, imaged, testShare, testGap, MoulinHelped.Adaptive.lifted, depositOf, macTimes, macOf,
    keys, part, key, nonce, noise, cross]
theorem cut_wide {m : ℕ × ℕ} (h : m.1 ≤ 2 ^ 21 ∧ m.2 ≤ 2 ^ 21) (v : Vals) : cut (2 ^ 21, 2 ^ 21) (cut m v) = cut m v := by
  rw [cut_cut, min_eq_right h.1, min_eq_right h.2]
theorem Round.few (ro : Roster w) (hC : C ∈ crowds w) (r : Round C d) : (C.ts d).length ≤ 32 := by
  obtain ⟨no, hno⟩ := List.getElem?_of_mem hC
  have low := (ro.one no C hno).2.2.2.2.2
  have nd : (C.ts d).Nodup := r.tries.2.1.imp fun h => h.ne
  rw [← List.toFinset_card_of_nodup nd, ← card_range 32]
  exact card_le_card fun k hk => mem_range.2 (low k (r.tries.2.2 k (List.mem_toFinset.1 hk)))
theorem sum_short (fit : G.Fit) (ro : Roster w) (hC : C ∈ crowds w) (r : Round C d) (o : OutputShares) (n : Notes G) :
    cut (2 ^ 21, 2 ^ 21) (sumOf g C d o) = sumOf g C d o ∧ cut (2 ^ 21, 2 ^ 21) (n.mask d o (stepOf g C d)) = n.mask d o (stepOf g C d) := by
  let _ := Bad.of (G := G) ∅
  have few := r.few ro hC
  obtain ⟨no, hno⟩ := List.getElem?_of_mem hC
  have many : #C.t.signers ≤ 128 := Task.keepers_le fit (ro.one no C hno).2.1
  have live : (liveAt g C d).length ≤ 32 := (List.length_filter_le _ _).trans few
  have big (L : ℕ) (h : L ≤ 32) : 8 * #C.t.signers * L ≤ 2 ^ 21 := (Nat.mul_le_mul (Nat.mul_le_mul_left 8 many) h).trans (by norm_num)
  have len (k : ℕ) (h : C.at d - 3 = k) (p : ℕ → Bool) : ((d.past.getD k {}).request.1.filter p).length ≤ 32 := by
    rw [← h, r.request]; exact (List.length_filter_le _ _).trans few
  have small {m L : ℕ} (hm : m ≤ 1536) (h : L ≤ 32) : m * L ≤ 2 ^ 21 := (Nat.mul_le_mul hm h).trans (by norm_num)
  have task : d.task = C.t := r.under.t
  rcases r.cases with a | a | a | a
  · rw [sumOf_three a, stepOf_three a]
    exact ⟨cut_wide ⟨small (by decide) few, small (by decide) few⟩ _, (cutL _).map_zero⟩
  · rw [sumOf_four a, stepOf_four a]
    exact ⟨cut_wide ⟨small (by decide) live, small (by decide) live⟩ _, cut_wide ⟨Nat.zero_le _, small (by decide) (len 1 (by omega) _)⟩ _⟩
  · rw [sumOf_five a, stepOf_five a]
    refine ⟨cut_wide ⟨small (m := 4) (by decide) live, big _ live⟩ _, ?_⟩
    simp only [Notes.mask, task]
    exact cut_wide ⟨small (by decide) (len 2 (by omega) _), big _ (len 2 (by omega) _)⟩ _
  · rw [sumOf_six a, stepOf_six a]
    exact ⟨cut_wide ⟨small (by decide) live, small (by decide) live⟩ _, cut_wide ⟨small (by decide) (len 3 (by omega) _), Nat.zero_le _⟩ _⟩
theorem drop_pre (d : Transcript G) {k : ℕ} (h : k ≤ d.past.length) : Transcript.Pre ⟨d.task, d.past.drop k⟩ d :=
  ⟨by simp, by simp only [Transcript.upto, List.length_drop]; congr 2; omega⟩
/-- The mask of a round reads the sums of the rounds before it alone. -/
theorem mask_sums (r : Round C d) (masks : n'.masks d = n.masks d)
    (sums : ∀ k, 1 ≤ k → k + 3 ≤ C.at d → n'.sums ⟨d.task, d.past.drop k⟩ = n.sums ⟨d.task, d.past.drop k⟩) :
    n'.mask d σ (stepOf g C d) = n.mask d σ (stepOf g C d) := by
  rcases r.cases with a | a | a | a
  · rw [stepOf_three a]; rfl
  · rw [stepOf_four a]; simp only [Notes.mask, masks]
  · rw [stepOf_five a]; simp only [Notes.mask, masks, zero_add, Nat.reduceAdd, sums 1 le_rfl (by omega), sums 2 (by omega) a.ge]
  · rw [stepOf_six a]; simp only [Notes.mask, masks, zero_add, Nat.reduceAdd, sums 1 le_rfl (by omega), sums 2 (by omega) (by omega), sums 3 (by omega) a.ge]
theorem mask_congr (r : Round C d) (masks : n'.masks d = n.masks d) (sums : ∀ e : Transcript G, e.past.length < d.past.length → e.Pre d → n'.sums e = n.sums e) :
    n'.mask d σ (stepOf g C d) = n.mask d σ (stepOf g C d) := by
  let _ : Bad := ⟨fun _ => False⟩
  have := r.under.length
  exact mask_sums r masks fun k h1 h2 => sums _ (by simp only [List.length_drop]; omega) (drop_pre d (by omega))
end MoulinHelped.Adaptive.More
