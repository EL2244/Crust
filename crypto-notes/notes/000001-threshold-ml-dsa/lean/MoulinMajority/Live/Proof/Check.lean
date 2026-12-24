import MoulinMajority.Live.Hints.Fails
import MoulinMajority.Live.Proof.EntriesLift
import MoulinMajority.Live.Proof.NewPoints
/-! # The check of a batch

The check takes the least live attempt of a batch and the one message, forms the pick as the parties do, and says
whether the attempt fails. At the commit point of the batch it says yes with at most the chance δ that bounds the failure
of an attempt, plus the chance that the points or seeds of the pick are not new. -/
open Common Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.Live
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinMajority.FirstBatch
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

/-- The chance that a pick meets an old point or seed, at a table of at most Q points. -/
def oldPoints (Q : ℕ) : ℝ≥0∞ := .ofReal Chain.dithered * (Q * .ofReal Chain.eCell) + (16 * Q + 256) / 2 ^ 384
def Fit (δ : ℝ≥0∞) (A : Mat) (k : Pair) : Prop := Chain.Good .c32 A ∧ FailsAt δ A k
theorem mean_coord {α : Type} {n : ℕ} (p : PMF α) (i : Fin n) (F : α → ℝ≥0∞) : mean (each n fun _ => p) (fun x => F (x i)) = mean p F := by
  rw [mean_each_update _ i]; simp

theorem calls_hash (y : Bytes) : Law.Calls (fun _ => true) (hash y) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem ite_ind (P : Prop) [Decidable P] : (if decide P = true then (0 : ℝ≥0∞) else 1) = ind ¬ P := by by_cases h : P <;> simp [ind, h]
theorem size_add {T T' : Tab Ora.Ans} {Q n : ℕ} (h : T.size ≤ Q) (h' : T'.size ≤ T.size + n) : T'.size ≤ (Q + n : ℕ) :=
  h'.trans (by rw [Nat.cast_add]; exact add_le_add h le_rfl)
theorem past_step {δ : ℝ≥0∞} {π : Past G} (ok : π.Ok) {A : Mat} {k : Pair} (range : InRange k)
    (pass : Moulin.Proof.Passes Class.c32.row k) (fit : Fit δ A k) (rho : Shared.Games.Rho) (i : Fin 4) (pk : PK) (m : Bytes) {T : Tab Ora.Ans} {Q : ℕ} (hT : T.size ≤ Q) :
    mean (unif BlockDraw) (fun z => mean π.t.blurred fun e => let y := π.y (Moulin.Proof.slice (Block.nonce z.1) i) e
      lazy Ora.law (digest hash pk m >>= fun mu => pickOffset Class.c32.row hash A mu (digitsOf A y) >>= fun q =>
        pure (!decide (∃ p ∈ q, AcceptedAt k p.c i z ∧ Correct.Short A k y p (signatureOf rho A k y p)))) T true) ≤
      δ + oldPoints (Q + 2) := by
  let D : PMF (BlockDraw × Pair) := (unif BlockDraw).bind fun z => π.t.blurred.map (z, ·)
  let y (a : BlockDraw × Pair) := π.y (Moulin.Proof.slice (Block.nonce a.1.1) i) a.2
  have split (F : BlockDraw × Pair → ℝ≥0∞) : ∑' a, D a * F a = mean (unif BlockDraw) fun z => mean π.t.blurred fun e => F (z, e) := by
    show mean D F = _
    simp only [D, mean_bind, mean_map]
  have := good_step Class.c32.row D (digest hash pk m) A (fun a => digitsOf A (y a))
    (fun a q => decide (∃ p ∈ q, AcceptedAt k p.c i a.1 ∧ Correct.Short A k (y a) p (signatureOf rho A k (y a) p))) T
    δ (oldPoints (Q + 2)) (fun T' => T'.size ≤ (Q + 2 : ℕ))
    (fun u hu => size_add hT (size_calls Ora.law (Chain.calls_digest calls_hash pk m) T u hu))
    (by
      rw [split]
      refine le_trans (le_of_eq ?_) (fit.2 G π rho i ok range pass)
      refine mean_congr _ fun z _ => mean_congr _ fun e _ => mean_congr _ fun o _ => mean_congr _ fun o' _ => ?_
      exact ite_ind _)
    (fun mu T' hT' => by
      rw [split]
      refine mean_le _ fun z _ => ?_
      refine (mean_add ..).trans_le (add_le_add ?_ (mean_le _ fun e _ => ?_))
      · exact points_new fit.1 π ok.1 (Moulin.Proof.slice (Block.nonce z.1) i) Class.c32.row mu hT'
      · exact seeds_new Class.c32.row A mu (digitsOf A (y (z, e))) hT')
  rw [split] at this
  exact this

variable (δ : ℝ≥0∞) (m : Bytes)
def Entry.Proper (b : Entry G) (A : Mat) (τ : ℕ) (k : Pair) : Prop := Disjoint b.t.rounders G.corrupt ∧ Typical (b.rest τ) ∧
  InRange k ∧ Moulin.Proof.Passes Class.c32.row k ∧ Common.image A k = b.key.t ∧ Fit δ A k
def Entry.failsAt (b : Entry G) (A : Mat) : X Bool := match b.first.bind fun τ => (b.vals τ).map (τ, ·) with
  | some (τ, v) => if b.Proper δ A τ v.k then digest hash (b.key.pk A) m >>= fun mu => pickOffset Class.c32.row hash A mu (v.wt A) >>= fun q =>
      pure (!decide (∃ p ∈ q, v.Good Class.c32.row A b.key p)) else pure false
  | none => pure false
def Entry.fails (b : Entry G) : X Bool := call (Ora.a b.key.rho) >>= b.failsAt δ m
theorem calls_fails (b : Entry G) : Law.Calls (fun _ => true) (b.fails δ m) 35 := by
  refine calls_add (n := 1) (m := 34) ⟨le_rfl, fun _ => trivial⟩ fun A => ?_
  unfold Entry.failsAt
  split
  · split_ifs
    · exact calls_add (n := 2) (m := 32) (Chain.calls_digest calls_hash ..) fun _ =>
        calls_add (n := 32) (m := 0) (Chain.calls_steer calls_hash ..) fun _ => trivial
    · trivial
  · trivial

theorem task_facts (hG : G.Ok) {t : Task G} (ok : t.Ok) : t.row = Class.c32.row ∧ 1 ≤ t.f ∧ t.f ≤ 63 := by
  obtain ⟨j, hj⟩ := ok.2.1
  obtain ⟨mono, -, e | ⟨h3, le, cls⟩⟩ := hG.2 t.committee
  · exact absurd (ok.1 hj) (by rw [e]; exact notMem_empty _)
  have card : #(G.members t.committee) ≤ 128 := by
    have := card_le_card_of_injOn (s := G.members t.committee) (t := Icc 1 128) G.point (fun i _ => mem_coe.2 (mem_Icc.2 (hG.1 i))) mono.injOn
    simpa using this
  refine ⟨by rw [Task.row, cls], ?_, ?_⟩ <;> (rw [Task.f, Setup.f]; omega)

variable {δ m}
theorem failsAt_none {b : Entry G} (h : b.first = none) (A : Mat) : b.failsAt δ m A = pure false := by
  simp only [Entry.failsAt, h, Option.bind_none]
theorem failsAt_some {b : Entry G} {τ v} (h : b.first = some τ) (hv : b.vals τ = some v) (A : Mat) : b.failsAt δ m A =
    if b.Proper δ A τ v.k then digest hash (b.key.pk A) m >>= fun mu => pickOffset Class.c32.row hash A mu (v.wt A) >>= fun q =>
      pure (!decide (∃ p ∈ q, v.Good Class.c32.row A b.key p)) else pure false := by
  simp only [Entry.failsAt, h, hv, Option.bind_some, Option.map_some]
theorem good_iff {A : Mat} {key : KeyInfo} {k : Pair} (img : Common.image A k = key.t) (z : BlockDraw) (i : Fin 4) (y : Both Fq) (p : Pick) :
    Values.Good ⟨Moulin.Proof.slice (Block.nonce z.1) i, (z.2 i).1.gn + (z.2 i).2, (z.2 i).2.val / 2 ^ 37, k, y⟩ Class.c32.row A key p ↔
      AcceptedAt k p.c i z ∧ Correct.Short A k y p (signatureOf key.rho A k y p) := by
  have pk : key.pk A = ⟨key.rho, A, high (Common.image A k)⟩ := by rw [img]; rfl
  simp only [Values.Good, Values.sig, Values.gv, ← add_assoc, pk]
  rfl
section
variable {z : World G × State G × Bool} {w : World G} {a : PrepRun G} {κ : PrepResult G} {S key K}
theorem drawn_first (aim : OutputShares) : (drawnOf z w a κ aim).first = (List.range 32).find? fun τ => (κ.revealed τ).isSome := by
  simp only [Entry.first, drawnOf, Entry.of, Option.isSome_map]
theorem drawn_key (ht : a.transcript.task = .batch S key K) (aim : OutputShares) : (drawnOf z w a κ aim).key = key := by
  simp only [drawnOf, Entry.of, Entry.key, ht]
theorem drawn_proper (aim : OutputShares) (A τ k) : (drawnOf z w a κ aim).Proper δ A τ k ↔ (drawnOf z w a κ 0).Proper δ A τ k := Iff.rfl
theorem ideal_law (ht : a.transcript.task = .batch S key K) {h} (hh : (a.transcript.task.parties \ G.corrupt).min = some h) (F : OutputShares → ℝ≥0∞) :
    mean (w.idealOn Task.blurred a κ) F = mean (unif (Fin 2816 → Moulin.Fp)) fun n =>
      mean (each 8 fun _ => unif BlockDraw) fun β => mean (each 32 fun _ => a.transcript.task.blurred) fun e => F (aimL w a κ h n β e) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  subst ht
  simp only [World.idealOn, hh, mean_bind', mean_map', mean_pure']
  rfl
theorem lead_some (hG : G.Ok) {t : Task G} (ok : t.Ok) : ∃ h, (t.parties \ G.corrupt).min = some h := by
  obtain ⟨j, hj⟩ : (t.parties \ G.corrupt).Nonempty := by
    refine card_pos.1 ?_
    have h1 := le_card_sdiff (G.members t.committee ∩ G.corrupt) t.parties
    have h2 := (hG.2 t.committee).2.1
    have h3 := ok.2.2.1
    have h4 := (task_facts hG ok).2.1
    have h5 : t.parties \ (G.members t.committee ∩ G.corrupt) = t.parties \ G.corrupt := by
      ext j; simp only [mem_sdiff, mem_inter, not_and]
      exact and_congr_right fun hj => ⟨fun f => f (ok.1 hj), fun f _ => f⟩
    rw [h5] at h1
    rw [Task.f, Setup.f] at h4; rw [Setup.f] at h2
    omega
  exact min_of_mem hj
theorem failsAt_new (hG : G.Ok) {g : Oracles} (hz : Reached (g := g) z) (un : z.2.2 = false) {I}
    (P : z.1.Passing z.2.1.takes w a κ I) (lk : z.1.committed.lookup I = none) (ht : a.transcript.task = .batch S key K)
    (sound : w.Sound Task.plan a.transcript) (A : Mat) {T : Tab Ora.Ans} {Q : ℕ} (hT : T.size ≤ Q) :
    mean (w.idealOn Task.blurred a κ) (fun aim => lazy Ora.law ((drawnOf z w a κ aim).failsAt δ m A) T true) ≤
      δ + oldPoints (Q + 2) := by
  have sane := P.sane
  rw [lk, if_neg (by simp)] at sane
  obtain ⟨c, hc⟩ := List.getElem?_of_mem P.run.1
  have ok : a.transcript.task.Ok := ((sane 0).runs c a hc).task.1
  have zero : lazy Ora.law (pure false : X Bool) T true = 0 := by rw [lazy_pure, PMF.pure_apply, if_neg (by decide)]
  rcases hτ : (List.range 32).find? fun τ => (κ.revealed τ).isSome with _ | τ
  · exact mean_le _ fun aim _ => by rw [failsAt_none ((drawn_first aim).trans hτ), zero]; exact zero_le
  have ho : (κ.revealed τ).isSome := by simpa using List.find?_some hτ
  have lt : τ < 32 := List.mem_range.1 (List.mem_of_find?_eq_some hτ)
  obtain ⟨h, hh⟩ := lead_some hG ok
  rw [ideal_law ht hh]
  simp only [fun n β e => failsAt_some (δ := δ) (m := m) ((drawn_first (z := z) (aimL w a κ h n β e)).trans hτ) (drawn_vals ho z n β e) A,
    drawn_proper, drawn_key ht]
  generalize (centredP fun i => (keyTotal z.2.1 a.transcript.task i).1) = k
  by_cases pr : (drawnOf z w a κ 0).Proper δ A τ k
  swap
  · simp only [if_neg pr, zero, mean_const, zero_le]
  simp only [if_pos pr]
  obtain ⟨honest, typ, range, pass, img, fit⟩ := pr
  rw [drawn_key ht] at img
  let π : Past G := ⟨a.transcript.task, restQ w a κ h τ, restP w a κ h τ, w.otherDithers a.transcript h (Correct.roundingPair a.transcript τ), restOf w a.transcript τ⟩
  have facts := task_facts hG ok
  have πok : π.Ok := ⟨facts.1, facts.2.1, facts.2.2, (Find.rounders_facts hG ok (by rw [ht]; rfl)).2.1, rfl, rfl,
    fun β i e => lift_pass hG hz un P lk ht sound hh honest ho _ e, typ⟩
  refine mean_le _ fun n _ => le_trans (le_of_eq ?_) (past_step πok range pass fit key.rho (.ofNat 4 τ) (key.pk A) m hT)
  rw [← mean_coord (unif BlockDraw) (Fin.ofNat 8 (τ / 4))]
  refine mean_congr _ fun β _ => ?_
  rw [← mean_coord π.t.blurred (⟨τ, lt⟩ : Fin 32)]
  refine mean_congr _ fun e _ => ?_
  have nthe : nth e τ = e ⟨τ, lt⟩ := by simp [nth_eq, lt]
  simp only [nthe, nonceOf, good_iff img]
  rfl
end
theorem fails_new (hG : G.Ok) {z : World G × State G × Bool} {x : Move G} {T : Tab Ora.Ans} {Q : ℕ}
    (reach : Reach z T) (un : z.2.2 = false) (hT : T.size ≤ Q) {ξ} (hξ : some ξ ∈ (passes z x).support) :
    ∑' b, (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (drawnOf z ξ.1 ξ.2.1 ξ.2.2) b * lazy Ora.law (b.fails δ m) T true ≤
      δ + oldPoints (Q + 1 + 2) := by
  obtain ⟨w, a, κ⟩ := ξ
  obtain ⟨g, hg⟩ := exists_agrees Ora.law T
  have hz := reach g hg
  obtain ⟨I, P, lk, bt, sound⟩ := passes_facts hG hz un hξ
  dsimp only at P lk bt sound ⊢
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, a.transcript.task = .batch S key K := by
    rcases e : a.transcript.task with _ | ⟨S, key, K⟩ | _ <;> rw [e] at bt
    · cases bt
    · exact ⟨_, _, _, rfl⟩
    · cases bt
  show mean (PMF.map _ _) (fun b : Entry G => lazy Ora.law (b.fails δ m) T true) ≤ _
  rw [mean_map]
  have flip : mean (w.idealOn Task.blurred a κ) (fun aim => lazy Ora.law ((drawnOf z w a κ aim).fails δ m) T true) =
      mean (lazyT Ora.law (call (Ora.a key.rho) : X Mat) T) fun u => mean (w.idealOn Task.blurred a κ) fun aim =>
        lazy Ora.law ((drawnOf z w a κ aim).failsAt δ m u.1) u.2 true := by
    rw [mean_comm]
    refine mean_congr _ fun aim _ => ?_
    rw [Entry.fails, drawn_key ht, lazy_bind, PMF.bind_apply]; rfl
  rw [flip]
  exact mean_le _ fun u hu => failsAt_new hG hz un P lk ht sound u.1
    (size_add hT (size_calls Ora.law (p := (call (Ora.a key.rho) : X Mat)) (n := 1) ⟨le_rfl, fun _ => trivial⟩ T u hu))
end MoulinMajority.Live
