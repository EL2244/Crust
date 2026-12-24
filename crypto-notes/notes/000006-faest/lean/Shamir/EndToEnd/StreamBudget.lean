import Shamir.Spec.StreamBudget
import Shamir.EndToEnd.Quantum
import Rep3.EndToEnd.StreamBudget
/-! The theorems of Shamir/Spec/StreamBudget.lean. -/
namespace Faest.Shamir.E2E
open Prog hiding pure bind
open Rep3.E2E (sum_le_of_subset sum_priced squared slackAbsorbs absorb perm_le prob_nonneg')
open List (range finRange)

namespace Hybrid
variable {D : Scenario} {w : Nat → Nat} {α : Type}

abbrev cost (D : Scenario) (w : Nat → Nat) (L : List (Job D.G)) : Nat := (L.map fun job => w (D.length job)).sum

theorem askStreams_spends (job) : (D.askStreams job).Spends w (w (D.length job) * D.hiddenStreams) := by
  refine Spends.map ((spends_mapList fun _ => spends_ask (S := Rep3.E2E.Streams) (w := w) _).mono ?_) _
  simp [Scenario.hiddenStreams, List.countP_eq_length_filter]

theorem streams_spends (hD : D.Standard) {N} (X : Prog (Boxes D.G) α) {s L full} (h : InvOf D (cost D w · ≤ N) s L full)
    (few : FewOf (Starts D) (cost D w · ≤ N) X L) :
    (X.simulate D.givenStreams s).Spends (S := Rep3.E2E.Streams) w ((N - cost D w full) * D.hiddenStreams) := by
  induction X generalizing s L full with
  | pure => trivial
  | unif n k ih => exact fun i => ih i h (few i)
  | query m k ih =>
    obtain ⟨L', sub, len, st, few⟩ := few
    obtain ⟨p, all, quiet, e⟩ := record_eq (S := Rep3.E2E.Streams) D m (s m.job)
    have step := InvOf.step hD h sub len st
    simp only [simulate_query, Scenario.givenStreams, bind_eq, pure_eq, bind_assoc', pure_bind']
    rw [e, ← Nat.zero_add ((N - _) * _)]
    split <;> rename_i l <;> simp only [l, ite_true, ite_false] at step
    · rw [bind_assoc']
      refine (quiet _).spends.bind_on all fun J hJ => ?_
      rw [bind_assoc']
      refine ((askStreams_spends m.job).bind fun σ => ih _ (step { J with streams := some σ } hJ.1) (few _)).mono ?_
      have i := step J hJ.1
      have := Nat.le_trans (sum_le_of_subset _ i.nodup i.sub) i.len
      rw [← Nat.add_mul]
      refine Nat.mul_le_mul_right _ ?_
      simp only [cost, List.map_cons, List.sum_cons] at this ⊢; omega
    · exact (quiet _).spends.bind_on all fun J hJ => ih _ (step J hJ.1) (few _)

end Hybrid

theorem distinguisher_spends {D : Scenario} {w c₀ c} (hD : D.Standard) (h : D.Priced w c₀ c) (strong A) :
    (D.distinguisher strong A).Spends w ((c₀ + c * D.qp) * D.hiddenStreams) := by
  have ok : Hybrid.Allows D (Hybrid.cost D w · ≤ c₀ + c * D.qp) := fun l sz le => by
    simp only [Hybrid.cost, Hybrid.jobs, List.map_cons, List.sum_cons, List.map_map]
    exact Nat.add_le_add h.1 (sum_priced (fun x m => h.2 x.1 x.2 (sz x m)) le)
  exact (Hybrid.streams_spends hD _ (.start hD (ok [] nofun (Nat.zero_le _))) (Hybrid.fewOf_experiment D ok strong A)).map _

theorem streamBudget : StreamBudget := fun D _ _ _ strong hD h =>
  ⟨distinguisher_spends hD h strong, fun A => Rep3.E2E.QLift.shadow_spends.1
    (QLift.shadow_distinguisher D (A := A) strong ▸ distinguisher_spends hD h strong _)⟩

open Faest.Quantum.Lift (dequantise) in
theorem slackSuffices : SlackSuffices := fun D c₀ c strong hD inj h le => by
  refine ⟨fun A => slackAbsorbs _ _ inj (.inl ((distinguisher_spends hD h strong A).mono le)), fun A => ?_⟩
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun s => dequantise D.H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run s) (qinit A.d)
  simp only [Rep3.E2E.quantumAdvCtr, Rep3.E2E.quantumAdvPerm, QLift.distinguisher_eq D fun s => (hB s).1]
  exact absorb (qnorm_nonneg _) (prob_nonneg' _) (perm_le inj (.inl ((distinguisher_spends hD h strong B).mono le)))

/-! ## The number of streams -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def ones (n x : Nat) : Nat := (range n).countP x.testBit

theorem count_ones (n k) : (range (2 ^ n)).countP (ones n · = k) = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [ones, choose]
  | succ n ih =>
    have lo (x) (h : x ∈ range (2 ^ n)) : ones (n + 1) x = ones n x := by
      simp [ones, List.range_succ, Nat.testBit_lt_two_pow (List.mem_range.1 h)]
    have hi (x) (h : x ∈ range (2 ^ n)) : ones (n + 1) (2 ^ n + x) = ones n x + 1 := by
      have := List.mem_range.1 h
      simp only [ones, List.range_succ, List.countP_append, List.countP_singleton, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow this]
      exact congrArg (· + 1) (List.countP_congr fun i hi => by rw [Nat.testBit_two_pow_add_gt (List.mem_range.1 hi)])
    rw [Nat.pow_succ, Nat.mul_two, List.range_add, List.countP_append, List.countP_map,
      List.countP_congr (q := (ones n · = k)) fun x h => by simp [lo x h],
      List.countP_congr (p := _ ∘ _) (q := (ones n · + 1 = k)) fun x h => by simp [hi x h], ih]
    cases k with
    | zero => cases n <;> simp [choose]
    | succ k => simp only [Nat.add_right_cancel_iff, ih, choose]; omega

theorem quorums_length {n} (G : Committee n) : G.quorums.length = choose n (n - G.scheme.d) := by
  rw [Committee.quorums, ← List.countP_eq_length_filter, List.countP_map, ← count_ones]
  refine List.countP_congr fun x _ => ?_
  have : (setOf (BitVec.ofNat n x)).size = ones n x := by
    rw [Members.size, ones, ← show (finRange n).map Fin.val = range n from List.ext_getElem (by simp) (by simp), List.countP_map]
    exact List.countP_congr fun i _ => by simp only [setOf, BitVec.getLsbD_ofNat, i.isLt, decide_true, Bool.true_and, Function.comp]
  simp [this]

/-- Row n of Pascal's triangle. -/
def row : Nat → List Nat | 0 => [1] | n + 1 => List.zipWith (· + ·) (0 :: row n) (row n ++ [0])

theorem row_spec (n) : (row n).length = n + 1 ∧ ∀ k, choose n k = (row n).getD k 0 := by
  induction n with
  | zero => exact ⟨rfl, fun k => by cases k <;> rfl⟩
  | succ n ih =>
    refine ⟨by simp [row, ih.1], fun k => ?_⟩
    have l := ih.1
    cases k with
    | zero => have := ih.2 0; cases n <;> grind [row, choose]
    | succ k => rw [choose, ih.2, ih.2]; grind [row]

theorem choose_le {n} (h : n ≤ 21) (k) : choose n k ≤ 352716 := by
  have all : ∀ n, n ≤ 21 → ∀ x ∈ row n, x ≤ 352716 := by decide +kernel
  rw [(row_spec n).2, List.getD_eq_getElem?_getD]
  cases e : (row n)[k]? with
  | none => decide
  | some x => exact all n h x (List.mem_of_getElem? e)

theorem streamCount : StreamCount := fun n G => by
  have one (i : Fin n) : ((finRange n).flatMap fun j => if j = i then [] else [StreamId.share i j, .pad i j]).length + 2 = 2 * n := by
    have (l : List (Fin n)) : (l.flatMap fun j => if j = i then [] else [StreamId.share i j, .pad i j]).length + 2 * l.count i = 2 * l.length := by
      induction l with
      | nil => rfl
      | cons a l ih => by_cases e : a = i <;> simp [e] at ih ⊢ <;> omega
    simpa [(List.nodup_finRange n).count] using this (finRange n)
  have e : G.ids.length = n * (2 * n - 1) + if G.seeded then G.quorums.length else 0 := by
    rw [Committee.ids, List.length_append, Rep3.E2E.Parse.length_flatMap (k := 2 * n - 1) fun i => by have := one i; rw [List.length_cons]; omega,
      List.length_finRange, Nat.mul_comm]
    split <;> simp
  refine ⟨e, fun s h => ?_, fun h => ?_⟩
  · have := Nat.mul_le_mul h (show 2 * n - 1 ≤ 125 by omega)
    simp only [e, s]; simp; omega
  · have := Nat.mul_le_mul h (show 2 * n - 1 ≤ 41 by omega)
    have := choose_le h (n - G.scheme.d)
    rw [e, quorums_length]; split <;> omega

theorem square_le {b k : Nat} (h : b ≤ 2 ^ 25 * (k + 1)) (l : (k + 1) * (k + 1) ≤ 2 * k * 1024) : b ^ 2 ≤ 2 ^ 61 * k := by
  have := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm] at this
  rw [Nat.pow_two]
  generalize (k + 1) * (k + 1) = m at *
  generalize b * b = c at *
  omega

theorem ourStreamsArePriced : OurStreamsArePriced := fun D s T sk n t f r e scheme seeded via parts hl hq hn => by
  have u : unit s ≤ 2 ^ 28 := by unfold unit; split <;> decide
  have b (job : Job D.G) : Rep3.E2E.blocks (D.length job) ≤ 2 ^ 25 * (job.sessions + 1) ∧ (1024 < job.sessions → D.length job = 0) := by
    have := Nat.mul_le_mul_right (job.sessions + 1) u
    rw [hl, streamBits, Rep3.E2E.blocks, Nat.mul_assoc]
    split <;> omega
  have c : (D.committee (ourMenu D e scheme seeded via parts) .keyGen).ids.length < 2 ^ 19 := by
    have n' : D.G.n = n := by rw [e]
    obtain ⟨-, x, y⟩ := streamCount _ (D.committee (ourMenu D e scheme seeded via parts) .keyGen)
    cases seeded
    · exact Nat.lt_trans (x rfl (n' ▸ hn)) (by decide)
    · exact y (n' ▸ hn)
  refine ⟨⟨Nat.le_trans (Nat.pow_le_pow_left (b .keyGen).1 2) (by simp only [Job.sessions]; decide), fun x nonce p _ => ?_⟩,
    Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _) (Nat.le_trans List.countP_le_length (Nat.le_of_lt c))) (by decide)⟩
  have one := Hybrid.proper_pos p
  obtain ⟨y, z⟩ := b (.presign x nonce)
  show Rep3.E2E.blocks (D.length (.presign x nonce)) ^ 2 ≤ _
  by_cases l : x.size ≤ 1024
  · have : (x.size + 1) * (x.size + 1) ≤ 2 * x.size * 1024 :=
      if h : x.size = 1024 then by rw [h]; decide else Nat.mul_le_mul (by omega) (by omega)
    exact square_le y this
  · rw [z (Nat.lt_of_not_le l)]; exact Nat.zero_le _

end Faest.Shamir.E2E
