import Refine.MoulinMajorityFull.Proof.BatchCircuit
import Refine.MoulinMajorityFull.Proof.BatchEarlyOutDefs
import Refine.MoulinMajorityFull.Proof.BatchGood
import Refine.MoulinMajorityFull.Proof.BatchRunGameDefs
import MoulinMajority.Proof.Packed.SizeForms
open Moulin
open moulin_majority_full.batch
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std moulin_majority_full
variable {pts : Bool → ℕ → Fp} {m : Prog} {K : ℕ} {live : ℕ → ℕ}

def MaskedRow (pts : Bool → ℕ → Fp) (m : Prog) (l : List program.Masked) (n w a c : ℕ) : Prop := l.length = n ∧ ∀ j (hj : j < l.length),
  Places l[j].masks (a + w * j, a + w * j + w) ∧ Places l[j].revealed (c + w * j, c + w * j + w) ∧
    m.Has (wv l[j].values) w fun ys => below w fun t => pts true (a + w * j + t) + ys (c + w * j + t)
structure Ended (pts : Bool → ℕ → Fp) (m : Prog) (K nk c5 a6 c6 c10 a11 c11 : ℕ) (v : List circuit.Coin) (starts : List Usize)
    (us ties : List program.Masked) : Prop where
  four : K % 4 = 0
  coins : v.length = K ∧ ∀ i (hi : i < v.length), v[i].bounds.val = c10 + 2 * i
  starts : starts.map (·.val) = (List.range K).map fun i => c5 + 11264 * (i / 4) + 2816 * (i % 4)
  us : MaskedRow pts m us K 256 a6 c6
  ties : MaskedRow pts m ties (2 * K) 121 a11 c11
  shown : c5 + 2816 * K ≤ m.values.length ∧ c6 + 256 * K ≤ m.values.length ∧ c10 + 2 * K ≤ m.values.length ∧ c11 + 242 * K ≤ m.values.length
  kept : a6 + 256 * K ≤ nk ∧ a11 + 242 * K ≤ nk
theorem path_lt (w w' : ℕ → Fp) {i} (h : i < m.values.length) : m.path w i = m.path w' i := by simp only [Prog.path, if_pos h]
theorem MaskedRow.read {l n w a c nk} (h : MaskedRow pts m l n w a c) (u : ℕ → Fp) {j g} (e : l[j]? = some g) (hc : c + w * n ≤ m.values.length)
    (ha : a + w * n ≤ nk) : Unmasks m (pts true) nk g w (keptAt pts (m.path u) a c n w j) ∧ (wv g.values).len = w ∧
      ∀ t < w, m.val (m.path u) ((wv g.values).get m.lists t) = keptAt pts (m.path u) a c n w j t := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨p1, p2, p3⟩ := h.2 j hj
  have jn : j < n := h.1 ▸ hj
  have : w * j + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ jn
  rw [keptAt, if_pos jn]
  refine ⟨⟨_, _, p1.1, p1.2, p2.1, p2.2, by omega, by omega, fun k hk => ?_⟩, p3.len, fun t ht => (p3.val t ht).2 _⟩
  rw [below, if_pos hk, path_lt u 0 (by omega)]
variable {nk c5 a6 c6 c10 a11 c11 v starts us ties}
def endOf (pts : Bool → ℕ → Fp) (K : ℕ) (live : ℕ → ℕ) (c5 a6 c6 c10 a11 c11 : ℕ) (ys : Ys) : Program Fp (MoulinMajority.Outputs Fp) :=
  let y := shownAt ys c5 (K / 4) 11264
  stageEnd (pts true) K (shownOf y, nxOf (pts true) live y, keptAt pts ys a6 c6 K 256) (below (2 * K) (after c10 ys)) (keptAt pts ys a11 c11 (2 * K) 121)
theorem Ended.bound (h : Ended pts m K nk c5 a6 c6 c10 a11 c11 v starts us ties) (u : ℕ → Fp) {i k} (hi : i < v.length) (hk : k < 2) :
    below (2 * K) (after c10 (m.path u)) (2 * i + k) = boundAt m v[i] k := by
  have := h.coins.1; have := h.shown.2.2.1
  rw [below, if_pos (by omega), after, Prog.path, if_pos (by omega), boundAt, h.coins.2 i hi, add_assoc]
theorem Ended.bits (h : Ended pts m K nk c5 a6 c6 c10 a11 c11 v starts us ties) (u : ℕ → Fp) :
    (∀ k < 2 * K, below (2 * K) (after c10 (m.path u)) k = 0 ∨ below (2 * K) (after c10 (m.path u)) k = 1) ↔ ∀ i (hi : i < v.length), BitsAt m v[i] := by
  have := h.coins.1
  refine ⟨fun a i hi k hk => h.bound u hi hk ▸ a _ (by omega), fun a k hk => ?_⟩
  have := a (k / 2) (by omega) (k % 2) (by omega)
  rwa [← h.bound u (by omega) (by omega), Nat.div_add_mod] at this
theorem end_fails (h : Ended pts m K nk c5 a6 c6 c10 a11 c11 v starts us ties) (u : ℕ → Fp) (bad : ¬ ∀ i (hi : i < v.length), BitsAt m v[i]) :
    endOf pts K live c5 a6 c6 c10 a11 c11 (m.path u) = .fail := if_neg (mt (h.bits u).1 bad)
theorem end_reads (h : Ended pts m K nk c5 a6 c6 c10 a11 c11 v starts us ties) (u : ℕ → Fp) (bits : ∀ i (hi : i < v.length), BitsAt m v[i])
    {l : List Revealed} (hl : List.Forall₂ (fun (s : Revealed) (i : ℕ) => s.number.val = i ∧ ∃ c, (v[i]?).bind (goodOf m) = some c ∧
      starts[i]? = some s.nx ∧ (us.map some)[i]? = some (some s.u) ∧ (ties.map some)[2 * i + c]? = some (some s.coin))
      l (keptAttempts m v (us.map some) (ties.map some) v.length)) :
    ∃ o, endOf pts K live c5 a6 c6 c10 a11 c11 (m.path u) = .done o ∧
      ((l.map (·.number.val)).Pairwise (· < ·) ∧ (∀ k (hk : k < l.length), ShownIs m (m.path u) l[k] l[k].number.val o) ∧
        ∀ τ, (o.revealed τ).isSome → ∃ k, ∃ hk : k < l.length, l[k].number.val = τ) ∧
      (∀ s ∈ l, AttemptAt m (pts true) nk K live s o) ∧ ∀ τ, K ≤ τ → o.revealed τ = none := by
  have vl := h.coins.1
  have k4 := h.four
  obtain ⟨s5, s6, s10, s11⟩ := h.shown
  have nums : l.map (·.number.val) = keptAttempts m v (us.map some) (ties.map some) v.length := by
    generalize keptAttempts m v (us.map some) (ties.map some) v.length = q at hl
    induction hl with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, a.1, ih]
  have good (i) (hi : i < K) : [2 * i, 2 * i + 1].find? (below (2 * K) (after c10 (m.path u)) · = 1) = ((v[i]?).bind (goodOf m)).map (2 * i + ·) := by
    have a := h.bound u (i := i) (k := 0) (by omega) (by omega)
    have b := h.bound u (i := i) (k := 1) (by omega) (by omega)
    rw [add_zero] at a
    rw [List.getElem?_eq_getElem (by omega), Option.bind_some, goodOf, show List.range 2 = [0, 1] from rfl]
    simp only [List.find?_cons, a, b]
    cases decide (boundAt m v[i] 0 = 1) <;> cases decide (boundAt m v[i] 1 = 1) <;> rfl
  have lt2 {i c : ℕ} (e : (v[i]?).bind (goodOf m) = some c) : c < 2 := by
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact List.mem_range.1 (List.mem_of_find?_eq_some e)
  have one (s) (ms : s ∈ l) : (fun o => ShownIs m (m.path u) s s.number.val o ∧ AttemptAt m (pts true) nk K live s o) (outsOf (pts true) K
      (shownOf (shownAt (m.path u) c5 (K / 4) 11264), nxOf (pts true) live (shownAt (m.path u) c5 (K / 4) 11264), keptAt pts (m.path u) a6 c6 K 256)
      fun i => if i < K then ([2 * i, 2 * i + 1].find? (below (2 * K) (after c10 (m.path u)) · = 1)).map (keptAt pts (m.path u) a11 c11 (2 * K) 121) else none) := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ms
    obtain ⟨en, c, ec, e1, e2, e3⟩ := (List.forall₂_iff_get.1 hl).2 k hk (hl.length_eq ▸ hk)
    simp only [List.get_eq_getElem] at en ec e1 e2 e3
    rw [← en] at ec e1 e2 e3
    generalize l[k] = s at *
    have hi : s.number.val < K := by
      obtain ⟨x, e, -⟩ := Option.bind_eq_some_iff.1 ec
      exact vl ▸ (List.getElem?_eq_some_iff.1 e).1
    have st : s.nx.val = c5 + 11264 * (s.number.val / 4) + 2816 * (s.number.val % 4) := by
      simpa [e1, hi] using congrArg (·[s.number.val]?) h.starts
    obtain ⟨u1, u2, u3⟩ := h.us.read u (by simpa using e2) s6 h.kept.1
    obtain ⟨t1, t2, t3⟩ := h.ties.read (nk := nk) u (by simpa using e3) (by omega) (by have := h.kept.2; omega)
    have sh (g) (hg : g < 2816) : shownOf (shownAt (m.path u) c5 (K / 4) 11264) s.number.val g = m.path u (s.nx.val + g) := by
      simp only [shownOf, shownAt, below, after, if_pos hg, if_pos (show s.number.val / 4 < K / 4 by omega),
        if_pos (show 2816 * (s.number.val % 4) + g < 11264 by omega), st, add_assoc]
    refine ⟨⟨rfl, fun g hg => ?_, ⟨u2, fun j hj => ?_⟩, t2, fun j hj => ?_⟩, hi, ⟨by omega, shownOf (shownAt (m.path u) c5 (K / 4) 11264) s.number.val,
      ?_, fun g hg => ⟨(sh g hg).trans (path_lt u 0 (by omega)), ?_⟩⟩, ?_, ?_⟩ <;>
      simp only [outsOf, if_pos hi, good _ hi, ec, Option.map_some, Option.elim_some, Option.getD_some]
    exacts [sh g hg, u3 j hj, t3 j hj, by simp only [nxOf, below, if_pos hg, after, smul_eq_mul, mul_one], u1, t1]
  refine ⟨_, if_pos ((h.bits u).2 bits), ⟨nums ▸ List.pairwise_lt_range.filter _, fun k hk => (one _ (List.getElem_mem hk)).1, fun τ e => ?_⟩,
    fun s ms => (one s ms).2, fun τ hτ => by simp only [outsOf, if_neg (not_lt.2 hτ), Option.map_none]⟩
  have hτ : τ < K := by by_contra n; simp [outsOf, n] at e
  simp only [outsOf, if_pos hτ, good _ hτ, Option.isSome_map] at e
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 e
  have c2 := lt2 ec
  have : τ ∈ l.map (·.number.val) := by
    rw [nums, keptAttempts, List.mem_filter, ec]
    have a := h.us.1; have b := h.ties.1
    simp [vl, hτ, List.getElem?_eq_getElem (show τ < us.length by omega), List.getElem?_eq_getElem (show 2 * τ + c < ties.length by omega)]
  obtain ⟨s, ms, es⟩ := List.mem_map.1 this
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ms
  exact ⟨k, hk, es⟩
end Refine.MoulinMajorityFull.Batch
