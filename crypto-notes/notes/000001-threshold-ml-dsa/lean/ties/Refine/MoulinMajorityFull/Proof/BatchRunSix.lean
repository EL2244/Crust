import Refine.MoulinMajorityFull.Proof.CircuitCoins
import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.GateBase
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ

structure RunRoom (m : Prog) (K : ℕ) : Prop where
  fits : m.Fits (100000 * K + 10000)
  spare : m.Spare (10000 * K + 10000)
  plain : m.PreTake false (845 * K)
  kept : m.PreTake true (498 * K)
  fresh : ∀ j < 498 * K, m.first true + m.taken true + j ∉ m.used

theorem mirror_list (S : ℕ) (l : List ℕ)
    (h : l = [] ++ (List.range 256).flatMap fun k => (List.range 11).map fun b => S + 256 * b + (255 - k)) :
    l.length = 2816 ∧ ∀ j < 2816, l.getD j 0 = S + 256 * (j % 11) + (255 - j / 11) := by
  subst h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [List.nil_append, List.length_flatMap]
    simp only [List.length_map, List.length_range]
    rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  rw [List.nil_append]
  have e : j = 11 * (j / 11) + j % 11 := (Nat.div_add_mod j 11).symm
  conv_lhs => rw [e]
  rw [getD_parts (n := 11) (fun _ _ => by simp) (by omega) (Nat.mod_lt _ (by norm_num))]
  simp [List.getD_eq_getElem?_getD, Nat.mod_lt j (by norm_num : 0 < 11)]

theorem fresh_after {m m1 m2 : Prog} {v : Wv} {n1 n2 N : ℕ} (g1 : (m.spend v).Grows m1 n1) (g2 : m1.Grows m2 n2)
    (ht1 : m1.taken true = m.taken true) (ht2 : m2.taken true = m1.taken true) (hpl : m2.taken false ≤ m.dealt false)
    (hv : ∀ j < v.len, ∀ b k, m.taken b ≤ k → k < m.dealt b → v.get m.lists j ≠ m.first b + k)
    (hfr : ∀ j < N, m.first true + m.taken true + j ∉ m.used) (hN : m.taken true + N ≤ m.dealt true) :
    ∀ j < N, m2.first true + m2.taken true + j ∉ m2.used := by
  intro j hj hm
  have d1 : m1.dealt = m.dealt := g1.same.2.2.1
  have d2 : m2.dealt = m1.dealt := g2.same.2.2.1
  have e1 : m2.first true = m.first true := by simp only [Prog.first, if_true, d2, d1]
  rw [e1, ht2, ht1] at hm
  have hf : m.first true = m.dealt false := by simp [Prog.first]
  have hpl1 : m1.taken false ≤ m2.taken false := g2.taken false
  rcases g2.used _ hm with h | ⟨b, k, a1, a2, e⟩
  · rcases g1.used _ h with h' | ⟨b, k, a1, a2, e⟩
    · simp only [Prog.spend, Finset.mem_union, Finset.mem_image, Finset.mem_range] at h'
      rcases h' with h'' | ⟨i, hi, e⟩
      · exact hfr j hj h''
      · exact hv i hi true (m.taken true + j) (by omega) (by omega) (by rw [e]; omega)
    · cases b
      · rw [show (m.spend v).first false = 0 from rfl, hf] at e; omega
      · simp only [Prog.spend] at a1; rw [ht1] at a2; omega
  · cases b
    · have : m1.first false = 0 := by simp [Prog.first]
      rw [this, hf] at e; omega
    · rw [ht2] at a2; omega

theorem has_keep {m m' : Prog} {v : Wv} {n : ℕ} {f : Ys → ℕ → Fp} (h : m.Has v n f) (hl : v.listed = 0)
    (hw : m.wires ≤ m'.wires) (hv : ∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) : m'.Has v n f := by
  refine ⟨h.len, fun e => absurd hl e, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h.val i hi
  have e : v.get m'.lists i = v.get m.lists i := by simp [Wv.get, hl]
  rw [e]
  exact ⟨lt_of_lt_of_le h1 hw, fun ys => (hv _ h1 ys).trans (h2 ys)⟩

theorem has_keep' {m m' : Prog} {v : Wv} {n : ℕ} {f : Ys → ℕ → Fp} (h : m.Has v n f) (hls : m.lists <+: m'.lists)
    (hw : m.wires ≤ m'.wires) (hv : ∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) : m'.Has v n f := by
  have hlen := hls.length_le
  refine ⟨h.len, fun e => (h.listed e).trans hlen, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h.val i hi
  have e : v.get m'.lists i = v.get m.lists i := by
    unfold Wv.get
    split
    · rfl
    · next hl =>
      have hb := h.listed hl
      obtain ⟨t, ht⟩ := hls
      rw [← ht]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
  rw [e]
  exact ⟨lt_of_lt_of_le h1 hw, fun ys => (hv _ h1 ys).trans (h2 ys)⟩

theorem coinBits_keep {m m' : Prog} {x : circuit.Coin} {B : ℕ} {b : ℕ → Fp} (h : CoinBits m x B b)
    (hw : m.wires ≤ m'.wires) (hv : ∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) (hwt : ∀ w, m'.wait w = false) :
    CoinBits m' x B b :=
  { h with has := has_keep h.has rfl hw hv, ready := fun ⟨_, _, e⟩ => by rw [hwt] at e; cases e }

theorem coinSets_keep {m m' : Prog} {x : circuit.Coin} {D : List ℕ} {s : ℕ → Ys → ℕ → Fp} (h : CoinSets m x D s)
    (hw : m.wires ≤ m'.wires) (hv : ∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) : CoinSets m' x D s :=
  fun k hk => ⟨(h k hk).1, fun y hy => ⟨lt_of_lt_of_le ((h k hk).2 y hy).1 hw,
    fun ys => (hv _ ((h k hk).2 y hy).1 ys).trans (((h k hk).2 y hy).2 ys)⟩⟩

theorem coinSetsFree_keep {m' : Prog} {x : circuit.Coin} {D : List ℕ} (hwt : ∀ w, m'.wait w = false) :
    CoinSetsFree m' x D :=
  fun _ _ _ _ => hwt _

end Refine.MoulinMajorityFull.Batch
