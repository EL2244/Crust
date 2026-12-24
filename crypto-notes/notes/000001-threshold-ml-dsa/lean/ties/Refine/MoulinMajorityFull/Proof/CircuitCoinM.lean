import Refine.MoulinMajorityFull.Proof.CircuitJoin
import Refine.MoulinMajorityFull.Proof.CircuitSigns
open Refine.MoulinMajorityFull Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Program

def pastNoise (j : ℕ) : ℕ := if j < 552 then j else j + 124
def coinNum (b p : ℕ → Fp) (i : ℕ) : Num Fp := ⟨23, after (46 * i) b, after (23 * i) p⟩
def coinGate (b p : ℕ → Fp) (k : ℕ) : Num Fp := ⟨22, after (676 + 44 * k) b, after (276 + 22 * k) p⟩
def coinSeg (b p : ℕ → Fp) (u : ℕ) : List (Fp × Fp) :=
  if u < 13 then (coinNum b p (min u 11)).segments (th (.ofNat 13 u)) else (coinGate b p (u - 13)).segments P
def coinGn (b lt : ℕ → Fp) : Fp :=
  ∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) • lt u + ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) • b (552 + j)
def coinNumAt (i : ℕ) : ℕ := if i < 12 then 46 * i else 676 + 44 * (i - 12)
def numWidth (i : ℕ) : ℕ := if i < 12 then 46 else 44
def pairAt (i : ℕ) : ℕ := if i < 12 then 23 * i else 276 + 22 * (i - 12)
theorem pastNoise_parts : ∀ o < 2, ((List.range 14).flatMap fun i => (List.range (numWidth i / 2)).map fun j => coinNumAt i + o + 2 * j) =
    (List.range 320).map fun i => pastNoise (2 * i + o) := by decide +kernel

namespace Tie.Prog
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog} {n B : ℕ} {b : ℕ → Fp}
def _root_.Refine.MoulinMajorityFull.Prog.halfBits (B o i : ℕ) : Wv := ⟨B + coinNumAt i + o, numWidth i / 2, 2, 0⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.concat_halves (m : Prog) (B : ℕ) {o : ℕ} (h : o < 2) :
    m.concat ((List.range 14).map (Prog.halfBits B o)) = m.list ((List.range 320).map fun i => B + pastNoise (2 * i + o)) := by
  have := congrArg (List.map (B + ·)) (pastNoise_parts o h)
  rw [List.map_map, List.map_flatMap] at this
  rw [Prog.concat, List.flatMap_map]
  refine congrArg _ (.trans (List.flatMap_congr fun i _ => ?_) this)
  simp [Wv.all, Prog.halfBits, Wv.get, add_assoc, Function.comp_def]
theorem _root_.Refine.MoulinMajorityFull.Prog.halves_has (h : m.Has (Wv.run B 764) 764 fun _ => b) (w : ¬ m.Waits (Wv.run B 764)) {o : ℕ} (ho : o < 2) :
    let p := m.list ((List.range 320).map fun i => B + pastNoise (2 * i + o))
    p.2.Has p.1 320 (fun _ i => b (pastNoise (2 * i + o))) ∧ ¬ p.2.Waits p.1 := by
  have lt (i) (hi : i < 320) : pastNoise (2 * i + o) < 764 := by unfold pastNoise; split <;> omega
  refine ⟨Prog.list_has (by simp) fun i hi => by simpa [hi, Prog.get_run] using h.val _ (lt i hi), Prog.list_ready fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  by_contra e
  exact w ⟨_, lt i (List.mem_range.1 hi), by simpa [Prog.get_run] using e⟩
def _root_.Refine.MoulinMajorityFull.Prog.bitTerms (a count period : ℕ) : List (ℕ × Fp) := (List.range count).map fun j => (a + j, 2 ^ (j % period))
theorem _root_.Refine.MoulinMajorityFull.Prog.gn_gr_calls {w : ℕ → ℕ} {lt : Ys → ℕ → Fp} {k : ℕ} (p : ℕ → Fp) (f : m.Fine pts) (hk : k < 2)
    (h : m.Has (Wv.run B 764) 764 fun _ => b) (r : ¬ m.Waits (Wv.run B 764))
    (hw : ∀ u < 13, m.Val (w u) (lt · u) ∧ m.wait (w u) = false) :
    let t := ((List.range 13).map fun u => (w u, (2 : Fp) ^ (31 + min u 11))) ++ Prog.bitTerms (B + 552) 124 31 ++ Prog.bitTerms (B + 676 + 44 * k) 44 44
    (∀ z ∈ t, z.1 < m.wires) ∧ Prog.Adds pts m (m.sum t).2 1 ∧ (m.sum t).2.wait (m.sum t).1 = false ∧
      (m.sum t).2.Val (m.sum t).1 fun ys => coinGn b (lt ys) + (coinGate b p k).val := by
  intro t
  have v (i) (hi : i < 764) : m.Val (B + i) (fun _ => b i) ∧ m.wait (B + i) = false :=
    ⟨by simpa [Prog.get_run] using h.val i hi, by by_contra e; exact r ⟨i, hi, by simpa [Prog.get_run] using e⟩⟩
  have all : ∀ z ∈ t, z.1 < m.wires ∧ m.wait z.1 = false := by
    simp only [t, Prog.bitTerms, List.mem_append, List.mem_map, List.mem_range, add_assoc]
    rintro _ ((⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    exacts [⟨(hw u hu).1.1, (hw u hu).2⟩, ⟨(v _ (by omega)).1.1, (v _ (by omega)).2⟩, ⟨(v _ (by omega)).1.1, (v _ (by omega)).2⟩]
  refine ⟨fun z hz => (all z hz).1, Prog.sum_adds f t, Prog.sum_ready fun z hz => (all z hz).2, (Prog.sum_val m t).congr fun ys => ?_⟩
  simp only [t, Prog.bitTerms, List.map_append, List.sum_append, List.map_map, sum_map_range, coinGn, Num.val, coinGate, Function.comp, add_assoc]
  refine congrArg₂ _ (sum_congr rfl fun u hu => ?_) (congrArg₂ _ (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_))
  · rw [(hw u (mem_range.1 hu)).1.2, smul_eq_mul]
  · rw [(v _ (by have := mem_range.1 hj; omega)).1.2, smul_eq_mul]
  · have := mem_range.1 hj
    rw [(v _ (by omega)).1.2, smul_eq_mul, Nat.mod_eq_of_lt this, after, add_assoc]
theorem _root_.Refine.MoulinMajorityFull.Prog.SegsAt.result {L K} (h : m.SegsAt ys L K) {u : ℕ} (e : (L.getD u []).length = 1) :
    ((L.getD u []).headD 0).1 < m.wires ∧ m.val ys ((L.getD u []).headD 0).1 = ((K.getD u []).headD 0).1 := by
  induction h generalizing u with
  | nil => simp at e
  | @cons l k L K a _ ih =>
    cases u with
    | succ u => exact ih e
    | zero =>
      match l, e, a with
      | [_], _, ⟨_, _, e, a', _⟩ => subst e; exact a'
theorem _root_.Refine.MoulinMajorityFull.Prog.SegsFree.result {L} (h : m.SegsFree L) {u : ℕ} (e : (L.getD u []).length = 1) : m.wait ((L.getD u []).headD 0).1 = false := by
  have hu : u < L.length := by by_contra c; rw [List.getD_eq_default _ _ (not_lt.1 c)] at e; cases e
  rw [List.getD_eq_getElem _ _ hu] at e ⊢
  match L[u], e, h _ (List.getElem_mem hu) with
  | [_], _, ⟨a, _⟩ => exact a.2
def _root_.Refine.MoulinMajorityFull.Prog.singleWire (a q x : ℕ) : ℕ := if x = 6 then q + 19 else if x = 24 then q + 20 else if x = 96 then q + 21 else a + (37 + x.log2)
theorem _root_.Refine.MoulinMajorityFull.Prog.single_sets {Q k : ℕ} {p : Ys → ℕ → Fp} (hk : k < 2) (h : m.Has (Wv.run B 764) 764 fun _ => b) (r : ¬ m.Waits (Wv.run B 764))
    (hp : m.Has (Wv.run Q 320) 320 p) (rp : ¬ m.Waits (Wv.run Q 320)) :
    m.Sets (Prog.singleWire (B + 676 + 44 * k) (Q + 276 + 22 * k)) made0 (fun ys => (coinGate b (p ys) k).single) ∧
      m.SetsFree (Prog.singleWire (B + 676 + 44 * k) (Q + 276 + 22 * k)) made0 := by
  have v (i) (hi : i < 764) : m.Val (B + i) (fun _ => b i) ∧ m.wait (B + i) = false :=
    ⟨by simpa [Prog.get_run] using h.val i hi, by by_contra e; exact r ⟨i, hi, by simpa [Prog.get_run] using e⟩⟩
  have u (i) (hi : i < 320) : m.Val (Q + i) (p · i) ∧ m.wait (Q + i) = false :=
    ⟨by simpa [Prog.get_run] using hp.val i hi, by by_contra e; exact rp ⟨i, hi, by simpa [Prog.get_run] using e⟩⟩
  have key (x) (hx : x ∈ made0) : m.Val (Prog.singleWire (B + 676 + 44 * k) (Q + 276 + 22 * k) x) (fun ys => (coinGate b (p ys) k).single x) ∧
      m.wait (Prog.singleWire (B + 676 + 44 * k) (Q + 276 + 22 * k) x) = false := by
    have : x ≠ 0 ∧ x.log2 < 7 := (by decide : ∀ x ∈ made0, x ≠ 0 ∧ x.log2 < 7) x hx
    simp only [Prog.singleWire, Num.single, coinGate, after, if_neg this.1, add_assoc]
    split_ifs <;> first | exact u _ (by omega) | exact v _ (by omega)
  exact ⟨⟨fun _ => rfl, fun x hx => (key x hx).1⟩, fun x hx => (key x hx).2⟩
end Tie.Prog
end MoulinMajority
