import Refine.MoulinMajorityFull.Proof.CircuitCalls
import Refine.MoulinMajorityFull.Proof.CircuitRound
open Refine.MoulinMajorityFull Moulin Moulin.Proof.Nonce
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Program

def blockHalf (e : ℕ → Fp) (w : Fin 14 → ℤ) (g : ℕ) : Fp := (2 : Fp)⁻¹ • ∑ i, (w i : Fp) • e (11264 * i + g)
def blockCount (e : ℕ → Fp) (g : ℕ) : Fp := ∑ i ∈ Ico 14 21, bit (e (11264 * i + g))
def blockEnd (e made cx : ℕ → Fp) : Program Fp (ℕ → Fp) :=
  reveal 11264 [(after (11264 * 21) e, fun g => ∑ h, (Hd (.ofNat _ g) h : Fp) • (blockHalf e M h + made h))] (-cx)
def tritsOf (a sq y : ℕ → Fp) : ℕ → Fp :=
  below 5632 fun i => (omega - omega ^ 2)⁻¹ • ((cubeRoot (y i))⁻¹ • a i - (cubeRoot (y i))⁻¹ ^ 2 • sq i)
def keyOf (a sq y : ℕ → Fp) (i : ℕ) : Fp := (3 : Fp) • tritsOf a sq y (2 * i) + tritsOf a sq y (2 * i + 1)
theorem over_gap : (573881758233 : Fp) = (omega - omega ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by unfold omega; decide +kernel)
theorem over_root {y : Fp} (h : y ≠ 0) : y ^ (P - 1 - 3661460056747) = (cubeRoot y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [cubeRoot, ← pow_add, Nat.sub_add_cancel (by decide)]
  exact ZMod.pow_card_sub_one_eq_one h
def Num.segment (x : Num Fp) (k i : ℕ) : Fp × Fp :=
  (onDigit (fun d => if d < k / 4 ^ i % 4 then 1 else 0) (x.bits (2 * i)) (x.bits (2 * i + 1)) (x.pairs i),
    onDigit (fun d => if d = k / 4 ^ i % 4 then 1 else 0) (x.bits (2 * i)) (x.bits (2 * i + 1)) (x.pairs i))
theorem Num.segments_eq (x : Num Fp) (k : ℕ) : x.segments k = (List.range x.g).map fun n => x.segment k (x.g - 1 - n) := by
  unfold Num.segments Num.segment
  refine List.ext_getElem (by simp) fun n _ _ => ?_
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
theorem sum_map_range (n : ℕ) (f : ℕ → Fp) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl

namespace Tie.Prog
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog} {n : ℕ}
def _root_.Refine.MoulinMajorityFull.Prog.signTerm (n : ℕ) (z : Fp × ℕ) : Wv × By := (Wv.run z.2 n, .kept z.1 z.2)
theorem _root_.Refine.MoulinMajorityFull.Prog.sign_run (f : m.Fine pts) (r : m.Rooted) {a : ℕ} (h : a + n ≤ m.signs) :
    m.Has (Wv.run a n) n (fun _ => after a (pts false)) ∧ ¬ m.Waits (Wv.run a n) := by
  simpa [Prog.first] using f.has_dealt false (h.trans r.2.2.1)
theorem _root_.Refine.MoulinMajorityFull.Prog.signs_calls (f : m.Fine pts) (r : m.Rooted) {o : Option Fp} {l : List (Fp × ℕ)} (h : ∀ z ∈ l, z.2 + n ≤ m.signs)
    (e : o = none → l ≠ []) :
    let L := o.elim [] (fun c => [(Wv.rep m.one n, By.num c)]) ++ l.map (Prog.signTerm n)
    m.PreLanes L ∨ ¬ m.PreNode n := by
  intro L
  by_cases p : m.PreNode n
  · have len : ∀ z ∈ L, z.1.len = n ∧ m.Made z.1 ∧ z.2.reads z.1.len = none := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · cases o with
        | none => cases hz
        | some c => obtain rfl := List.mem_singleton.1 hz; exact ⟨rfl, (Prog.has_rep f.val_one n).made, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact ⟨rfl, (Prog.sign_run f r (h y hy)).1.made, rfl⟩
    have ne : L ≠ [] := by cases o <;> simp_all [L]
    have hd : (L.headD (⟨0, 0, 0, 0⟩, .one)).1.len = n := by
      obtain ⟨z, t, e⟩ := List.exists_cons_of_ne_nil ne
      exact e ▸ (len z (e ▸ .head _)).1
    exact .inl ⟨ne, hd ▸ p, fun z hz => ⟨hd ▸ (len z hz).1, (len z hz).2.1, by simp [(len z hz).2.2]⟩⟩
  · exact .inr p
theorem _root_.Refine.MoulinMajorityFull.Prog.signs_has (f : m.Fine pts) (r : m.Rooted) {o : Option Fp} {l : List (Fp × ℕ)} (h : ∀ z ∈ l, z.2 + n ≤ m.signs)
    (e : o = none → l ≠ []) :
    let p := m.lanes (o.elim [] (fun c => [(Wv.rep m.one n, By.num c)]) ++ l.map (Prog.signTerm n))
    p.1 = Wv.run m.wires n ∧ Prog.Adds pts m p.2 n ∧ ¬ p.2.Waits p.1 ∧
      p.2.Has p.1 n fun _ i => o.getD 0 + (l.map fun z => z.1 * m.sign pts (z.2 + i)).sum := by
  intro p
  have hd : ((o.elim [] (fun c => [(Wv.rep m.one n, By.num c)]) ++ l.map (Prog.signTerm n)).headD (⟨0, 0, 0, 0⟩, .one)).1.len = n := by
    cases o with
    | none => obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil (e rfl); rfl
    | some c => rfl
  have one (i) : (Wv.rep m.one n).get m.lists i = m.one := by simp [Wv.get, Wv.rep]
  refine ⟨by simp only [p, Prog.lanes, Prog.node, hd], Prog.lanes_adds f hd, Prog.lanes_ready fun z hz => ?_, (Prog.lanes_has m hd).congr fun ys i hi => ?_⟩
  · rcases List.mem_append.1 hz with hz | hz
    · cases o with
      | none => cases hz
      | some c =>
        obtain rfl := List.mem_singleton.1 hz
        exact ⟨fun _ => rfl, fun ⟨i, _, w⟩ => by rw [one, (f.dealt _ le_rfl).1] at w; cases w⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact ⟨fun _ => rfl, (Prog.sign_run f r (h y hy)).2⟩
  · rw [List.map_append, List.sum_append, List.map_map]
    congr 1
    · cases o <;> simp [By.lane, one, f.val_one.2]
    · refine congrArg _ (List.map_congr_left fun z hz => ?_)
      have := ((Prog.sign_run f r (h z hz)).1.val i hi).2 ys
      simp only [Function.comp, Prog.signTerm, By.lane, this, Prog.sign, after, mul_assoc]
theorem _root_.Refine.MoulinMajorityFull.Prog.bit_eq (x : Fp) : (2 : Fp)⁻¹ + 2⁻¹ * x = bit x := by rw [bit, smul_eq_mul]; ring
theorem _root_.Refine.MoulinMajorityFull.Prog.half_eq (e : ℕ → Fp) (w : Fin 14 → ℤ) (a g : ℕ) : (((List.range 14).map fun i =>
    (((w (.ofNat 14 i) : Fp) * 2⁻¹, a + 11264 * i) : Fp × ℕ)).map fun z => z.1 * e (z.2 + g)).sum = blockHalf (after a e) w g := by
  rw [List.map_map, sum_map_range, blockHalf, smul_sum, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [after, add_assoc]; ring
theorem _root_.Refine.MoulinMajorityFull.Prog.count_eq (e : ℕ → Fp) (a g : ℕ) : (7 : Fp) * 2⁻¹ + (((List.range' 14 7).map fun i =>
    ((2⁻¹, a + 11264 * i) : Fp × ℕ)).map fun z => z.1 * e (z.2 + g)).sum = blockCount (after a e) g := by
  simp only [blockCount, ← Prog.bit_eq, after, List.range', List.map, List.sum_cons, List.sum_nil, ← add_assoc]
  rw [show Ico 14 21 = {14, 15, 16, 17, 18, 19, 20} from rfl]
  simp (config := {decide := true}) only [sum_insert, mem_insert, mem_singleton, sum_singleton, not_false_eq_true]
  ring
theorem _root_.Refine.MoulinMajorityFull.Prog.concat_two {x y : Wv} {a b : ℕ} {fx fy : Ys → ℕ → Fp} (hx : m.Has x a fx) (hy : m.Has y b fy) :
    (m.concat [x, y]).2.Has (m.concat [x, y]).1 (a + b) fun ys i => if i < a then fx ys i else fy ys (i - a) := by
  refine Prog.list_has (by simp [Wv.all, hx.len, hy.len]) fun i hi => ?_
  by_cases c : i < a
  · simpa [Wv.all, hx.len, c, List.getElem?_append_left] using hx.val i c
  · have : i - a < b := by omega
    simpa [Wv.all, hx.len, hy.len, c, List.getElem?_append_right (show (List.map _ (List.range a)).length ≤ i by simpa using c), this]
      using hy.val _ this
theorem _root_.Refine.MoulinMajorityFull.Prog.key_eq (a sq y u : ℕ → Fp) {i : ℕ} (hi : i < 2816) (hu : ∀ j < 5632, u j = (cubeRoot (y j))⁻¹) :
    3 * 573881758233 * u (2 * i) * a (2 * i) + (-(3 * 573881758233) * (u (2 * i) * u (2 * i)) * sq (2 * i) +
      (573881758233 * u (2 * i + 1) * a (2 * i + 1) + -573881758233 * (u (2 * i + 1) * u (2 * i + 1)) * sq (2 * i + 1))) =
      keyOf a sq y i := by
  simp only [keyOf, tritsOf, below, if_pos (show 2 * i < 5632 by omega), if_pos (show 2 * i + 1 < 5632 by omega), ← over_gap,
    ← hu _ (show 2 * i < 5632 by omega), ← hu _ (show 2 * i + 1 < 5632 by omega), smul_eq_mul]
  ring
def _root_.Refine.MoulinMajorityFull.Prog.SegAll (m : Prog) (l : List (ℕ × ℕ)) (k : Ys → ℕ → Fp × Fp) : Prop := ∀ i (h : i < l.length),
  (m.Val l[i].1 (fun ys => (k ys i).1) ∧ m.wait l[i].1 = false) ∧ m.Val l[i].2 (fun ys => (k ys i).2) ∧ m.wait l[i].2 = false
theorem _root_.Refine.MoulinMajorityFull.Prog.SegAll.grows {l k} (h : m.SegAll l k) (g : m.Grows m' n) : m'.SegAll l k := fun i hi =>
  let ⟨a, b⟩ := h i hi
  ⟨⟨a.1.grows g, (g.old _ a.1.1).1.trans a.2⟩, b.1.grows g, (g.old _ b.1.1).1.trans b.2⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.SegAll.push {l k} {z : ℕ × ℕ} (h : m.SegAll l k) (a : m.Val z.1 (fun ys => (k ys l.length).1) ∧ m.wait z.1 = false)
    (b : m.Val z.2 (fun ys => (k ys l.length).2) ∧ m.wait z.2 = false) : m.SegAll (l ++ [z]) k := fun i hi => by
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · obtain rfl : i = l.length := by simp at hi; omega
    simpa using ⟨a, b⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.SegAll.seg : ∀ {l k}, m.SegAll l k → m.SegFree l ∧ ∀ ys, m.SegAt ys l ((List.range l.length).map (k ys))
  | [], _, _ => ⟨trivial, fun _ => rfl⟩
  | z :: l, k, h => by
    obtain ⟨a, b⟩ := seg (l := l) (k := fun ys i => k ys (i + 1)) fun i hi => h (i + 1) (by simpa using hi)
    obtain ⟨c, d⟩ := h 0 (by simp)
    exact ⟨⟨⟨c.1.1, c.2⟩, fun _ => ⟨d.1.1, d.2⟩, a⟩, fun ys => ⟨k ys 0, _, by rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl,
      ⟨c.1.1, c.1.2 ys⟩, fun _ => ⟨d.1.1, d.1.2 ys⟩, b ys⟩⟩
end Tie.Prog
end MoulinMajority
