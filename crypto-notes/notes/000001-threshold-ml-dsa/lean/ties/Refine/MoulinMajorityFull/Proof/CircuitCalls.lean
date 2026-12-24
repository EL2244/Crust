import Refine.MoulinMajorityFull.Proof.CircuitSteps
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Prog
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' m'' : Prog} {n k : ℕ} {v x y : Wv} {f g fx fy : Ys → ℕ → Fp}

structure Adds (pts : Bool → ℕ → Fp) (m m' : Prog) (n : ℕ) : Prop where (grows : m.Grows m' n) (fine : m'.Fine pts) (quiet : m.Quiet m')
theorem Fine.adds (h : m.Fine pts) (n : ℕ) : Adds pts m m n := ⟨.refl m n, h, .refl m⟩
theorem Adds.trans (h : Adds pts m m' n) (h' : Adds pts m' m'' k) : Adds pts m m'' (n + k) :=
  ⟨h.grows.trans h'.grows, h'.fine, h.quiet.trans h'.quiet⟩
theorem Adds.mono (h : Adds pts m m' n) (e : n ≤ k) : Adds pts m m' k := ⟨h.grows.mono e, h.fine, h.quiet⟩
theorem Adds.boards (h : Adds pts m m' n) (f : m.Fine pts) (ys : Ys) : Boards pts ys m m' [] := h.quiet.boards f h.grows

theorem list_adds (h : m.Fine pts) (l : List ℕ) : Adds pts m (m.list l).2 l.length :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨le_rfl, Nat.le_add_right ..⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩,
    ⟨List.prefix_append .., by simp [list]⟩, List.prefix_rfl, fun _ => le_rfl, fun _ h => .inl h, List.prefix_rfl⟩, { h with }, rfl, rfl⟩
theorem list_get (m : Prog) (l : List ℕ) (i : ℕ) : (m.list l).1.get (m.list l).2.lists i = l.getD i 0 := by
  simp [list, Wv.get, List.getElem?_append_right]
theorem list_has {l : List ℕ} (e : l.length = n) (h : ∀ i < n, m.Val (l.getD i 0) (f · i)) : (m.list l).2.Has (m.list l).1 n f :=
  ⟨e, fun _ => by simp [list, e], fun i hi => list_get .. ▸ h i hi⟩
theorem list_ready {l : List ℕ} (h : ∀ w ∈ l, m.wait w = false) : ¬ (m.list l).2.Waits (m.list l).1 := fun ⟨i, hi, e⟩ => by
  have hi : i < l.length := hi
  rw [list_get, List.getD_eq_getElem _ _ hi] at e
  exact absurd ((h _ (List.getElem_mem hi)).symm.trans e) (by simp)
theorem ready_all (w : ¬ m.Waits v) : ∀ z ∈ v.all m.lists, m.wait z = false := by
  simp only [Wv.all, List.mem_map, List.mem_range]
  rintro _ ⟨i, hi, rfl⟩
  by_contra e
  exact w ⟨i, hi, by simpa using e⟩

theorem node_adds (h : m.Fine pts) (n f w) : Adds pts m (m.node n f w).2 n := by
  have old (x : ℕ) (hx : x < m.wires) : ¬(m.wires ≤ x ∧ x < m.wires + n) := by omega
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨Nat.le_add_right .., le_rfl⟩, fun x hx => ⟨if_neg (old x hx), fun _ => if_neg (old x hx)⟩,
    ⟨List.prefix_rfl, Nat.le_add_right ..⟩, List.prefix_rfl, fun _ => le_rfl, fun _ h => .inl h, List.prefix_rfl⟩,
    ⟨h.one.trans_le (Nat.le_add_right ..), fun x hx => ?_, h.taken, h.unused, fun c hc => ?_, h.shown, h.bare⟩, rfl, rfl⟩
  · have := old x (lt_of_le_of_lt hx h.one)
    exact ⟨(if_neg this).trans (h.dealt x hx).1, fun ys => (if_neg this).trans ((h.dealt x hx).2 ys)⟩
  · have := h.claims c hc
    exact ⟨fun p hp => ⟨(this.1 p hp).1.trans_le (Nat.le_add_right ..), (this.1 p hp).2.trans_le (Nat.le_add_right ..)⟩,
      fun w hw => (this.2 w hw).trans_le (Nat.le_add_right ..)⟩
theorem get_run (l : List ℕ) (a n i : ℕ) : (Wv.run a n).get l i = a + i := by simp [Wv.get, Wv.run]
theorem node_has (m : Prog) (n f w) : (m.node n f w).2.Has (m.node n f w).1 n f :=
  ⟨rfl, fun e => absurd rfl e, fun i hi => by simp [node, Val, get_run, hi]⟩
theorem node_ready (m : Prog) (n f) {w : Bool} (e : w = false) : ¬ (m.node n f w).2.Waits (m.node n f w).1 := fun ⟨i, hi, e'⟩ => by
  have hi : i < n := hi
  simp [node, get_run, hi, e] at e'

theorem sum_adds (h : m.Fine pts) (t) : Adds pts m (m.sum t).2 1 := by simp only [sum]; exact node_adds h ..
theorem sum_val (m : Prog) (t : List (ℕ × Fp)) : (m.sum t).2.Val (m.sum t).1 fun ys => (t.map fun z => z.2 * m.val ys z.1).sum := by
  refine ⟨Nat.lt_succ_self _, fun ys => ?_⟩
  simp only [sum, node, Wv.run, le_refl, lt_add_one, and_self, if_true]
  induction t with
  | nil => rfl
  | cons z t ih => by_cases e : z.2 = 0 <;> simp_all
theorem sum_ready {t : List (ℕ × Fp)} (h : ∀ z ∈ t, m.wait z.1 = false) : (m.sum t).2.wait (m.sum t).1 = false := by
  simp only [sum, node, Wv.run, le_refl, lt_add_one, and_self, if_true, List.any_eq_false]
  exact fun z hz => by simp [h z (List.mem_of_mem_filter hz)]

theorem lanes_adds (h : m.Fine pts) {l : List (Wv × By)} (e : (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len = n) : Adds pts m (m.lanes l).2 n :=
  e ▸ node_adds h ..
theorem lanes_has (m : Prog) {l : List (Wv × By)} (e : (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len = n) : (m.lanes l).2.Has (m.lanes l).1 n
    fun ys i => (l.map fun z => z.2.lane m.kept ys i * m.val ys (z.1.get m.lists i)).sum := e ▸ node_has ..
theorem lanes_ready {l : List (Wv × By)} (h : ∀ z ∈ l, (∀ n, z.2.reads n = none) ∧ ¬ m.Waits z.1) : ¬ (m.lanes l).2.Waits (m.lanes l).1 :=
  node_ready _ _ _ (List.any_eq_false.2 fun z hz => by simp [(h z hz).1, (h z hz).2])
theorem combine_has (hx : m.Has x n fx) (hy : m.Has y n fy) (a b : Fp) :
    (m.combine x a y b).2.Has (m.combine x a y b).1 n fun ys i => a * fx ys i + b * fy ys i :=
  (lanes_has m (l := [(x, .num a), (y, .num b)]) hx.len).congr fun ys i hi => by simp [By.lane, (hx.val i hi).2, (hy.val i hi).2]
theorem combine_ready (hx : ¬ m.Waits x) (hy : ¬ m.Waits y) (a b : Fp) : ¬ (m.combine x a y b).2.Waits (m.combine x a y b).1 :=
  lanes_ready (by simp [By.reads, hx, hy])
theorem map_adds (h : m.Fine pts) (hx : x.len = n) (p : Mapping) : Adds pts m (m.map x p).2 n := hx ▸ node_adds h ..
theorem map_ready (hx : ¬ m.Waits x) (p : Mapping) : ¬ (m.map x p).2.Waits (m.map x p).1 := node_ready _ _ _ (by simpa using hx)
theorem apply_congr (p : Mapping) {a b : ℕ → Fp} (e : ∀ i < n, a i = b i) {i : ℕ} (hi : i < n) : p.apply n a i = p.apply n b i := by
  unfold Mapping.apply
  split
  · next h =>
    have fits (s : ℕ) (hs : p.size = s) (j : ℕ) (hj : j < s) : a (s * (i / s) + j) = b (s * (i / s) + j) := by
      rw [hs] at h
      have e1 : n - n % s = s * (n / s) := by have := Nat.div_add_mod n s; omega
      have : i / s + 1 ≤ n / s := Nat.div_lt_of_lt_mul (e1 ▸ h)
      have := Nat.mul_le_mul_left s this
      rw [mul_add] at this
      exact e _ (by omega)
    cases p <;> simp only [Mapping.whole, Mapping.size, slot]
    · congr 1; funext j; exact fits 256 rfl _ (by omega)
    · congr 1; funext j; exact fits 256 rfl _ j.isLt
    · exact sum_congr rfl fun j _ => by rw [fits 11264 rfl _ j.isLt]
    · exact sum_congr rfl fun j hj => by rw [fits 128 rfl _ (mem_range.1 (mem_filter.1 hj).1)]
  · exact e i hi
theorem map_has (hx : m.Has x n f) (p : Mapping) : (m.map x p).2.Has (m.map x p).1 n fun ys => p.apply n (f ys) := by
  obtain rfl := hx.len
  exact (node_has ..).congr fun ys i hi => apply_congr p (fun j hj => (hx.val j hj).2 ys) hi

theorem claim_grows (m : Prog) (x y v n per less mk) : m.Grows (m.claim x y v n per less mk).2 0 :=
  { Grows.refl m 0 with claims := List.prefix_append _ _ }
theorem block_lt {per k j : ℕ} (hk : k < n) (hj : j < per) : per * k + j < per * n := by
  have := Nat.mul_le_mul_left per (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at this; omega
theorem claim_fine {per : ℕ} (h : m.Fine pts) (hx : m.Has x (per * n) fx) (hy : m.Has y (per * n) fy) (hv : m.Has v n f) (less mk) :
    (m.claim x y v n per less mk).2.Fine pts := by
  refine { h with claims := fun c hc => ?_, shown := h.shown.trans (by simp [claim, count]) }
  rcases List.mem_append.1 hc with hc | hc
  · exact h.claims c hc
  · simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    refine ⟨fun p hp => ?_, fun w hw => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      exact ⟨(hx.val _ (block_lt hk hj)).1, (hy.val _ (block_lt hk hj)).1⟩
    · rw [if_neg (by rw [hv.len]; omega)] at hw
      cases hw; exact (hv.val k hk).1
theorem claim_board {per : ℕ} (hx : m.Has x (per * n) fx) (hy : m.Has y (per * n) fy) (hv : m.Has v n f) (less mk) :
    (m.claim x y v n per less mk).2.board ys = m.board ys ++ (List.range n).map fun k =>
      ((List.range per).map fun j => (fx ys (per * k + j), fy ys (per * k + j)), if less then -f ys k else f ys k) := by
  simp only [board, claim, List.map_append, List.map_map]
  refine congrArg₂ _ rfl (List.map_congr_left fun k hk => ?_)
  have hk := List.mem_range.1 hk
  simp only [Function.comp_def, List.map_map, added, if_neg (show v.len ≠ 0 by rw [hv.len]; omega), (hv.val k hk).2]
  exact congrArg (·, _) (List.map_congr_left fun j hj => by
    rw [(hx.val _ (block_lt hk (List.mem_range.1 hj))).2, (hy.val _ (block_lt hk (List.mem_range.1 hj))).2])
theorem has_none (m : Prog) (f) : m.Has ⟨0, 0, 1, 0⟩ (0 * n) f := ⟨by simp, fun e => absurd rfl e, by simp⟩
def lanesOf (o : Option Bool) (n per : ℕ) (fx fy f : ℕ → Fp) : List (Relation Fp) :=
  (List.range n).map fun k => ⟨(List.range per).map fun j => (fx (per * k + j), fy (per * k + j)), f k, o⟩
theorem masks_lanes (o n per fx fy f c) : masksAt pts (lanesOf o n per fx fy f) c =
    ((List.range n).map fun i => o.elim 0 fun b => pts b (c b + i), fun b => if o = some b then c b + n else c b) := by
  rw [masks_same (o := o) (by simp only [lanesOf, List.mem_map]; rintro _ ⟨_, _, rfl⟩; rfl)]; simp [lanesOf]
theorem less_lanes (o n per fx fy f c) : List.zipWith (fun c r => (c.pairs, c.v - r)) (lanesOf o n per fx fy f)
    (masksAt pts (lanesOf o n per fx fy f) c).1 = (List.range n).map fun k =>
      ((List.range per).map fun j => (fx (per * k + j), fy (per * k + j)), f k - o.elim 0 fun b => pts b (c b + k)) := by
  rw [masks_lanes, lanesOf, List.zipWith_map, List.zipWith_self]
theorem reply_lanes (o n per fx fy f) : reply pts ys m (lanesOf o n per fx fy f) = (List.range n).map fun i =>
    (ys (m.count + i), (o.elim 0 fun b => pts b (m.taken b + i)) + ys (m.count + i)) := by
  rw [reply, masks_lanes]
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem shows_calls (h : m.Fine pts) (hv : m.Has v n f) : m.Grows (m.shows v).2 0 ∧ (m.shows v).2.Fine pts ∧
    (m.shows v).1 = (m.count, m.count + n) ∧ ∀ ys, Boards pts ys m (m.shows v).2 (lanesOf none n 0 0 0 (f ys)) := by
  obtain rfl := hv.len
  refine ⟨claim_grows .., claim_fine h (has_none m 0) (has_none m 0) hv .., rfl, fun ys => ⟨?_, by rw [masks_lanes]; rfl⟩⟩
  rw [shows, claim_board (has_none m 0) (has_none m 0) hv, less_lanes]
  simp
theorem unmasked_calls (h : m.Fine pts) (hv : m.Has v n f) (r : ℕ × ℕ) : Adds pts m (m.unmasked v r).2 n ∧
    (m.unmasked v r).2.Has (m.unmasked v r).1 n fun ys i => f ys i + ys (r.1 + i) :=
  ⟨lanes_adds h hv.len, (lanes_has m (l := [(v, .one), (Wv.rep m.one v.len, .shown r.1)]) hv.len).congr fun ys i hi => by
    have e : (Wv.rep m.one v.len).get m.lists i = m.one := by simp [Wv.get, Wv.rep]
    simp [By.lane, By.one, (hv.val i hi).2, e, h.val_one.2]⟩
theorem Has.spend (h : m.Has v n f) (w : Wv) : (m.spend w).Has v n f := ⟨h.len, h.listed, h.val⟩
theorem showLess_calls {per : ℕ} {w : Wv} (h : (m.spend w).Fine pts) (hx : m.Has x (per * n) fx) (hy : m.Has y (per * n) fy)
    (hw : m.Has w n g) (n0 : 0 < n) (mk) : (m.spend w).Grows (m.showLess x y none w mk).2 0 ∧ (m.showLess x y none w mk).2.Fine pts ∧
    (m.showLess x y none w mk).1 = (m.count, m.count + n) ∧
    ∀ ys, Boards pts ys (m.spend w) (m.showLess x y none w mk).2 (lanesOf none n per (fx ys) (fy ys) (-g ys)) := by
  have e : m.showLess x y none w mk = (m.spend w).claim x y w n per true mk := by
    simp only [showLess, hw.len, hx.len, if_neg n0.ne', Nat.mul_div_cancel _ n0, spend]
  rw [e]
  refine ⟨claim_grows .., claim_fine h (hx.spend w) (hy.spend w) (hw.spend w) .., rfl, fun ys => ⟨?_, by rw [masks_lanes]; rfl⟩⟩
  rw [claim_board (hx.spend w) (hy.spend w) (hw.spend w), less_lanes]
  simp
theorem take_spend (h : m.Fine pts) {b : Bool} (t : m.PreTake b n) :
    m.Grows ((m.take b n).2.spend (m.take b n).1) 0 ∧ ((m.take b n).2.spend (m.take b n).1).Fine pts := by
  have mem (w : ℕ) : w ∈ ((m.take b n).2.spend (m.take b n).1).used ↔ w ∈ m.used ∨ ∃ i < n, m.first b + m.taken b + i = w := by
    simp [spend, take, get_run]; rfl
  have up (c : Bool) : m.taken c ≤ Function.update m.taken b (m.taken b + n) c := by
    by_cases e : c = b <;> simp [e]
  refine ⟨{ Grows.refl m 0 with taken := up, used := fun w hw => ?_ }, { h with taken := fun c => ?_, unused := fun c k h1 h2 hw => ?_ }⟩
  · exact ((mem w).1 hw).imp id fun ⟨i, hi, e⟩ => ⟨b, m.taken b + i, by omega, by simp [spend, take, hi], by omega⟩
  · by_cases e : c = b
    · subst e; simpa [spend, take, PreTake] using t
    · simpa [spend, take, e] using h.taken c
  · rcases (mem _).1 hw with a | ⟨i, hi, e⟩
    · exact h.unused c k ((up c).trans h1) h2 a
    · have t : m.taken b + n ≤ m.dealt b := t
      cases b <;> cases c <;> simp [spend, take, first] at * <;> omega
theorem masked_aux {per : ℕ} {b : Bool} {o : Option Wv} (h : m.Fine pts) (t : m.PreTake b n) (hx : m.Has x (per * n) fx)
    (hy : m.Has y (per * n) fy) (hv : o.elim (f = 0) fun v => m.Has v n f) (p : n = 0 → per = 0) :
    m.Grows (m.masked b n x y o).2 (2 * n) ∧ (m.masked b n x y o).2.Fine pts ∧
    (m.masked b n x y o).1.2 = ((m.taken b, m.taken b + n), m.count, m.count + n) ∧
    (m.masked b n x y o).2.Has (m.masked b n x y o).1.1 n (fun ys i => pts b (m.taken b + i) + ys (m.count + i)) ∧
    ∀ ys, Boards pts ys m (m.masked b n x y o).2 (lanesOf b n per (fx ys) (fy ys) (f ys)) := by
  obtain ⟨g1, f1⟩ := take_spend h t
  have hw := ((h.has_dealt b t).1).grows g1
  have b1 (ys) : ((m.take b n).2.spend (m.take b n).1).board ys = m.board ys := rfl
  have ep : (if n = 0 then 0 else x.len / n) = per := by
    split
    · next e => exact (p e).symm
    · rw [hx.len, Nat.mul_div_cancel _ (by omega)]
  have tk (c) : Function.update m.taken b (m.taken b + n) = (masksAt pts c m.taken).2 → ∀ {q : Prog},
    q.taken = Function.update m.taken b (m.taken b + n) → q.taken = (masksAt pts c m.taken).2 := fun e _ e' => e'.trans e
  have up (ys) : Function.update m.taken b (m.taken b + n) = (masksAt pts (lanesOf b n per (fx ys) (fy ys) (f ys)) m.taken).2 := by
    rw [masks_lanes]; funext c; cases b <;> cases c <;> simp
  set m1 := (m.take b n).2.spend (m.take b n).1
  set w := Wv.run (m.first b + m.taken b) n
  have key : ∃ s : (ℕ × ℕ) × Prog, (m.take b n).2.showLess x y o w (some (b, m.taken b)) = s ∧ m1.Grows s.2 n ∧ s.2.Fine pts ∧
      s.1 = (m.count, m.count + n) ∧ ∀ ys, Boards pts ys m s.2 (lanesOf b n per (fx ys) (fy ys) (f ys)) := by
    cases o with
    | none =>
      obtain rfl : f = 0 := hv
      refine ⟨m1.claim x y w n per true (some (b, m.taken b)), ep ▸ rfl, (claim_grows ..).mono (by omega),
        claim_fine f1 (hx.grows g1) (hy.grows g1) hw .., rfl, fun ys => ⟨?_, tk _ (up ys) rfl⟩⟩
      rw [claim_board (hx.grows g1) (hy.grows g1) hw, less_lanes, b1]
      simp [after]
    | some v =>
      have hv : m1.Has v n f := Has.grows hv g1
      have a : Adds pts m1 (m1.combine v 1 w (-1)).2 n := lanes_adds (l := [(v, .num 1), (w, .num (-1))]) f1 hv.len
      have c := combine_has hv hw 1 (-1)
      have hx := (hx.grows g1).grows a.grows
      have hy := (hy.grows g1).grows a.grows
      refine ⟨(m1.combine v 1 w (-1)).2.claim x y (m1.combine v 1 w (-1)).1 n per false (some (b, m.taken b)), ep ▸ rfl,
        a.grows.trans (claim_grows ..), claim_fine a.fine hx hy c .., rfl, fun ys => ⟨?_, tk _ (up ys) rfl⟩⟩
      rw [claim_board hx hy c, less_lanes, (a.boards f1 ys).1, b1]
      simp [after, sub_eq_add_neg]
  obtain ⟨s, e, g2, f2, e1, bd⟩ := key
  have e' : m.masked b n x y o = (((s.2.unmasked w s.1).1, (m.taken b, m.taken b + n), s.1), (s.2.unmasked w s.1).2) := by
    rw [← e]; simp [masked, take, w]
  obtain ⟨a, hu⟩ := unmasked_calls f2 (hw.grows g2) s.1
  rw [e']
  exact ⟨((g1.trans g2).trans a.grows).mono (by omega), a.fine, by rw [e1], hu.congr fun ys i _ => by rw [e1]; rfl,
    fun ys => by simpa using (bd ys).trans (a.boards f2 ys)⟩
theorem masked_calls {per : ℕ} {b : Bool} {o : Option Wv} (h : m.Fine pts) (t : m.PreTake b n) (hx : m.Has x (per * n) fx)
    (hy : m.Has y (per * n) fy) (hv : o.elim (f = 0) fun v => m.Has v n f) :
    m.Grows (m.masked b n x y o).2 (2 * n) ∧ (m.masked b n x y o).2.Fine pts ∧
    (m.masked b n x y o).1.2 = ((m.taken b, m.taken b + n), m.count, m.count + n) ∧
    (m.masked b n x y o).2.Has (m.masked b n x y o).1.1 n (fun ys i => pts b (m.taken b + i) + ys (m.count + i)) ∧
    ∀ ys, Boards pts ys m (m.masked b n x y o).2 (lanesOf b n per (fx ys) (fy ys) (f ys)) := by
  by_cases z : n = 0
  · subst z; exact masked_aux (per := 0) h t hx hy hv fun _ => rfl
  · exact masked_aux h t hx hy hv fun e => absurd e z
theorem Boards.masked {b : Bool} {P : Pairs Fp} {u : ℕ → Fp} {c : List (Relation Fp)} (h : Boards pts ys m m' c)
    (e : c = (List.range n).map fun i => ⟨P.map fun x => (x.1 i, x.2 i), u i, some b⟩) :
    Steps pts ys m m' [maskedOpen b n P u] [.done (below n fun i => pts b (m.taken b + i) + ys (m.count + i))] := by
  have f : (maskedOpen b n P u).first = c := e.symm
  refine steps_one.2 ⟨trivial, f ▸ h, congrArg Program.done (funext fun i => ?_)⟩
  rw [f, reply, masks_same (o := some b) (by simp only [e, List.mem_map]; rintro _ ⟨_, _, rfl⟩; rfl)]
  by_cases hi : i < n <;> simp [below, hi, e]
theorem Boards.tell {P : Pairs Fp} {u : ℕ → Fp} {c : List (Relation Fp)} (h : Boards pts ys m m' c)
    (e : c = (List.range n).map fun i => ⟨P.map fun x => (x.1 i, x.2 i), u i, none⟩) :
    Steps pts ys m m' [reveal n P u] [.done (below n (after m.count ys))] := by
  have f : (reveal n P u).first = c := e.symm
  refine steps_one.2 ⟨trivial, f ▸ h, congrArg Program.done (funext fun i => ?_)⟩
  rw [f, reply, masks_same (o := none) (by simp only [e, List.mem_map]; rintro _ ⟨_, _, rfl⟩; rfl)]
  by_cases hi : i < n <;> simp [below, after, hi, e]
theorem times_calls (h : m.Fine pts) (t : m.PreTake false n) (hx : m.Has x n fx) (hy : m.Has y n fy) :
    m.Grows (m.times x y).2 (2 * n) ∧ (m.times x y).2.Fine pts ∧
    (m.times x y).2.Has (m.times x y).1 n (fun ys => below n fun i => pts false (m.taken false + i) + ys (m.count + i)) ∧
    ∀ ys, Steps pts ys m (m.times x y).2 [mulShared n (fx ys) (fy ys)]
      [.done (below n fun i => pts false (m.taken false + i) + ys (m.count + i))] := by
  obtain rfl := hx.len
  obtain ⟨a, b, -, c, d⟩ := masked_calls (per := 1) (o := none) (f := 0) h t ((one_mul x.len).symm ▸ hx) ((one_mul x.len).symm ▸ hy) rfl
  exact ⟨a, b, c.congr fun _ _ hi => by simp [below, hi], fun ys => (d ys).masked (by simp [lanesOf])⟩
end Refine.MoulinMajorityFull.Prog
