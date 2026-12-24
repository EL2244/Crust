import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
open Moulin moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open moulin_majority_full.program (Program)
open Classical
variable {pts : Bool → ℕ → Fp} {c c' c'' : program.Program} {m m' m'' : Prog} {n k k' : ℕ}

abbrev Low := List (Fp × Fp) × Fp
structure Wired (c : program.Program) (m : Prog) (w : program.Wires) (n : ℕ) (f : ℕ → Fp) : Prop where
  (isW : IsW c w (wv w)) (has : m.Has (wv w) n fun _ => f) (ready : ¬ m.Waits (wv w))
structure Did (pts : Bool → ℕ → Fp) (c : program.Program) (m : Prog) (c' : program.Program) (m' : Prog) (k : ℕ) (L : List Low) (a b : ℕ) : Prop where
  went : Went pts c m c' m' k
  board : ∀ ys, m'.board ys = m.board ys ++ L
  taken : m'.taken false = m.taken false + a ∧ m'.taken true = m.taken true + b
  count : m'.count = m.count + L.length ∧ L.length ≤ k
  products : m'.products ≤ m.products + k
def Space (m : Prog) (k : ℕ) : Prop := m.Fits k ∧ m.count + k < 2 ^ 31 ∧ m.products + k < 2 ^ 32

theorem Wired.went {w f} (h : Wired c m w n f) (g : Went pts c m c' m' k) : Wired c' m' w n f :=
  ⟨h.isW.ext g.ext, h.has.grows g.grows, h.has.ready g.grows h.ready⟩
theorem Wired.of_holds {w f} (h : Circ.Holds m w n fun _ => f) (c : program.Program) : Wired c m w n f := ⟨h.isW c, h.has, h.ready⟩
theorem Wired.len {w f} (h : Wired c m w n f) : (wv w).len = n := h.has.len
theorem Did.refl (h : Is c m) (f : m.Fine pts) (k : ℕ) : Did pts c m c m k [] 0 0 :=
  ⟨(Added.refl h f k).went, fun _ => by simp, ⟨rfl, rfl⟩, ⟨rfl, by simp⟩, by omega⟩
theorem Did.trans {L L' a a' b b'} (h : Did pts c m c' m' k L a b) (h' : Did pts c' m' c'' m'' k' L' a' b') :
    Did pts c m c'' m'' (k + k') (L ++ L') (a + a') (b + b') :=
  ⟨h.went.trans h'.went, fun ys => by rw [h'.board, h.board, List.append_assoc],
    ⟨by rw [h'.taken.1, h.taken.1, Nat.add_assoc], by rw [h'.taken.2, h.taken.2, Nat.add_assoc]⟩,
    ⟨by rw [h'.count.1, h.count.1, List.length_append, Nat.add_assoc], by
      have := h.count.2; have := h'.count.2; rw [List.length_append]; omega⟩,
    by have := h.products; have := h'.products; omega⟩
theorem Did.mono {L a b} (h : Did pts c m c' m' k L a b) (e : k ≤ k') : Did pts c m c' m' k' L a b :=
  ⟨h.went.mono e, h.board, h.taken, ⟨h.count.1, h.count.2.trans e⟩, by have := h.products; omega⟩
theorem Did.cast {L L' a a' b b'} (h : Did pts c m c' m' k L a b) (e : k ≤ k') (eL : L = L') (ea : a = a') (eb : b = b') :
    Did pts c m c' m' k' L' a' b' := eL ▸ ea ▸ eb ▸ h.mono e
theorem Did.of_adds (f : m.Fine pts) (h : Added pts c m c' m' k) : Did pts c m c' m' k [] 0 0 :=
  ⟨h.went, fun ys => by simpa using (h.adds.boards f ys).1, ⟨by rw [h.adds.quiet.2]; rfl, by rw [h.adds.quiet.2]; rfl⟩,
    ⟨h.adds.quiet.count, by simp⟩, by rw [Prog.products, h.adds.quiet.1]; exact Nat.le_add_right ..⟩
theorem Space.mono (h : Space m k) (e : k' ≤ k) : Space m k' := ⟨h.1.mono e, by have := h.2.1; omega, by have := h.2.2; omega⟩
theorem Space.after {L a b} (h : Space m (k + k')) (g : Did pts c m c' m' k L a b) : Space m' k' :=
  ⟨h.1.after g.went.grows, by have := h.2.1; have := g.count; omega, by have := h.2.2; have := g.products; omega⟩
theorem Space.rest {L a b K} (h : Space m K) (g : Did pts c m c' m' k L a b) (e : k + k' ≤ K) : Space m' k' := (h.mono e).after g

theorem lane_spec (h : Is c m) (f : m.Fine pts) {w : program.Wires} {g : ℕ → Fp} (hw : Wired c m w n g) {b : program.By} {a : Fp}
    (hb : IsBy b (.num a)) (fit : m.Fits n) (s : Slice (program.Wires × program.By)) (hs : s.val = [(w, b)]) :
    c.lanes s ⦃ r => ∃ m', Did pts c m r.2 m' n [] 0 0 ∧ m'.kept = m.kept ∧ Circ.Holds m' r.1 n fun _ i => a * g i ⦄ := by
  refine spec_mono (lanes_spec h s (by simp [hs]) [(wv w, .num a)] (by rw [hs]; exact .cons ⟨hw.isW, hb⟩ .nil)
    ⟨by simp, by show m.wires + (wv w).len < _; rw [hw.len]; exact fit.1, by simp [By.reads, hw.has.made]⟩ (by simp)) ?_
  rintro ⟨r, c1⟩ ⟨i1, w1, e1⟩
  have hl : (([(wv w, By.num a)] : List (Wv × By)).headD (⟨0, 0, 0, 0⟩, .one)).1.len = n := hw.len
  refine ⟨_, .of_adds f ⟨i1, e1, lanes_adds f hl⟩, rfl, ?_⟩
  have e : wv r = (m.lanes [(wv w, .num a)]).1 := w1.1.symm
  refine ⟨by rw [e]; rfl, e ▸ (lanes_has m hl).congr fun ys i hi => by simp [By.lane, (hw.has.val i hi).2],
    e ▸ lanes_ready (by simp [By.reads, hw.ready])⟩

theorem mask_spec (h : Is c m) (f : m.Fine pts) (kd : program.Dealt) (len : Usize) {per : ℕ} {x y : program.Wires} {fx fy fv : ℕ → Fp}
    (hx : Wired c m x (per * len.val) fx) (hy : Wired c m y (per * len.val) fy) (o : Option program.Wires)
    (hv : match o with | none => fv = 0 | some v => Wired c m v len.val fv) (l0 : 0 < len.val)
    (t : m.PreTake (dealtKind kd) len.val) (sp : Space m ((per + 2) * len.val)) :
    c.masked kd len (Array.make 2#usize [x, y]) o ⦃ r => ∃ m', Did pts c m r.2 m' ((per + 2) * len.val)
      ((List.range len.val).map fun j => ((List.range per).map fun e => (fx (per * j + e), fy (per * j + e)),
        fv j - pts (dealtKind kd) (m.taken (dealtKind kd) + j)))
      (if dealtKind kd then 0 else len.val) (if dealtKind kd then len.val else 0) ∧ m'.kept = m.kept ∧
      (∃ B, wv r.1.values = Wv.run B len.val) ∧ m'.Has (wv r.1.values) len.val
        fun ys i => pts (dealtKind kd) (m.taken (dealtKind kd) + i) + ys (m.count + i) ⦄ := by
  have hv' : (o.map wv).elim ((fun _ : Ys => fv) = 0) fun v => m.Has v len.val fun _ => fv := by
    cases o with
    | none => exact funext fun _ => hv
    | some v => exact hv.has
  obtain ⟨g, f', -, v, s⟩ := masked_calls (b := dealtKind kd) f t hx.has hy.has hv'
  have e2 : (per + 2) * len.val = per * len.val + 2 * len.val := by ring
  have sp1 := sp.1.1; have sp2 := sp.2.1; have sp3 := sp.2.2
  have hu : ∀ i < len.val, m.first (dealtKind kd) + m.taken (dealtKind kd) + i < m.one ∧
      m.first (dealtKind kd) + m.taken (dealtKind kd) + i ∉ m.used := fun i hi => by
    have t' : m.taken (dealtKind kd) + len.val ≤ m.dealt (dealtKind kd) := t
    refine ⟨?_, by rw [add_assoc]; exact f.unused _ _ (by omega) (by omega)⟩
    unfold Prog.first Prog.one
    cases hd : dealtKind kd <;> rw [hd] at t' <;> simp <;> omega
  refine spec_mono (masked_spec h kd len _ o (o.map wv) (d := x) (vx := wv x) (vy := wv y) hx.isW hy.isW ?_ t
    ⟨hx.len.trans hy.len.symm, ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
    ⟨hx.has.made, hy.has.made, (none_ready m).1, hx.ready, hy.ready, (none_ready m).2⟩ ?_
    (by show m.wires + _ < _; omega) (by omega) ⟨by omega, by rw [hx.len]; omega⟩) ?_
  · cases o with
    | none => exact .none
    | some v => exact .some hv.isW
  · show (wv x).len = (if len.val = 0 then 0 else (wv x).len / len.val) * len.val
    rw [if_neg l0.ne', hx.len, Nat.mul_div_cancel _ l0]
  · simpa [Prog.take, get_run] using hu i hi
  · simpa [Prog.take, get_run] using e
  · cases o with
    | none => simp
    | some v => intro z hz; cases hz; exact ⟨hv.len, hv.has.made, hv.ready⟩
  rintro ⟨r, c1⟩ ⟨i1, w1, e1⟩
  have e : wv r.values = (m.masked (dealtKind kd) len.val (wv x) (wv y) (o.map wv)).1.1 := w1.1.1.symm
  have b (ys : Ys) := (s ys).1
  have tk := (s 0).2
  simp only [less_lanes] at b
  rw [masks_lanes] at tk
  have cnt := (s 0).count
  refine ⟨_, ⟨⟨i1, e1, g.mono (by omega), f'⟩, b, ?_, ⟨by simpa [lanesOf] using cnt, by simp; omega⟩, ?_⟩, ?_, ?_, e ▸ v⟩
  · rw [tk]; cases dealtKind kd <;> simp
  · have p (z : Prog) : z.products = ((z.board 0).map (·.1.length)).sum := by simp [Prog.products, Prog.board, Function.comp_def]
    rw [p, p m, b, List.map_append, List.sum_append]
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.mul_comm len.val]; omega
  · cases o <;> rfl
  · rw [e]; cases o <;> exact ⟨_, by simp [Prog.masked, Prog.unmasked, Prog.lanes, Prog.node, Prog.take, Wv.run]; rfl⟩
end Refine.MoulinMajorityFull.PackedRun
