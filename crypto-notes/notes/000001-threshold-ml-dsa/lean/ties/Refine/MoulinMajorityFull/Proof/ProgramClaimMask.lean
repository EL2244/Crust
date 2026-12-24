import Refine.MoulinMajorityFull.Proof.ProgramClaim
import Refine.MoulinMajorityFull.Proof.ProgramDep
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Claim
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull Refine.MoulinMajorityFull.Prog
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem take_ready (h : Is c m) {b : Bool} {n : ℕ} (pt : m.PreTake b n) :
    m.Made (m.take b n).1 ∧ ¬ m.Waits (m.take b n).1 ∧ ∀ i < n, (m.take b n).1.get m.lists i < m.one := by
  have hw := h.wires.2
  have hlt : ∀ i < n, (m.take b n).1.get m.lists i < m.one := by
    intro i hi
    unfold PreTake at pt
    cases b <;> simp [Prog.take, Wv.run, Wv.get, Prog.first, Prog.one] <;> omega
  refine ⟨fun i hi => (hlt i (by simpa [Prog.take, Wv.run] using hi)).trans hw, fun ⟨i, hi, e⟩ => ?_, hlt⟩
  have := Vec.wait_dealt h (hlt i (by simpa [Prog.take, Wv.run] using hi)).le
  rw [this] at e; cases e
theorem take_len (b : Bool) (n : ℕ) : (m.take b n).1.len = n := rfl
theorem take_taken (b : Bool) (n : ℕ) : (m.take b n).2.taken b = m.taken b + n := by simp [Prog.take]
theorem showLess_wires (x y : Wv) (o : Option Wv) (masks : Wv) (mk : Option (Bool × ℕ)) :
    (m.showLess x y o masks mk).2.wires = m.wires + o.elim 0 fun v => v.len := by
  cases o <;> simp [Prog.showLess, Prog.claim, Prog.combine, Prog.lanes, Prog.node]
theorem showLess_taken (x y : Wv) (o : Option Wv) (masks : Wv) (mk : Option (Bool × ℕ)) :
    (m.showLess x y o masks mk).2.taken = m.taken := by
  cases o <;> simp [Prog.showLess, Prog.claim, Prog.combine, Prog.lanes, Prog.node]
theorem showLess_lists (x y : Wv) (o : Option Wv) (masks : Wv) (mk : Option (Bool × ℕ)) :
    (m.showLess x y o masks mk).2.lists = m.lists := by
  cases o <;> simp [Prog.showLess, Prog.claim, Prog.combine, Prog.lanes, Prog.node]
theorem showLess_one (x y : Wv) (o : Option Wv) (masks : Wv) (mk : Option (Bool × ℕ)) :
    (m.showLess x y o masks mk).2.one = m.one := by
  cases o <;> simp [Prog.showLess, Prog.claim, Prog.combine, Prog.lanes, Prog.node, Prog.one]

theorem masked_gen (h : Is c m) (k : program.Dealt) (n : Usize) (a : Array program.Wires 2#usize) {vx vy : Wv}
    (o : Option program.Wires) (ov : Option Wv) {d : program.Wires} (hx : IsW c (a.val.getD 0 d) vx)
    (hy : IsW c (a.val.getD 1 d) vy) (ho : Option.Rel (IsW c) o ov) (pt : m.PreTake (dealtKind k) n.val)
    (pre : m.PreShowLess vx vy (m.take (dealtKind k) n.val).1) (hc : m.PreClaim vx vy ⟨0, 0, 1, 0⟩)
    (hv : ∀ v ∈ ov, v.len = n.val ∧ m.Made v ∧ ¬ m.Waits v) (hr : m.PreNode (n.val + ov.elim 0 fun v => v.len))
    (hs : m.count < 2 ^ 31) (hq : m.count + n.val < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.masked k n a o ⦃ r => Is r.2 (m.masked (dealtKind k) n.val vx vy ov).2 ∧ IsMasked r.2 r.1 (m.masked (dealtKind k) n.val vx vy ov).1 ∧
      Ext c r.2 ⦄ := by
  unfold program.Program.masked
  obtain ⟨hmr, hmw, hlt⟩ := take_ready h pt
  step with Vec.take_spec h k n pt as ⟨masks, c1, hc1, hm1, he1⟩
  have em : (m.take (dealtKind k) n.val).1 = wv masks := hm1.1
  have hx1 : IsW c1 (a.val.getD 0 masks) vx := by
    rw [Vec.getD_two _ _ _ (by omega)] at hx ⊢; exact hx.ext he1
  have hy1 : IsW c1 (a.val.getD 1 masks) vy := by
    rw [Vec.getD_two _ _ _ (by omega)] at hy ⊢; exact hy.ext he1
  have ho1 : Option.Rel (IsW c1) o ov := by
    cases ho with
    | none => exact .none
    | some hw => exact .some (hw.ext he1)
  have hml : (m.take (dealtKind k) n.val).1.len = n.val := rfl
  have hpc : (m.take (dealtKind k) n.val).2.PreClaim vx vy (m.take (dealtKind k) n.val).1 :=
    ⟨hc.1, hc.2.1, hmr, hc.2.2.2.1, hc.2.2.2.2.1, hmw⟩
  have hv1 : ∀ v ∈ ov, v.len = (m.take (dealtKind k) n.val).1.len ∧ (m.take (dealtKind k) n.val).2.Made v ∧
      ¬ (m.take (dealtKind k) n.val).2.Waits v :=
    fun v hvv => by rw [hml]; exact hv v hvv
  have hr1 : (m.take (dealtKind k) n.val).2.PreNode (m.take (dealtKind k) n.val).1.len := by
    show m.wires + _ < _; rw [hml]; have := hr; unfold PreNode at this; omega
  step with show_less_spec hc1 a o ov hx1 hy1 hm1 ho1 pre hpc hv1 hr1 (some (dealtKind k, m.taken (dealtKind k)))
    (by rw [hml]; exact hq) as ⟨s, c2, hc2, hp2, he2⟩
  have hcnt := count_showLess (m := (m.take (dealtKind k) n.val).2) vx vy ov (m.take (dealtKind k) n.val).1
    (some (dealtKind k, m.taken (dealtKind k)))
  have hps : s.start.val = m.count ∧ s.end.val = m.count + n.val := by
    rw [hp2.1, hp2.2, hcnt.1]; exact ⟨rfl, rfl⟩
  have hw2 := showLess_wires (m := (m.take (dealtKind k) n.val).2) vx vy ov (m.take (dealtKind k) n.val).1
    (some (dealtKind k, m.taken (dealtKind k)))
  have ho2 := showLess_one (m := (m.take (dealtKind k) n.val).2) vx vy ov (m.take (dealtKind k) n.val).1
    (some (dealtKind k, m.taken (dealtKind k)))
  have ht2 := showLess_taken (m := (m.take (dealtKind k) n.val).2) vx vy ov (m.take (dealtKind k) n.val).1
    (some (dealtKind k, m.taken (dealtKind k)))
  have hidx : ∀ kk : program.Dealt, kk.index = ok (if dealtKind kk then 1#usize else 0#usize) := by
    intro kk; cases kk <;> rfl
  rw [hidx k]
  simp only [bind_tc_ok]
  have hwone : m.one < m.wires := h.wires.2
  have hm2 : IsW c2 masks (m.take (dealtKind k) n.val).1 := hm1.ext he2
  have pre2 : ((m.take (dealtKind k) n.val).2.showLess vx vy ov (m.take (dealtKind k) n.val).1
      (some (dealtKind k, m.taken (dealtKind k)))).2.PreLanes
      [((m.take (dealtKind k) n.val).1, .one), (Wv.rep ((m.take (dealtKind k) n.val).2.showLess vx vy ov (m.take (dealtKind k) n.val).1
        (some (dealtKind k, m.taken (dealtKind k)))).2.one (m.take (dealtKind k) n.val).1.len, .shown s.start.val)] := by
    have hrr := hr; unfold PreNode at hrr
    refine ⟨by simp, ?_, fun z hz => ?_⟩
    · show _ + _ < _; rw [hw2]; simp only [hml]; change m.wires + _ + n.val < _; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · refine ⟨rfl, fun i hi => ?_, fun e he => by simp [By.one, By.reads] at he⟩
        dsimp only at hi ⊢
        have := hmr i hi
        rw [hw2, showLess_lists]; change Wv.get m.lists _ i < m.wires + _; omega
      · refine ⟨rfl, fun i hi => ?_, fun e he => ?_⟩
        · simp only [Wv.rep, Wv.get, ho2, if_true, zero_mul, add_zero]; rw [hw2]
          change m.one < m.wires + _; omega
        · simp only [By.reads, Wv.rep, hml] at he
          split_ifs at he with hn0
          · rw [Option.mem_some_iff] at he; rw [hcnt.2]; change _ < m.count + _; rw [hps.1] at he; omega
          · cases he
  step with Std.Array.index_usize_spec as ⟨e, he⟩
  · split <;> simp
  step with unmasked_spec hc2 hm2 s pre2 (by rw [hps.1]; exact hs) as ⟨w, c3, hc3, hw3, he3⟩
  have htk := hc2.taken
  rw [ht2] at htk
  have hev : e.val = m.taken (dealtKind k) + n.val := by
    rw [he, ← take_taken (m := m) (dealtKind k) n.val]
    have hl2 : c2.taken.val.length = 2 := c2.taken.property
    cases k
    · have h0 := htk.1
      rw [List.getD_eq_getElem _ _ (by omega)] at h0
      simpa [dealtKind] using h0
    · have h1 := htk.2
      rw [List.getD_eq_getElem _ _ (by omega)] at h1
      simpa [dealtKind] using h1
  step*
  have es : (s.start.val, s.end.val) = ((m.take (dealtKind k) n.val).2.showLess vx vy ov (m.take (dealtKind k) n.val).1
      (some (dealtKind k, m.taken (dealtKind k)))).1 := Prod.ext hp2.1 hp2.2
  rw [es] at hc3 hw3
  refine ⟨hc3, ⟨hw3, ⟨?_, ?_⟩, hp2⟩, he1.trans (he2.trans he3)⟩
  · show i1.val = (m.take (dealtKind k) n.val).2.taken (dealtKind k) - n.val
    rw [i1_post, hev, take_taken]
  · show e.val = (m.take (dealtKind k) n.val).2.taken (dealtKind k)
    rw [hev, take_taken]
theorem masked_spec (h : Is c m) (k : program.Dealt) (n : Usize) (a : Array program.Wires 2#usize) {vx vy : Wv}
    (o : Option program.Wires) (ov : Option Wv) {d : program.Wires} (hx : IsW c (a.val.getD 0 d) vx) (hy : IsW c (a.val.getD 1 d) vy)
    (ho : Option.Rel (IsW c) o ov) (pt : m.PreTake (dealtKind k) n.val)
    (pre : m.PreShowLess vx vy (m.take (dealtKind k) n.val).1) (hc : m.PreClaim vx vy ⟨0, 0, 1, 0⟩)
    (hv : ∀ v ∈ ov, v.len = n.val ∧ m.Made v ∧ ¬ m.Waits v) (hr : m.PreNode (2 * n.val)) (hs : m.count < 2 ^ 31)
    (hq : m.count + n.val < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.masked k n a o ⦃ r => Is r.2 (m.masked (dealtKind k) n.val vx vy ov).2 ∧ IsMasked r.2 r.1 (m.masked (dealtKind k) n.val vx vy ov).1 ∧
      Ext c r.2 ⦄ := by
  refine masked_gen h k n a o ov hx hy ho pt pre hc hv ?_ hs hq
  have hrr := hr; unfold PreNode at hrr ⊢
  cases hov : ov with
  | none => simp; omega
  | some v => have := (hv v hov).1; simp [this]; omega
theorem times_spec (h : Is c m) {x y : program.Wires} {vx vy : Wv} (hx : IsW c x vx) (hy : IsW c y vy)
    (pt : m.PreTake false vx.len) (hu : ∀ k < vx.len, m.first false + m.taken false + k ∉ m.used) (pre : vx.len = vy.len)
    (hc : m.PreClaim vx vy ⟨0, 0, 1, 0⟩) (hr : m.PreNode vx.len) (hs : m.count < 2 ^ 31)
    (hq : m.count + vx.len < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.times x y ⦃ r => Is r.2 (m.times vx vy).2 ∧ IsW r.2 r.1 (m.times vx vy).1 ∧ Ext c r.2 ⦄ := by
  unfold program.Program.times
  step with Vec.Wires.len_spec hx as ⟨i, hi⟩
  obtain ⟨hmr, hmw, hlt⟩ := take_ready h (b := false) pt
  have pre' : m.PreShowLess vx vy (m.take false vx.len).1 := by
    refine ⟨pre, ?_, fun j hj => ⟨hlt j hj, ?_⟩, fun j hj j' hj' e => ?_⟩
    · simp only [take_len]
      by_cases h0 : vx.len = 0
      · simp [h0]
      · simp [h0, Nat.div_self (Nat.pos_of_ne_zero h0)]
    · have := hu j hj; simpa [Prog.take, Wv.run, Wv.get, Prog.first] using this
    · simp [Prog.take, Wv.run, Wv.get] at e; omega
  have hx' : IsW c ((Std.Array.make 2#usize [x, y]).val.getD 0 x) vx := by simpa using hx
  have hy' : IsW c ((Std.Array.make 2#usize [x, y]).val.getD 1 x) vy := by simpa using hy
  step with masked_gen h .Plain i (Std.Array.make 2#usize [x, y]) none none hx' hy' .none (by rw [hi]; exact pt) (by rw [hi]; exact pre')
    hc (by simp) (by rw [hi]; simpa using hr) hs (by rw [hi]; exact hq) as ⟨r, c', hc', hm', he'⟩
  rw [hi] at hc' hm'
  exact ⟨hc', hm'.1, he'⟩
theorem tie_spec (h : Is c m) {x : program.Wires} {vx : Wv} (hx : IsW c x vx) (pt : m.PreTake true vx.len)
    (hu : ∀ k < vx.len, m.first true + m.taken true + k ∉ m.used) (hv : m.Made vx ∧ ¬ m.Waits vx) (hr : m.PreNode (2 * vx.len)) (hs : m.count < 2 ^ 31)
    (hq : m.count + vx.len < 2 ^ 32 ∧ m.products + 0 < 2 ^ 32) :
    c.tie x ⦃ r => Is r.2 (m.tie vx).2 ∧ IsMasked r.2 r.1 (m.tie vx).1 ∧ Ext c r.2 ⦄ := by
  unfold program.Program.tie
  step with Vec.Wires.len_spec hx as ⟨i, hi⟩
  step with Vec.Wires.dealt_spec c ⟨0#usize, 0#usize⟩ (by simp) (by simp) as ⟨w, hw⟩
  obtain ⟨hmr, hmw, hlt⟩ := take_ready h (b := true) pt
  have pre' : m.PreShowLess ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ (m.take true vx.len).1 := by
    refine ⟨rfl, by simp, fun j hj => ⟨hlt j hj, ?_⟩, fun j hj j' hj' e => ?_⟩
    · have := hu j hj; simpa [Prog.take, Wv.run, Wv.get, Prog.first] using this
    · simp [Prog.take, Wv.run, Wv.get] at e; omega
  have hw0 : IsW c w ⟨0, 0, 1, 0⟩ := hw
  have hw' : IsW c ((Std.Array.repeat 2#usize w).val.getD 0 w) ⟨0, 0, 1, 0⟩ := by simpa using hw0
  have hw1 : IsW c ((Std.Array.repeat 2#usize w).val.getD 1 w) ⟨0, 0, 1, 0⟩ := by simpa using hw0
  have hc : m.PreClaim ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ :=
    ⟨fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp),
      fun ⟨i, hi, _⟩ => absurd hi (by simp), fun ⟨i, hi, _⟩ => absurd hi (by simp), fun ⟨i, hi, _⟩ => absurd hi (by simp)⟩
  step with masked_gen h .Kept i (Std.Array.repeat 2#usize w) (some x) (some vx) hw' hw1 (.some hx) (by rw [hi]; exact pt)
    (by rw [hi]; exact pre') hc (fun v hv' => by cases hv'; exact ⟨hi.symm, hv⟩) (by rw [hi]; simpa [two_mul] using hr) hs
    (by rw [hi]; exact hq) as ⟨r, hc', hm', he'⟩
  rw [hi] at hc' hm'
  exact ⟨hc', hm', he'⟩

end Refine.MoulinMajorityFull.Prog.Claim
