import MoulinProg.PRegs
import MoulinProg.POneHot1
/-! The packed batch: indicators, their sums by digit and by count. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (pop oh wU mU wA mA nU nA live evalC Ref CF)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem _root_.Threshold.JCode.j_pmonT.size : j_pmonT.data.size = 1248 := pmon_len.1
theorem _root_.Threshold.JCode.j_pmonT.bnd : Bnd j_pmonT.data 1644 := Bnd.of_all (by decide) pmon_len.2
theorem _root_.Threshold.JCode.j_pcutT.size : j_pcutT.data.size = 528 := (by decide +kernel : pcut.length = 528)
theorem _root_.Threshold.JCode.j_pbaseT.size : j_pbaseT.data.size = 1040 := (by decide +kernel : pbase.length = 1040)
theorem _root_.Threshold.JCode.j_pbaseT.bnd : Bnd j_pbaseT.data 64 := Bnd.of_all (by decide) pcut_lt.2
/-- The table of parities. -/
def Par8 (e : Vec) : Prop := Is e 256 fun B => pop 8 B % 2
theorem ppar_spec {e : Vec} (he : e.size = 256) : j_ppar.Does O [] [e] fun _ out => Par8 (out 0) := by
  vc_start
  vc_step 1
  vc_for ∀ k, k < b → rd e k = pop 8 k % 2
  · intro k hk; rw [show k = 0 by omega, rd_wr, if_pos ⟨rfl, by omega⟩]; rfl
  · have q1 := inv (b / 2 ^ 1) (by omega)
    have q2 := pop_step b hi_b
    have q3 : rd e (b / 2 ^ 1) ^^^ b % 2 ^ 1 = pop 8 b % 2 := by rw [q1]; exact q2
    have q4 : rd e (b / 2 ^ 1) ^^^ b % 2 ^ 1 < 2 := by omega
    vc!
    · intro k hk
      rw [rd_wr]; split
      · next c => rw [c.1]; exact q3
      · exact inv k (by omega)
    all_goals omega
  · vc
    exact ⟨by omega, inv⟩
theorem pcell_spec {m e : Vec} {n j : Nat} {f : Nat → FP} (hm : IsV m n f) (he : Par8 e) (hn : n ≤ 256) (hj : j < 256) :
    j_pcell.Does O [j] [m, e] fun r _ => r = (lsum (List.range n) fun B => if B &&& j = j then sg8 B j * f B else 0).val := by
  have sm := hm.size
  have bm : Bnd m 16291530649 := hm.bnd
  have se := he.1
  vc_start
  vc
  vc_for a ≤ 16291530649 * b ∧ (nat a : FP) = lsum (List.range b) fun B => if B &&& j = j then sg8 B j * f B else 0
  · exact ⟨by omega, rfl⟩
  · obtain ⟨i1, i2⟩ := inv
    have bx := bm b
    have ex : (nat (rd m b) : FP) = f b := by rw [hm.get (by omega), nat_val]
    have e1 : rd e b = pop 8 b % 2 := he.2 b (by omega)
    have e2 : rd e j = pop 8 j % 2 := he.2 j hj
    vc!
    all_goals
      rw [lsum_range_succ, ← i2]
      refine ⟨by omega, ?_⟩
    · rw [if_pos (by assumption), nat_add, ex, sg8, if_pos (by omega)]; grind
    · rw [if_pos (by assumption), nat_add, nat_neg (by omega), ex, sg8, if_neg (by omega)]; grind
    · rw [if_neg (by assumption)]; grind
  · obtain ⟨i1, i2⟩ := inv
    vc
    rw [h_j_redp.1]; exact val_mod i2
theorem poh_spec {d g e : Vec} {ev : Ref → FP} {o n : Nat} {m : Nat → CF} (hg : Regs g ev) (he : Par8 e) (hn : n ≤ 8) (hd : d.size = 2 ^ n)
    (hm : monsOk o (2 ^ n) m = true) : j_poh.Does O [o] [d, g, e] fun _ out => IsV (out 0) (2 ^ n) fun j => evalC ev (oh n m j) := by
  have h8 : 2 ^ n ≤ 256 := Nat.pow_le_pow_right (by decide) hn
  have ho := (mons_at hm (Nat.two_pow_pos n)).1
  have mv : ∀ B, B < 2 ^ n → rd g (rd j_pmonT.data (o + B)) = (evalC ev (m B)).val := fun B hB => by
    rw [← mon_val ev (mons_at hm hB).2 (fun x => nat (rd g x)) (by rw [hg.2.2.1]; rfl) (by rw [hg.2.2.2.1]; rfl)
      fun r hr => by rw [hg.2.2.2.2 r hr, nat_val], val_nat (hg.2.1 _)]
    exact congrArg _ (rd_toArray _)
  have oe := fun j => oh_eq ev (j := j) m hn
  obtain ⟨m0, rfl⟩ : ∃ m0, m0 = m := ⟨m, rfl⟩
  generalize 2 ^ n = N at *
  have sg := hg.1
  have bg : Bnd g 16291530649 := hg.2.1
  have se := he.1
  obtain ⟨d0, rfl⟩ : ∃ d0, d0 = d := ⟨d, rfl⟩
  vc_start
  vc_for ∀ B, B < b → rd m B = rd g (rd j_pmonT.data (o + B))
  · intro B hB; omega
  · vc
    intro B hB
    rw [rd_wr]; split
    · next c => rw [c.1]
    · exact inv B (by omega)
  have hm' : IsV (slice m 0 N) N fun B => evalC ev (m0 B) := ⟨by rw [size_slice]; omega, fun B hB => by
    rw [rd_slice, if_pos hB, Nat.zero_add, inv B hB]; exact mv B hB⟩
  vc_for ∀ u, u < j → rd d u = (evalC ev (oh n m0 u)).val
  · intro u hu; omega
  · vc_call (pcell_spec O hm' he h8 (j := j) (by omega))
    have e3 : j_pcell_r = (evalC ev (oh n m0 j)).val := h_j_pcell.trans (congrArg _ (oe j (by omega)).symm)
    have := val_lt (evalC ev (oh n m0 j))
    vc
    intro u hu
    rw [rd_wr]; split
    · next c => rw [c.1]; exact e3
    · exact inv u (by omega)
  · vc
    exact ⟨by omega, fun u hu => inv u (by omega)⟩
theorem pscat_spec {w h : Vec} {N k o sh : Nat} {f : Nat → FP} (hh : IsV h N f) (hw : w.size = 2 ^ k) (hk : k ≤ 8) (ho : o + N ≤ 528) (hs : sh < 64) :
    j_pscat.Does O [o, sh] [w, h] fun _ out => IsV (out 0) (2 ^ k) fun v =>
      lsum ((List.range N).filter fun b => pcut.getD (o + b) 0 / 2 ^ sh % 2 ^ k = v) f := by
  have h8 : 2 ^ k ≤ 256 := Nat.pow_le_pow_right (by decide) hk
  have h0 := Nat.two_pow_pos k
  have sh' := hh.size
  have bh : Bnd h 16291530649 := hh.bnd
  vc_start
  vc_call (j_zero.spec O _)
  vc_for IsV w (2 ^ k) fun v => lsum ((List.range b).filter fun b => pcut.getD (o + b) 0 / 2 ^ sh % 2 ^ k = v) f
  · rw [hw]; exact IsV.zeros
  · have i0 := inv
    have sw := i0.size
    have bw : Bnd w 16291530649 := i0.bnd
    have et : rd j_pcutT.data (o + b) = pcut.getD (o + b) 0 := rd_toArray _
    have ea : rd j_pcutT.data (o + b) / 2 ^ sh &&& 2 ^ k - 1 = pcut.getD (o + b) 0 / 2 ^ sh % 2 ^ k := by
      rw [Nat.and_two_pow_sub_one_eq_mod, et]
    have lt : pcut.getD (o + b) 0 / 2 ^ sh % 2 ^ k < 2 ^ k := Nat.mod_lt _ h0
    vc_step 1
    have ev : v = pcut.getD (o + b) 0 / 2 ^ sh % 2 ^ k := hv.trans ea
    vc_call (j_add.spec O (p := Fields.P) _ _ Md.P (bw _) (bh _))
    have e2 := h_j_add
    have b2 : j_add_r < 16291530649 := e2.1
    vc
    refine ⟨by rw [size_wr]; exact sw, fun u hu => ?_⟩
    dsimp only
    rw [rd_wr, List.range_succ, List.filter_append, lsum_append]
    by_cases c : u = v
    · subst c
      rw [if_pos ⟨rfl, by omega⟩, ← val_nat e2.1, e2.2, i0.get hu, nat_val, hh.get (by omega), nat_val,
        List.filter_cons_of_pos (by simpa using ev.symm), List.filter_nil, lsum_cons, lsum_nil, Lean.Grind.Semiring.add_zero]
    · rw [if_neg (fun x => c x.1), i0.get hu, List.filter_cons_of_neg (by rw [← ev]; simpa using Ne.symm c), List.filter_nil, lsum_nil,
        Lean.Grind.Semiring.add_zero]
  · vc
    exact inv
theorem pwsum_spec {h : Vec} {N o : Nat} {f : Nat → FP} (hh : IsV h N f) (hN : N ≤ 256) (ho : o + N ≤ 1040) :
    j_pwsum.Does O [o] [h] fun r _ => r = (lsum (List.range N) fun b => (nat (pbase.getD (o + b) 0) : FP) * f b).val := by
  have sh := hh.size
  have bh : Bnd h 16291530649 := hh.bnd
  vc_start
  vc
  vc_for a ≤ 2 ^ 40 * b ∧ (nat a : FP) = lsum (List.range b) fun b => (nat (pbase.getD (o + b) 0) : FP) * f b
  · exact ⟨by omega, rfl⟩
  · obtain ⟨i1, i2⟩ := inv
    have et : rd j_pbaseT.data (o + b) = pbase.getD (o + b) 0 := rd_toArray _
    have bx := bh b
    have bc := j_pbaseT.bnd (o + b)
    vc_step 3
    have m1 : c * x0 ≤ 64 * 2 ^ 17 := Nat.mul_le_mul (by omega) (by omega)
    have m2 : c * x1 ≤ 64 * 2 ^ 17 := Nat.mul_le_mul (by omega) (by omega)
    have ex : rd h b = x0 + x1 * 2 ^ 17 := by omega
    have sp : c * x0 + c * x1 * 2 ^ 17 = c * rd h b := by rw [ex, Nat.mul_add, Nat.mul_assoc]
    have pm : c * rd h b ≤ 64 * 16291530649 := Nat.mul_le_mul (by omega) (by omega)
    vc
    refine ⟨by omega, ?_⟩
    rw [lsum_range_succ, ← i2, show a = a_0 + c * rd h b by omega, nat_add, nat_mul, hc, et, hh.get (by omega), nat_val]
  · obtain ⟨i1, i2⟩ := inv
    vc
    rw [h_j_redp.1]; exact val_mod i2
/-- The forms of the model, from the tables. -/
theorem wU_eq (ev : Ref → FP) {s k : Nat} (hs : s < 2) (v : Nat) : evalC ev (wU s k v) =
    lsum ((List.range 256).filter fun b => pcut.getD (256 * s + b) 0 / 2 ^ (6 * k) % 2 ^ 6 = v) fun b => evalC ev (oh 8 mU b) := wU_eq' ev hs v
theorem wA_eq (ev : Ref → FP) (s k v : Nat) : evalC ev (wA s k v) =
    lsum ((List.range 16).filter fun b => pcut.getD (512 + b) 0 / 2 ^ (3 * k) % 2 ^ 3 = v) fun b => evalC ev (oh 4 (mA s) b) := wA_eq' ev s k v
theorem nU_eq (ev : Ref → FP) {s : Nat} (hs : s < 2) : evalC ev (nU s) =
    lsum (List.range 256) fun b => (nat (pbase.getD (256 * s + b) 0) : FP) * evalC ev (oh 8 mU b) := nU_eq' ev hs
theorem nA_eq (ev : Ref → FP) (s : Nat) : evalC ev (nA s) =
    lsum (List.range 16) fun b => (nat (pbase.getD (512 + b) 0) : FP) * evalC ev (oh 4 (mA s) b) := nA_eq' ev s
theorem live_eq (ev : Ref → FP) {s : Nat} (hs : s < 2) : evalC ev (live s) =
    lsum (List.range 256) fun b => (nat (pbase.getD (528 + 256 * s + b) 0) : FP) * evalC ev (oh 8 mU b) := live_eq' ev hs
end Threshold.JPf.Pk
