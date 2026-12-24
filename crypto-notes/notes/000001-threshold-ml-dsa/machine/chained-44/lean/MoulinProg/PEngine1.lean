import MoulinProg.PStepDef
import MoulinProg.CP
/-! The engine of the packed batch: its state. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem poff_spec {T : Task} {e me : Nat} {z d : Vec} (h : Dims T e me z) (hd : d.size = 26) :
    j_poff.Does O [] [d, z] fun _ out => (off T e).In T (out 0) := by
  have zz := PLift.up h.get
  have zp := PLift.up h.places
  have v6 := PLift.up h.vals.2.2.2.2.2.1
  have v7 := PLift.up h.more.2.1
  have sz := h.size
  have bz := h.bnd
  have m : rd z 9 * rd z 14 < 2 ^ 64 := by
    have := h.le.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [zz.down]; omega
  vc_start
  vc!
  unfold OffP.In off
  rw [toList_eq_map (n := 26) (by simp only [size_wr]; exact hd)]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, rd_wr, size_wr, hd]
  simp only [zz.down, zp.down, v6.down, v7.down]
  simp
/-- The state of the engine. -/
def St' (o : Ops) (R : Par) (i : Place) (s : Strm) (_ : E2E.Vec) (k : Key) (tr : List Reply) (px sx : Vec) : Prop := R.pk ∧
  if tr.length ≤ 15 then Early R i s tr px sx ∧ (10 ≤ tr.length →
    CkP R i (off R.task (eOf R)) (R.onS (vw s) i tr) (R.onW (vw s) i tr) (tr.map (·.com)) px sx)
  else tr.length = 16 → i ∈ R.S → ∀ x, OutAt R (R.out (vw s) i (tr ++ [x])) sx ∧ Kept o R k ((tr ++ [x]).map (·.com)) px
section
variable {R : Par} {i : Place} {v : View} {key : E2E.Vec} {tr : List Reply} {hd px sx px' sx' res : Vec}
theorem stop_eq (hp : R.pk) : R.stop i = (if i ∈ R.S then 17 else 16) ∧ (R.keeps i ↔ i ∈ R.S) := by
  have k : R.k = 10 := by rw [Par.k, if_pos hp]
  refine ⟨?_, ⟨fun a => Classical.byContradiction fun c => a.2 ⟨hp, c⟩, fun a => ⟨.inl (by rw [hp.1]; decide), fun c => c.2 a⟩⟩⟩
  rw [Par.stop, if_neg (by rw [hp.1]; decide), k]
  by_cases c : i ∈ R.S <;> simp [c, hp]
theorem test_eq (hp : R.pk) (cs : List Common) (c : Common) : R.test cs c ↔ R.testP cs c := by
  rw [Par.test, if_neg (by rw [hp.1]; decide), if_pos hp]
theorem test_free (hp : R.pk) {cs : List Common} (c : Common) (h : cs.length ≤ 8 ∨ cs.length = 16) : R.test cs c :=
  (test_eq hp cs c).2 ⟨by omega, by omega, by omega, by omega, by omega⟩
theorem send_late (hp : R.pk) (h : 10 ≤ tr.length) : R.send v key i tr = R.sendP v i tr ∧ (R.sendP v i tr).seeds = [] := by
  refine ⟨by rw [Par.send, if_neg (by rw [hp.1]; decide), if_pos hp], ?_⟩
  unfold Par.sendP
  simp only []
  rw [if_neg (by omega), if_neg (by omega)]
  repeat' split
  all_goals rfl
theorem wrote_late (hp : R.pk) (h : 10 ≤ tr.length) {x mx : Nat} {l : List Bytes} (w : Wrote (R.sendP v i tr) [] x mx hd sx res) :
    Wrote { R.send v key i tr with seeds := [] } (if (R.send v key i tr).seeds = [] then [] else l) x mx hd sx res := by
  rw [(send_late hp h).1, if_pos (send_late (key := key) hp h).2]
  exact ⟨w.text, w.sent, w.res, w.short⟩
theorem wrote_but {m keys x mx q} (w : Wrote m keys x mx hd sx res) (b : But q sx sx') (h : ∀ n, n < 8192 ∨ word hd 288 ≤ n → ¬ q n) :
    Wrote m keys x mx hd sx' res :=
  ⟨has_but w.text b fun n _ _ => h n (by omega), ⟨has_but w.sent.1 b fun n _ _ => h n (by have := w.sent.2; omega), w.sent.2⟩, w.res, w.short⟩
theorem out_vw (hp : R.pk) : R.out (vw v.s) i tr = R.out v i tr := by
  unfold Par.out; simp only [hp.1, if_pos hp]; rfl
theorem hdr_change {ep es mx} (h : Hdr R i ep es mx hd px sx) (s : Same px sx px' sx') : Hdr R i ep es mx hd px' sx' :=
  { h with out := s.spx ▸ h.out, eng := s.ssx ▸ h.eng, bpx := s.bpx, bsx := s.bsx }
theorem out_keep {z : Sec} (h : OutAt R z sx) (hs : sx'.size = sx.size) (e : ∀ n, 8192 ≤ n → n < eOf R → rd sx' n = rd sx n) : OutAt R z sx' := by
  unfold OutAt at h ⊢
  unfold eOf outEnd at e
  by_cases c : R.kind = .batch
  · rw [if_pos c] at h e ⊢
    have p : outP R = 2048 + 2696 * R.K ∧ outQ R = 2048 * R.K := by simp only [outP, outQ, c, and_self]
    unfold extAt kitAt at *
    exact ⟨Wd.keep h.1 hs fun n _ _ => e n (by omega) (by omega), fun a ha => Wd.keep (h.2.1 a ha) hs fun n _ _ => e n (by omega) (by omega),
      Wd.keep h.2.2.1 hs fun n _ _ => e n (by omega) (by omega), fun a ha => Wd.keep (h.2.2.2.1 a ha) hs fun n _ _ => e n (by omega) (by omega),
      Wd.keep h.2.2.2.2 hs fun n _ _ => e n (by omega) (by omega)⟩
  · rw [if_neg c] at h e ⊢
    unfold kitAt at e
    exact ⟨Wd.keep h.1 hs fun n _ _ => e n (by omega) (by omega), Wd.keep h.2 hs fun n _ _ => e n (by omega) (by omega)⟩
end
theorem frame' (o R i s key k tr hd px sx px' sx') (H : Hdr R i 512 (es R.task) (mx R.task) hd px sx) (h : St' o R i s key k tr px sx)
    (h1 : px'.size = px.size) (h2 : sx'.size = sx.size) (h3 : ∀ n, n < word hd 272 → rd px' n = rd px n)
    (h4 : ∀ n, 8192 ≤ n → n < word hd 288 → rd sx' n = rd sx n) : St' o R i s key k tr px' sx' := by
  obtain ⟨hp, h⟩ := h
  obtain ⟨-, -, -, t4, -⟩ := task_eq hp H.ok
  have e1 := H.out.1
  have e2 : word hd 288 = top R.task (eOf R) := by rw [H.eng.2.1, H.eng.1, top_eq]; rfl
  have od := order R.task (eOf R)
  have e8 : 8192 ≤ eOf R := by unfold eOf outEnd extAt kitAt; split <;> omega
  have k32 : R.K ≤ 32 := by rw [← t4]; exact Nat.le_of_eq R.task.K_eq
  have bT : R.T ≤ 80 := nKit_le
  refine ⟨hp, ?_⟩
  split
  · next c =>
    rw [if_pos c] at h
    refine ⟨h.1.keep hp H.ok h1 h2 (fun n _ => h3 n (by omega)) fun n _ _ => h4 n (by omega) (by omega), fun a => (h.2 a).frame h1 h2
      (fun n _ b => h3 n (by simp only [off, chkPub] at b; omega)) fun n a b => h4 n (by simp only [off] at a; omega) ?_⟩
    have lg := R.task.M1_eq
    simp only [off, chkSec] at b; omega
  · next c =>
    rw [if_neg c] at h
    refine fun a b x => ⟨out_keep (h a b x).1 h2 fun n _ _ => h4 n (by omega) (by omega), fun g => ⟨fun t ht => ?_, ?_⟩, fun g => ?_⟩
    · rw [h3 t (by omega)]; exact ((h a b x).2.1 g).1 t ht
    · exact Wd.keep ((h a b x).2.1 g).2 h1 fun n _ _ => h3 n (by omega)
    · rw [hp.1] at g; cases g
end Threshold.JPf.Pk
