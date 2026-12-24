import MoulinProg.CPE
/-! Frames of the packed check, and what a reply yields. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
theorem CkP.frame {R i f a b cs px sx px' sx'} (h : CkP R i f a b cs px sx) (hp : px'.size = px.size) (hs : sx'.size = sx.size)
    (ep : ∀ n, f.pc ≤ n → n < f.pc + chkPub → rd px' n = rd px n)
    (es : ∀ n, f.oc ≤ n → n < f.oc + chkSec R.task.M2 → rd sx' n = rd sx n) : CkP R i f a b cs px' sx' := by
  unfold chkPub at ep
  unfold chkSec at es
  have k : ∀ {o n g}, WE sx o n g → f.oc ≤ o → o + 96 * n ≤ f.oc + 96 * (1944 + 6 * R.task.M2 + 8) → WE sx' o n g := fun w h1 h2 =>
    w.keep hs fun z z1 z2 => es z (by omega) (by omega)
  have lg : R.task.M1 = 972 := rfl
  refine ⟨fun c => ⟨(h.coin c).1.keep hp fun z z1 z2 => ep z z1 (by omega),
    Wd.keep (w4_iff.1 (h.coin c).2.1) hp fun z z1 z2 => ep z (by omega) (by omega), (h.coin c).2.2⟩,
    fun hi c => k (h.h1 hi c) (by omega) (by omega), fun c c' => ?_, fun hi c => ⟨k (h.h2 hi c).1 (by omega) (by omega), k (h.h2 hi c).2 (by omega) (by omega)⟩⟩
  obtain ⟨v1, v2, v3⟩ := h.vec c c'
  unfold vAt at *
  exact ⟨k v1 (by omega) (by omega), k v2 (by omega) (by omega), fun hi =>
    ⟨k (v3 hi).1 (by omega) (by omega), k (v3 hi).2.1 (by omega) (by omega), k (v3 hi).2.2 (by omega) (by omega)⟩⟩
theorem CkP.start {R i f a b cs px sx} (h : cs.length = 10) : CkP R i f a b cs px sx :=
  ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
theorem coins_free {T : Index.Task} {L L' : Packed.Layout FP EP Place T} {a b c d e f} (h : L' = { L with ς := a, γ := b, γ1 := c, γ2 := d, s1 := e, s2 := f }) :
    prods1 L' = prods1 L ∧ prods2 L' = prods2 L ∧ L'.relOf = L.relOf ∧ L'.ncA = L.ncA ∧ L'.tdA = L.tdA := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The logs read only the first ten common parts. -/
theorem LogP.more {R i f cs a b u hd px sx} (h : LogP R i f cs a b u hd px sx) (hc : 10 ≤ cs.length) (c : Common) : LogP R i f (cs ++ [c]) a b u hd px sx := by
  obtain ⟨_, _, _, _, _, _, e⟩ := lay_more R cs c hc
  have e3 : Par.uSum (cs ++ [c]) = Par.uSum cs := by unfold Par.uSum; rw [getD_more _ _ _ (by omega)]
  obtain ⟨e1, e2, e4, e5, e6⟩ := coins_free e
  exact ⟨h.a, by rw [e1]; exact h.x, by rw [e1]; exact h.y, by rw [e4]; exact h.lin, h.mix, h.b, h.q, by rw [e2]; exact h.x', by rw [e2]; exact h.y',
    by rw [e3]; exact h.up, by rw [e5]; exact h.nc, by rw [e6]; exact h.td, h.low, h.high, h.room⟩
def PostP (R : Par) (i : Place) (f : OffP) (v : View) (tr : List Reply) (x : Reply) (mx : Nat) (hd px sx res : Vec) (r : Nat) (px' sx' res' : Vec) : Prop :=
  Leaves f.oc f.pc px sx px' sx' ∧ res'.size = 4 ∧ (r = 1 ∨ r = 2) ∧ (r = 2 ↔ R.testP (tr.map (·.com)) x.com) ∧
    (r = 2 → CkP R i f (R.onS v i tr) (R.onW v i tr) ((tr ++ [x]).map (·.com)) px' sx' ∧ Wrote (R.sendP v i (tr ++ [x])) [] (rd res 0) mx hd sx' res')
theorem post_mk {oc pc ok : Nat} {px sx px' sx' res' : Vec} {Te Q : Prop} (B0 : But (Ico pc (pc + 320)) px px') (B1 : But (fun n => n < 8192 ∨ oc ≤ n) sx sx')
    (hr : res'.size = 4) (h1 : ok ≤ 1) (hT : ok = 1 ↔ Te) (h : ok = 1 → Q) :
    Leaves oc pc px sx px' sx' ∧ res'.size = 4 ∧ (1 + ok = 1 ∨ 1 + ok = 2) ∧ (1 + ok = 2 ↔ Te) ∧ (1 + ok = 2 → Q) :=
  ⟨⟨B0.size, B1.size, B0.bnd, B1.bnd, fun n hn => B0.same n fun c => by unfold Ico at c; unfold chkPub at hn; omega,
    fun n h1 h2 => B1.same n (by omega)⟩, hr, by omega, by rw [← hT]; omega, fun e => h (by omega)⟩
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx d : Vec} {f : OffP} {cs : List Common} {a b : Nat → FP} {u : Nat → Fq}
theorem Cx.pub (C : Cx R i ep es mx hd px sx d f cs a b u) {px' p} (k : But p px px') : Cx R i ep es mx hd px' sx d f cs a b u :=
  ⟨C.hp, { C.H with out := by rw [k.size]; exact C.H.out, bpx := k.bnd }, C.hd', C.G.but rfl fun _ _ _ => rfl⟩
set_option maxRecDepth 4000 in
theorem Vecs.but {cs'} (V : Vecs R i f a b cs' sx) (C : Cx R i ep es mx hd px sx d f cs a b u) {sx' p} (k : But p sx sx')
    (e : ∀ z, f.oc + 96 * (2 * R.task.M1 + 2 * R.task.M2 + 2) ≤ z → z < word hd 288 → ¬ p z) : Vecs R i f a b cs' sx' := by
  obtain ⟨-, -, -, -, -, -, -, n8, -, -, -, -, -, -, -, -, -, -, -, n20, -⟩ := C.nums
  have kp : ∀ {o n g}, WE sx o n g → vAt f.oc R.task.M2 ≤ o → o + 96 * n ≤ word hd 288 → WE sx' o n g := fun w h1 h2 =>
    w.but k fun z z1 z2 => e z (by omega) (by omega)
  exact ⟨kp V.1 (by omega) (by omega), kp V.2.1 (by omega) (by omega), fun hi =>
    ⟨kp (V.2.2 hi).1 (by omega) (by omega), kp (V.2.2 hi).2.1 (by omega) (by omega), kp (V.2.2 hi).2.2 (by omega) (by omega)⟩⟩
end
end Threshold.JPf
