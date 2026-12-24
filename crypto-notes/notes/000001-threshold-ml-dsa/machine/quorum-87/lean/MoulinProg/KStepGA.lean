import MoulinProg.KStepP0
/-! Key generation: places as numbers, and what the steps keep. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Par} {i : Place} {hd px a b c d : Vec} {s : Val → FP} {z f : Nat → FP} {cs : List Common} {o n t : Nat}
theorem placesG (hg : R.kind = .keygen) : oA R = 68728 ∧ oB R = 575144 ∧ oQ1 R = 609488 ∧ oX R = 625320 ∧ oY R = 808096 ∧ oZ R = 990872 ∧
    oN R = 1332040 ∧ oC R = 1413128 ∧ esK R = 1726480 ∧ R.cntP false = 63302 ∧ R.cntP true = 4277 ∧ R.cntQ true = 3958 ∧
    outP R = 5604 ∧ outQ R = 3926 ∧ nsq R = 22628 ∧ 200000 ≤ mxK R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_max_left _ _⟩ <;>
  simp only [esK, oE, oC, oN, oZ, oY, oX, oQ1, oQ0, oB, oA, outEnd, kitAt, rlK, prK, outP, outQ, nprod, nsq, nrel, Par.cntP, Par.cntQ, Par.c1, Par.nsm,
    Par.nP, Par.nq, Par.M2, chkSec, hg, reduceCtorEq, if_false, if_true, Bool.false_eq_true]
theorem dG (hg : R.kind = .keygen) (h : IsD R d) : d.size = 18 ∧ rd d 1 = 575144 ∧ rd d 3 = 609488 ∧ rd d 4 = 625320 ∧ rd d 5 = 808096 ∧
    rd d 6 = 990872 ∧ rd d 11 = 1332040 := by
  obtain ⟨-, hB, hQ, hX, hY, hZ, hN, -⟩ := placesG hg
  refine ⟨size_of_toList h, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [rd_of_toList h]
  · exact hB
  · exact hQ
  · exact hX
  · exact hY
  · exact hZ
  · exact hN
theorem sizeG (hg : R.kind = .keygen) (hh : HdrK R i hd px a) : word hd 288 = 1795208 ∧ 2415208 ≤ a.size ∧ a.size < 2 ^ 40 ∧ Bnd a 256 ∧
    713280 ≤ px.size ∧ px.size < 2 ^ 40 ∧ Bnd px 256 := by
  obtain ⟨hA, -, -, -, -, -, -, -, hE, -, -, -, -, -, -, hm⟩ := placesG hg
  obtain ⟨e1, e2, e3, e4⟩ := hh.eng
  obtain ⟨p1, p2, p3⟩ := hh.out
  have e0 : oA R = outEnd R := rfl
  exact ⟨by omega, by omega, e4, hh.bsx, by omega, p3, hh.bpx⟩
theorem HdrK.only {rs} (hh : HdrK R i hd px a) (h : Only a b rs) : HdrK R i hd px b :=
  { hh with eng := by rw [h.1]; exact hh.eng, bsx := h.2.1 }
theorem HdrK.onlyP {rs} (hh : HdrK R i hd px a) (h : Only px b rs) : HdrK R i hd b a :=
  { hh with out := by rw [h.1]; exact hh.out, bpx := h.2.1 }
theorem Only.step {rs ts} (h : Only a b ts) (h' : Only b c rs) (e : ∀ r ∈ rs, ∃ t ∈ ts, t.1 ≤ r.1 ∧ r.2 ≤ t.2) : Only a c ts :=
  ⟨h'.1.trans h.1, h'.2.1, fun k hk => (h'.2.2 k fun r hr => by
    obtain ⟨t, ht, h1, h2⟩ := e r hr
    have := hk t ht; omega).trans (h.2.2 k hk)⟩
theorem Only.w8 {rs} (h : Only a b rs) (w : W8 a o n f) (e : ∀ r ∈ rs, o + 8 * n ≤ r.1 ∨ r.2 ≤ o) : W8 b o n f := Only.w h (w8_iff.1 w) e
theorem Only.seg {rs m k S} (h : Only a b rs) (w : SegMem a o n m k S) (e : ∀ r ∈ rs, o + 16 * n ≤ r.1 ∨ r.2 ≤ o) : SegMem b o n m k S := by
  obtain ⟨f, g, h1, h2, h3⟩ := w
  exact ⟨f, g, h.w8 h1 fun r hr => by have := e r hr; omega, h.w8 h2 fun r hr => by have := e r hr; omega, h3⟩
theorem W8.cong {g : Nat → FP} (h : W8 a o n f) (e : ∀ k, k < n → f k = g k) : W8 a o n g := Wd.congr (w8_iff.1 h) e
theorem W8.part (h : W8 a o n f) (k m o' : Nat) (hm : k + m ≤ n) (e : o' = o + 8 * k) : W8 a o' m fun j => f (k + j) :=
  e ▸ Wd.sub (w8_iff.1 h) hm
theorem W8.glue {m o' : Nat} (h : W8 a o n f) (h' : W8 a o' m fun j => f (n + j)) (e : o' = o + 8 * n) : W8 a o (n + m) f :=
  Wd.join (w8_iff.1 h) (e ▸ h')
theorem W8.moved {u l : Nat} (h : W8 a u n f) (e : ∀ k, k < l → rd b (t + k) = rd a (u + k)) (hl : l = 8 * n) (hb : t + l ≤ b.size) : W8 b t n f :=
  ⟨by omega, fun k hk => (le_same fun j hj => by
    rw [getD_toList, getD_toList, Nat.add_assoc, Nat.add_assoc]; exact e _ (by omega)).trans (h.2 k hk)⟩
theorem W4.moved {u l : Nat} {f : Nat → Fq} (h : W4 a u n f) (e : ∀ k, k < l → rd b (t + k) = rd a (u + k)) (hl : l = 4 * n) (hb : t + l ≤ b.size) :
    W4 b t n f :=
  ⟨by omega, fun k hk => (le_same fun j hj => by
    rw [getD_toList, getD_toList, Nat.add_assoc, Nat.add_assoc]; exact e _ (by omega)).trans (h.2 k hk)⟩
/-- A slice that is read, and one that is written. -/
theorem W8.read {l : Nat} (h : W8 a o n f) (hl : l = 8 * n) : Wd 8 (slice a o l) 0 n f := by
  have := Wd.slice (w8_iff.1 h) (u := o) (l := l) (Nat.le_refl _) (by omega) (by have := h.1; omega)
  rwa [Nat.sub_self] at this
theorem W8.put (ba : Bnd a 256) (h : b.size = 8 * n ∧ Bnd b 256 ∧ Wd 8 b 0 n f) (ho : o + 8 * n ≤ a.size) :
    Only a (splice a o b) [(o, o + 8 * n)] ∧ W8 (splice a o b) o n f :=
  ⟨h.1 ▸ Only.splice ba h.2.1 (by omega), Wd.splice h.2.2 (by omega)⟩
theorem W8.put1 {x : Nat} {v : FP} (ba : Bnd a 256) (h : b.size = 8 ∧ Bnd b 256 ∧ Num.le b.toList 0 8 = x) (hx : x = v.val) (ho : o + 8 ≤ a.size) :
    Only a (splice a o b) [(o, o + 8)] ∧ W8 (splice a o b) o 1 fun _ => v :=
  W8.put (n := 1) ba ⟨h.1, h.2.1, by omega, fun k hk => by rw [show k = 0 by omega]; exact h.2.2.trans hx⟩ ho
theorem W8.get1 (h : W8 a o 1 f) : Num.le (slice a o 8).toList 0 8 = (f 0).val := (le_slice_zero (Nat.le_refl _)).trans (h.2 0 (by decide))
theorem W8.each (h : W8 a o n f) {k o' : Nat} (hk : k < n) (e : o' = o + 8 * k) : W8 a o' 1 fun _ => f k :=
  (h.part k 1 o' (by omega) e).cong fun j hj => by rw [show j = 0 by omega]; rfl

/-- The shares, p products and t relations of the log. -/
structure KeepG (R : Par) (cs : List Common) (s : Val → FP) (p t : Nat) (a : Vec) : Prop where
  A : W8 a 68728 63302 fun n => s (.inl n)
  B : W8 a 575144 4277 fun n => s (.inr n)
  x : W8 a 625320 p fun n => (prodNo s R cs n).1
  y : W8 a 808096 p fun n => (prodNo s R cs n).2
  z : W8 a 990872 t (zOf (R.log cs) s)
theorem KeepG.only {p rs} (h : KeepG R cs s p t a) (w : Only a b rs) (hp : p ≤ 22847)
    (e : ∀ r ∈ rs, r.2 ≤ 68728 ∨ (625320 + 8 * p ≤ r.1 ∧ r.2 ≤ 808096) ∨ (808096 + 8 * p ≤ r.1 ∧ r.2 ≤ 990872) ∨ 990872 + 8 * t ≤ r.1) :
    KeepG R cs s p t b :=
  ⟨w.w8 h.A fun r hr => by have := e r hr; omega, w.w8 h.B fun r hr => by have := e r hr; omega, w.w8 h.x fun r hr => by have := e r hr; omega,
    w.w8 h.y fun r hr => by have := e r hr; omega, w.w8 h.z fun r hr => by have := e r hr; omega⟩
theorem KeepG.grow {p m x y : Nat} {g : Nat → FP} (h : KeepG R cs s p t a) (hx : W8 a x m f) (hy : W8 a y m g) (ex : x = 625320 + 8 * p)
    (ey : y = 808096 + 8 * p) (e : ∀ k, k < m → prodNo s R cs (p + k) = (f k, g k)) : KeepG R cs s (p + m) t a :=
  ⟨h.A, h.B, h.x.glue (hx.cong fun k hk => by rw [e k hk]) ex, h.y.glue (hy.cong fun k hk => by rw [e k hk]) ey, h.z⟩
/-- The results under working masks, read in the log. -/
theorem wireG (hg : R.kind = .keygen) (ok : R.Ok) {p t0 c j k m x : Nat} (h : KeepG R cs s p t a)
    (hm : (t0, c, j) ∈ [(29128, 0, 1564), (34857, 1564, 3242), (38264, 4806, 4380)]) (h1 : k + m ≤ j) (h2 : t0 + k + m ≤ t)
    (e : x = 990872 + 8 * (t0 + k)) : W8 a x m fun n => wireK s (R.zp cs) (c + k + n) (t0 + k + n) :=
  (h.z.part (t0 + k) m x h2 e).cong fun n hn => by
    have l := linWK cs s hg ok hm (n := k + n) (by omega)
    rw [linAt, ← Nat.add_assoc] at l
    rw [zOf, l, (log_R cs s (.inl hg) ok).2.2, wireK, Nat.add_assoc c]
    grind
/-- What is kept beside the log after the message on r replies. -/
structure RestG (s : Val → FP) (z : Nat → FP) (r : Nat) (a : Vec) : Prop where
  bits : 2 ≤ r → r ≤ 9 → W8 a 1332040 3128 fun t => bitV s z (19500 + t)
  one : 3 ≤ r → r ≤ 7 → SegMem a 1357064 3504 92 (fun _ => segs 17 (r - 3)) fun c => less1 s z c (r - 3)
  gam : 4 ≤ r → r ≤ 8 → W8 a 1296968 1 fun _ => gamW s z 0
  two : 10 ≤ r → r ≤ 13 → SegMem a 1357064 3504 146 (fun _ => segs 17 (r - 10)) fun c => less2 s z c (r - 10)
  con : 10 ≤ r → r ≤ 13 → W8 a 1332024 2 (indK z)
  tri : r = 2 → W8 a 1357064 6500 (tritV s z)
theorem RestG.only {r rs} (h : RestG s z r a) (w : Only a b rs)
    (e : ∀ x ∈ rs, x.2 ≤ 1296968 ∨ (9 ≤ r ∧ x.2 ≤ 1332024) ∨ (14 ≤ r ∧ x.2 ≤ 1332040) ∨ 1413128 ≤ x.1) : RestG s z r b :=
  ⟨fun h1 h2 => w.w8 (h.bits h1 h2) fun x hx => by have := e x hx; omega, fun h1 h2 => w.seg (h.one h1 h2) fun x hx => by have := e x hx; omega,
    fun h1 h2 => w.w8 (h.gam h1 h2) fun x hx => by have := e x hx; omega, fun h1 h2 => w.seg (h.two h1 h2) fun x hx => by have := e x hx; omega,
    fun h1 h2 => w.w8 (h.con h1 h2) fun x hx => by have := e x hx; omega, fun h1 => w.w8 (h.tri h1) fun x hx => by have := e x hx; omega⟩
/-- The relations of the message on r replies stand in b, up to the working masks from m on (k of them); they run from t to t'. -/
structure FormedG (R : Par) (cs : List Common) (s : Val → FP) (r p t t' m k : Nat) (a b : Vec) : Prop where
  only : Only a b [(625320, 1413128)]
  keep : KeepG R cs s p t b
  lin : ∀ n, t ≤ n → n < t' → n < m ∨ m + k ≤ n → W8 b (990872 + 8 * n) 1 fun _ => linAt s R cs n
  rest : RestG s (R.zp cs) r b
end Threshold.JPf
