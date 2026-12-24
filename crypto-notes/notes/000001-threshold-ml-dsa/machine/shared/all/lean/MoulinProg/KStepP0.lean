import MoulinProg.KStepA
/-! Words in memory, and the typed side of a step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
theorem Hdr.pkeep {R : Par} {i : Place} {ep es mx : Nat} {hd px a px' a' : Vec} (h : Hdr R i ep es mx hd px a) (h1 : px'.size = px.size)
    (b1 : Bnd px' 256) (h2 : a'.size = a.size) (b2 : Bnd a' 256) : Hdr R i ep es mx hd px' a' :=
  { h with out := by rw [h1]; exact h.out, eng := by rw [h2]; exact h.eng, bpx := b1, bsx := b2 }
section
variable {a b : Vec} {o o' n m k : Nat} {f g : Nat → FP} {f' g' : Nat → Fq} {rs : List (Nat × Nat)}
theorem Only.p8 (h : Only a b rs) (w : W8 a o n f) (e : ∀ r ∈ rs, o + 8 * n ≤ r.1 ∨ r.2 ≤ o) : W8 b o n f := w8_iff.2 (h.w (w8_iff.1 w) e)
theorem Only.p4 (h : Only a b rs) (w : W4 a o n f') (e : ∀ r ∈ rs, o + 4 * n ≤ r.1 ∨ r.2 ≤ o) : W4 b o n f' := w4_iff.2 (h.w (w4_iff.1 w) e)
theorem W8.pmove (h : W8 a o n f) (e : o = o') : W8 a o' n f := e ▸ h
theorem W8.plen (h : W8 a o n f) (e : n = k) : W8 a o k f := e ▸ h
theorem W8.pnil (h : o ≤ a.size) : W8 a o 0 f := ⟨by omega, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem W4.pnil (h : o ≤ a.size) : W4 a o 0 f' := ⟨by omega, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem W8.pcong (h : W8 a o n f) (e : ∀ j, j < n → f j = g j) : W8 a o n g := w8_iff.2 ((w8_iff.1 h).congr e)
theorem W4.pcong (h : W4 a o n f') (e : ∀ j, j < n → f' j = g' j) : W4 a o n g' := w4_iff.2 ((w4_iff.1 h).congr e)
theorem W8.ppart (h : W8 a o n f) (hm : k + m ≤ n) (e : o' = o + 8 * k) (e' : ∀ j, j < m → f (k + j) = g j) : W8 a o' m g :=
  e ▸ w8_iff.2 (((w8_iff.1 h).sub hm).congr e')
theorem W4.ppart (h : W4 a o n f') (hm : k + m ≤ n) (e : o' = o + 4 * k) (e' : ∀ j, j < m → f' (k + j) = g' j) : W4 a o' m g' :=
  e ▸ w4_iff.2 (((w4_iff.1 h).sub hm).congr e')
theorem W8.pgrow (h : W8 a o n f) (h' : W8 a o' m g) (e : o' = o + 8 * n) (e' : ∀ j, j < m → g j = f (n + j)) (hk : k = n + m) : W8 a o k f :=
  hk ▸ w8_iff.2 ((w8_iff.1 h).join (w8_iff.1 (e ▸ h'.pcong e')))
theorem W4.pgrow (h : W4 a o n f') (h' : W4 a o' m g') (e : o' = o + 4 * n) (e' : ∀ j, j < m → g' j = f' (n + j)) (hk : k = n + m) : W4 a o k f' :=
  hk ▸ w4_iff.2 ((w4_iff.1 h).join (w4_iff.1 (e ▸ h'.pcong e')))
theorem W8.pkeep (h : W8 a o n f) (hs : b.size = a.size) (e : ∀ k, o ≤ k → k < o + 8 * n → rd b k = rd a k) : W8 b o n f :=
  w8_iff.2 ((w8_iff.1 h).keep hs e)
end
theorem Only.weak {a b : Vec} {rs ts} (h : Only a b rs) (d : ∀ n, (∀ r ∈ ts, n < r.1 ∨ r.2 ≤ n) → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : Only a b ts :=
  ⟨h.1, h.2.1, fun n hn => h.2.2 n (d n hn)⟩
theorem Only.next {a b c : Vec} {rs ts} (h : Only a b ts) (h' : Only b c rs)
    (d : ∀ n, (∀ r ∈ ts, n < r.1 ∨ r.2 ≤ n) → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : Only a c ts :=
  ⟨h'.1.trans h.1, h'.2.1, fun n hn => (h'.2.2 n (d n hn)).trans (h.2.2 n hn)⟩
theorem shP_snoc (R : Par) (v : View) (i : Place) {tr : List Reply} (h : 1 ≤ tr.length) (x : Reply) :
    R.shP v i (tr ++ [x]) = R.shP v i tr ∧ R.shQ v i (tr ++ [x]) = R.shQ v i tr := by
  cases tr with
  | nil => exact absurd h (by decide)
  | cons y l => exact ⟨funext fun n => by cases n <;> rfl, funext fun n => by cases n <;> rfl⟩
theorem kgetD_more {tr : List Reply} {c : Common} {cs : List Common} (h : tr.map (·.com) ++ [c] <+: cs) : cs.getD tr.length .nil = c := by
  obtain ⟨l, rfl⟩ := h
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp
theorem encM_two (x y : E2E.Vec) : encM ({ sum := x, tell := y }, []) = body x ++ body y := by
  have e : body E2E.Vec.nil = [] := rfl
  simp [encM, e]
section
variable {R : Par} {i : Place} {r rc : Nat} {y : Got} {c : Common} {w : Priv}
theorem form_iff (up : ¬ R.pk) (h1 : 1 ≤ r) (F : (runPlan R i r rc).Fits y) (e1 : c.sum = y.1.x.com.sum) (e2 : c.ents = y.1.x.com.ents) :
    R.Form i r ⟨c, w⟩ ↔ R.WordOk r c.word := by
  unfold Par.Form
  rw [if_neg up]
  refine ⟨fun h => h.2.1, fun h => ⟨e1 ▸ F.1, h, fun L hL j hj => ?_, fun h0 => absurd h0 (by omega)⟩⟩
  have := (F.2.2.2.2.1 j).1
  simp only [runPlan, hL, on, if_pos hj] at this
  exact e2 ▸ this
end
end Threshold.JPf
