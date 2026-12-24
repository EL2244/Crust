import MoulinProg.ODef
import MoulinProg.OPartsCode
import MoulinProg.LStream
import MoulinProg.LExt
import MoulinProg.LFft
import MoulinProg.LGauss
import MoulinProg.SBase
import Prog.Proof.Mul
/-! What the messages of a phase read, and facts on attempts and picks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- The vector v stands at x, and nothing else has changed. -/
def Put (sx sx' : Vec) (x : Nat) (v : E2E.Vec) : Prop := Keeps sx sx' x (x + (body v).length) ∧ Bnd sx' 256 ∧ Has sx' x (body v)
theorem Wd.cut {s : Nat} {a : Vec} {y n : Nat} {f : Nat → Zp p} (h : Wd s a y n f) {m : Nat} (hm : m ≤ n) : Wd s (Lang.slice a y (s * m)) 0 m f := by
  have a1 : s * m ≤ s * n := Nat.mul_le_mul_left _ hm
  have := ((h.sub (k := 0) (m := m) (by omega)).congr (g := f) fun i _ => by rw [Nat.zero_add]).slice (u := y) (l := s * m) (by omega) (by omega)
    (by have := h.1; omega)
  rwa [show y + s * 0 - y = 0 by omega] at this
theorem ldq_spec {y s : Vec} {n : Nat} {f : Nat → Fq} (hy : y.size = n) (hs : Wd 4 s 0 n f) (bs : Bnd s 256) (hn : n < 2 ^ 40) :
    j_ldq.Does O [] [y, s] fun _ out => IsV (out 0) n f := by
  have s1 := hs.1
  vc_start
  vc_for Fill y y₀ (fun i => (f i).val) i
  · exact Fill.start
  · vc
    refine inv.wr (by omega) ?_
    rw [h_load32.1, le_slice_zero (Nat.le_refl _), ← hs.2 i (by omega), Nat.zero_add]
  · vc
    exact (inv.cast (by omega)).is (by omega)
theorem coefs_of {a : Vec} {k y : Nat} {v : Nat → Fq} (h : IsV a (256 * k) fun n => v (y + n)) : Coefs a k (polyQ v y) :=
  Is.congr h fun n _ => by
    rw [Sig.Assemble.coef, polyQ, Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt _ (by decide)), Nat.add_assoc, Nat.div_add_mod]; rfl
theorem isV_of {a : Vec} {k : Nat} {v : Nat → Sig.Assemble.Rq} (h : Coefs a k v) :
    IsV (p := Fields.q) a (256 * k) fun n => (v (n / 256)).coeff (n % 256) := Is.congr h fun _ _ => rfl
theorem abarq {w A y : Vec} {M : Mat} {v : Nat → Sig.Assemble.Rq} (hw : w.size = 2048) (hA : IsA A M) (hc : Coefs y 15 v) :
    Code.abar.Does O [] [w, A, y] fun _ out => Coefs (out 0) 8 (E2E.abar M v) := by
  have sy : y.size = 3840 := hc.size
  have sA : A.size = 14336 := Hats.size hA
  have h1 : Coefs (slice y 0 1792) 7 v := (hc.slice (o := 0) (m := 7) (by omega)).congr fun i _ => by rw [Nat.zero_add]
  have h2 : Coefs (slice y 1792 2048) 8 fun i => v (7 + i) := hc.slice (o := 7) (m := 8) (by omega)
  have b2 := h2.bnd; have s2 := h2.size
  vc_start
  vc_step 1
  have b1 := h_amul.bnd
  vc
  exact coefs_add h_amul h2 h_vadd (by omega)
/-- One more string is written after b. -/
theorem put_more {s0 s t : Vec} {x y : Nat} {b c : Bytes} (k : Keeps s0 s x (x + b.length)) (bs : Bnd s 256) (h : Has s x b) (ht : t.toList = c)
    (bc : IsBytes c) (hy : y = x + b.length) (hs : y + c.length ≤ s.size) :
    Keeps s0 (splice s y t) x (x + (b ++ c).length) ∧ Bnd (splice s y t) 256 ∧ Has (splice s y t) x (b ++ c) := by
  have st := size_of_toList ht
  subst hy
  refine ⟨⟨by rw [size_splice, k.1], fun n hn => ?_⟩, bs.splice (Pf.bnd_of_bytes ht bc), has_append.2 ⟨?_, ?_⟩⟩
  · rw [List.length_append] at hn
    rw [rd_splice_out (by omega), k.2 n (by omega)]
  · exact h.keep size_splice fun n _ _ => rd_splice_out (by omega)
  · rw [← ht]; exact Has.splice (by omega)
theorem put_start {s : Vec} {x : Nat} (h : x ≤ s.size) : Keeps s s x (x + ([] : Bytes).length) ∧ Has s x [] :=
  ⟨⟨rfl, fun _ _ => rfl⟩, has_iff.2 ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
theorem has_at {a : Vec} {x : Nat} {b : Bytes} (h : Has a x b) {k : Nat} (hk : k < b.length) : rd a (x + k) = b[k] := by
  rw [h.get hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
theorem length_encChal (c : Sig.NP Int) : (encChal c).length = 256 := by simp [encChal, tab]
/-- Challenge number k. -/
theorem chal_at {L : List (Sig.NP Int)} {pub : Vec} {d k : Nat} (h : Has pub d (L.flatMap encChal)) (hk : k < L.length) :
    d + 256 * k + 256 ≤ pub.size ∧ (slice pub (d + 256 * k) 256).toList = encChal L[k] := by
  have e1 : L = L.take k ++ L[k] :: L.drop (k + 1) := by simp
  have l : ∀ M : List (Sig.NP Int), (M.flatMap encChal).length = 256 * M.length := fun M => by
    induction M with
    | nil => rfl
    | cons a M ih => rw [List.flatMap_cons, List.length_append, ih, length_encChal, List.length_cons]; omega
  rw [e1, List.flatMap_append, List.flatMap_cons, has_append, has_append, l, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at h
  have s := h.2.1.slice
  have z := h.2.1.1
  rw [length_encChal] at s z
  exact ⟨z, s⟩
theorem length_rows {α β : Type} (f : α → List β) (n : Nat) (h : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ]; omega
theorem tab_len {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]
end Threshold.JPf
