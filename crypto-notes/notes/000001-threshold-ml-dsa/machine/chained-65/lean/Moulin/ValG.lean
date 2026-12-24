import Model.PE.Rounds
import Model.PE.OutK
import Moulin.ValGWalk
import Moulin.ValSeg
/-! The log of a key generation, entry by entry. -/
namespace Threshold.Moulin.Val
open E2E hiding Vec Head
open Lean.Grind Fields MM MM.Pg Threshold.JPf G
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen Pg.Circ.run ltK indK
variable {R : Par} (cs : List Common) (s : Val → FP)

theorem go_all {α : Type} (P : Pg.Circ FP α) (φ : Pl → Val) (z : Nat → FP) :
    Go (fun p => s (φ p)) (tabOf φ (P.run z 0 (cnt3 0 0 0)).1.flatten z s) z P (P.out z) 0 0 (cnt3 0 0 0) := ⟨fit_tab φ z s [] _, rfl⟩
/-- The table of the log. -/
noncomputable def tabK (R : Par) : Tab := ⟨fun n => (prodsOf (R.log cs) s).getD n (0, 0), linAt s R cs, relAt s R cs⟩
theorem log_eq {α : Type} (P : Pg.Circ FP α) (φ : Pl → Val) (h1 : R.plc cs = φ) (h2 : R.rounds cs = (P.run (R.zp cs) 0 (cnt3 0 0 0)).1) :
    Go (fun p => s (φ p)) (tabK cs s R) (R.zp cs) P (P.out (R.zp cs)) 0 0 (cnt3 0 0 0) := by
  have e : R.log cs = toLog φ (P.run (R.zp cs) 0 (cnt3 0 0 0)).1.flatten (R.zp cs) := by rw [Par.log, h1, h2]
  have t : tabK cs s R = tabOf φ (P.run (R.zp cs) 0 (cnt3 0 0 0)).1.flatten (R.zp cs) s := by rw [tabOf, ← e]; rfl
  rw [t]; exact go_all s P φ _
theorem factsK (_ : R.kind = .keygen) : Facts s (R.zp cs) (tabK cs s R) ((keygen realC).out (R.zp cs)) :=
  walk s _ _ (log_eq cs s _ keygenPlace rfl (PE.rounds_eq R cs))
theorem prodAtK (_ : R.kind = .keygen) (n : Nat) : prodAt s R cs n = (tabK cs s R).X (18728 + n) := by
  simp only [prodAt, nsq, tabK]

variable {cs s}
theorem Part.prod {v k c t p n m} (hg : R.kind = .keygen) (h : Part (sig s) (tabK cs s R) v k c t p n m) {j i x : Nat} (hj : j < n) (hi : i < m)
    (e : 18728 + x = p + m * j + i := by omega) : prodAt s R cs x = (v j).1.getD i (0, 0) := by
  rw [prodAtK cs s hg, e]; exact (h j hj).1 i hi
theorem Part.lin {v k c t p n m} (h : Part (sig s) (tabK cs s R) v k c t p n m) {j x : Nat} (hj : j < n) (e : x = t + j := by omega) :
    linAt s R cs x = (v j).2.1 - mv (sig s) k fun k => c k + j := e ▸ (h j hj).2.1
theorem Part.rel {v k c t p n m} (hg : R.kind = .keygen) (h : Part (sig s) (tabK cs s R) v k c t p n m) {j x y : Nat} (hj : j < n)
    (e : x = t + j := by omega) (e' : 18728 + y = p + m * j := by omega) : relAt s R cs x =
      lsum (List.range m) (fun k => (prodAt s R cs (y + k)).1 * (prodAt s R cs (y + k)).2) + linAt s R cs x := by
  simp only [prodAtK cs s hg, ← Nat.add_assoc, e', e]; exact (h j hj).2.2
theorem Part.linW {v : Nat → List (FP × FP)} {a b t p n m} (h : Part (sig s) (tabK cs s R) (fun j => (v j, 0, some .W)) (some .W) (cnt3 a b 0) t p n m)
    {j x y : Nat} (hj : j < n) (e : x = t + j := by omega) (e' : y = a + j := by omega) : linAt s R cs x = - s (.inl (18728 + y)) := by
  rw [Part.lin h hj e, e']
  show 0 - s (.inl (18728 + (a + j))) = _
  grind
theorem Part.less {T g m a t p} (hg : R.kind = .keygen) (h : lessPart s (tabK cs s R) T g m a t p) {c u x : Nat} (hc : c < m) (hu : u < g)
    (e : 18728 + x = p + (c * g + u)) : prodAt s R cs x = stepP (T c) u := by
  have l : c * g + u < m * g := Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hc))
  rw [Part.prod hg h l (show 0 < 1 by decide) (by omega)]
  show stepP (T ((c * g + u) / g)) ((c * g + u) % g) = _
  rw [Nat.mul_comm c, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]; rfl
variable (cs s)

section Key
variable (hg : R.kind = .keygen) (ok : R.Ok)
include hg ok
theorem lensK : R.lens = [18728, 9364, 4938, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2] ∧ R.k = 15 := by
  have a : R.lens = [18728, 9364, 4938, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2] := by
    rw [Par.lens, if_neg (by rw [hg]; decide)]; exact keygen_counts.1
  exact ⟨a, by rw [Par.k, if_neg (fun h => by have := h.1; rw [hg] at this; cases this), a]; rfl⟩
theorem segK : Seg R 18728 0 9364 1 ∧ Seg R 28092 9364 2816 0 ∧ Seg R 30908 9364 325 11 ∧ Seg R 31233 12939 325 5 ∧ Seg R 31558 14564 1472 1 ∧
    Seg R 33030 16036 64 2 ∧ Seg R 33094 16164 1 127 ∧ Seg R 33095 16291 1380 1 ∧ Seg R 34475 17671 165 0 ∧ Seg R 34640 17671 4380 1 ∧
    Seg R 39020 22051 1 74 ∧ Seg R 39021 22125 1 72 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro cs s j hj <;> have F := factsK cs s hg
  · by_cases c0 : j < 7800
    · exact Part.rel hg F.f4a (j := j) (by omega)
    · exact Part.rel hg F.f4b (j := j - 7800) (by omega)
  · exact Part.rel hg F.f5a hj
  · exact Part.rel hg F.f5b hj
  · exact Part.rel hg F.f5c hj
  · exact Part.rel hg F.f5d hj
  · exact Part.rel hg F.f6a hj
  · exact Part.rel hg F.f6b hj
  · by_cases c0 : j < 736
    · exact Part.rel hg F.f6c (j := j) (by omega)
    by_cases c1 : j < 1104
    · exact Part.rel hg F.f7 (j := j - 736) (by omega)
    by_cases c2 : j < 1288
    · exact Part.rel hg F.f8 (j := j - 1104) (by omega)
    · exact Part.rel hg F.f9 (j := j - 1288) (by omega)
  · by_cases c0 : j < 92
    · exact Part.rel hg F.f10 (j := j) (by omega)
    · exact Part.rel hg F.f11 (j := j - 92) (by omega)
  · by_cases c0 : j < 2336
    · exact Part.rel hg F.f12 (j := j) (by omega)
    by_cases c1 : j < 3504
    · exact Part.rel hg F.f13 (j := j - 2336) (by omega)
    by_cases c2 : j < 4088
    · exact Part.rel hg F.f14 (j := j - 3504) (by omega)
    · exact Part.rel hg F.f15 (j := j - 4088) (by omega)
  · exact Part.rel hg F.f16a hj
  · exact Part.rel hg F.f16b hj
theorem linWK {t c j : Nat} (h : (t, c, j) ∈ [(26528, 0, 1564), (31233, 1564, 3242), (34640, 4806, 4380)]) {n : Nat} (hn : n < j) :
    linAt s R cs (t + n) = - s (.inl (18728 + (c + n))) := by
  have F := factsK cs s hg
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Part.linW F.f4b hn
  · by_cases c0 : n < 325
    · exact Part.linW F.f5c (j := n) (by omega)
    by_cases c1 : n < 1797
    · exact Part.linW F.f5d (j := n - 325) (by omega)
    by_cases c2 : n < 1861
    · exact Part.linW F.f6a (j := n - 1797) (by omega)
    by_cases c3 : n < 1862
    · exact Part.linW F.f6b (j := n - 1861) (by omega)
    by_cases c4 : n < 2598
    · exact Part.linW F.f6c (j := n - 1862) (by omega)
    by_cases c5 : n < 2966
    · exact Part.linW F.f7 (j := n - 2598) (by omega)
    by_cases c6 : n < 3150
    · exact Part.linW F.f8 (j := n - 2966) (by omega)
    · exact Part.linW F.f9 (j := n - 3150) (by omega)
  · by_cases c0 : n < 2336
    · exact Part.linW F.f12 (j := n) (by omega)
    by_cases c1 : n < 3504
    · exact Part.linW F.f13 (j := n - 2336) (by omega)
    by_cases c2 : n < 4088
    · exact Part.linW F.f14 (j := n - 3504) (by omega)
    · exact Part.linW F.f15 (j := n - 4088) (by omega)
theorem linK : (∀ j, j < 7800 → linAt s R cs (18728 + j) = 0) ∧
    (∀ i, i < 2816 → linAt s R cs (28092 + i) = sK s (R.zp cs) i - s (.inr (61 + i))) ∧
    (∀ k, k < 325 → linAt s R cs (30908 + k) = - s (.inr (2877 + k))) ∧
    (∀ c, c < 92 → linAt s R cs (34475 + c) = (less1 s (R.zp cs) c 5).1 0) ∧
    (∀ n, n < 73 → linAt s R cs (34567 + n) = testV s (R.zp cs) n + numV (candK s (R.zp cs) (pickK (R.zp cs) n)) 34) ∧
    ∀ h, h < 2 → linAt s R cs (39020 + h) = ltK (less2 s (R.zp cs) · 4) h + indK (R.zp cs) h - s (.inr (3202 + h)) := by
  have F := factsK cs s hg
  have z0 : ∀ x : FP, x - 0 = x := fun x => by grind
  have z1 : ∀ x : FP, 0 - x = -x := fun x => by grind
  refine ⟨fun j h => (Part.lin F.f4a h).trans (z0 _), fun i h => (Part.lin F.f5a h).trans ?_, fun k h => (Part.lin F.f5b h).trans ((z1 _).trans ?_),
    fun c h => (Part.lin F.f10 h).trans (z0 _), fun n h => (Part.lin F.f11 h).trans (z0 _), fun h l => ?_⟩
  · simp only [mv, cnt3, Nat.zero_add]; rfl
  · show - s (.inr (61 + (2816 + k))) = _
    rw [← Nat.add_assoc]
  · rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · exact (Part.lin F.f16a (j := 0) (x := 39020 + 0) (by decide) rfl).trans (congrArg (fun n => _ - s (.inr n)) (show 61 + (3141 + 0) = 3202 + 0 by decide))
    · exact (Part.lin F.f16b (j := 0) (x := 39020 + 1) (by decide) rfl).trans (congrArg (fun n => _ - s (.inr n)) (show 61 + (3142 + 0) = 3202 + 1 by decide))
theorem prodK : (∀ n, n < 9364 → prodAt s R cs n = (bitV s (R.zp cs) (2 * n + 1), bitV s (R.zp cs) (2 * n))) ∧
    (∀ k b, k < 325 → b < 11 → prodAt s R cs (9364 + 11 * k + b) = (gHalf b * slotK s (R.zp cs) b k, slotK s (R.zp cs) b ((648 - k) % 648))) ∧
    (∀ k b, k < 325 → b < 5 → prodAt s R cs (12939 + 5 * k + b) = (slotK s (R.zp cs) b k, slotK s (R.zp cs) b ((648 - k) % 648))) ∧
    (∀ n, n < 255 → prodAt s R cs (16036 + n) = (sqK s (R.zp cs) n, sqK s (R.zp cs) n)) ∧
    ∀ k, k < 146 → prodAt s R cs (22051 + k) =
      (if k % 2 = 0 then (less2 s (R.zp cs) k 4).2 0 else - (less2 s (R.zp cs) k 4).2 0, (less2 s (R.zp cs) k 4).1 1) := by
  have F := factsK cs s hg
  have o : 0 < 1 := by decide
  have g : ∀ {n i : Nat} (f : Nat → FP × FP), i < n → ((List.range n).map f).getD i (0, 0) = f i := fun f h => by
    simp [List.getD_eq_getElem?_getD, h]
  refine ⟨fun n h => ?_, fun k b h h' => (Part.prod hg F.f5b h h').trans (g _ h'), fun k b h h' => (Part.prod hg F.f5c h h').trans (g _ h'),
    fun n h => ?_, fun k h => ?_⟩
  · by_cases c : n < 7800
    · exact Part.prod hg F.f4a c o
    · rw [Part.prod hg F.f4b (j := n - 7800) (by omega) o, show 2 * n + 1 = 15600 + (2 * (n - 7800) + 1) by omega,
        show 2 * n = 15600 + 2 * (n - 7800) by omega]
      rfl
  · by_cases c : n < 128
    · rw [Part.prod hg F.f6a (j := n / 2) (i := n % 2) (by omega) (by omega), sqK, if_pos c]
      by_cases e : n % 2 = 0
      · rw [if_pos e, e]; rfl
      · rw [if_neg e, show n % 2 = 1 by omega]; rfl
    · rw [Part.prod hg F.f6b (i := n - 128) o (by omega), sqK, if_neg c, show n - 127 = n - 128 + 1 by omega]
      exact g _ (by omega)
  · by_cases c : k < 74
    · refine (Part.prod hg F.f16a o c).trans ((g _ c).trans ?_)
      rfl
    · refine (Part.prod hg F.f16b (i := k - 74) o (by omega)).trans ((g _ (by omega)).trans ?_)
      exact congrArg (bitK (less2 s (R.zp cs) · 4)) (show 74 * 1 + (k - 74) = k by omega)
theorem prodLessK : (∀ t c u, t < 5 → c < 92 → u < segs 17 t - 1 →
      prodAt s R cs (pr1 t + c * (segs 17 t - 1) + u) = stepP (less1 s (R.zp cs) c t) u) ∧
    ∀ t i u, t < 4 → i < 146 → u < segs 17 t - 1 → prodAt s R cs (pr2 t + i * (segs 17 t - 1) + u) = stepP (less2 s (R.zp cs) i t) u := by
  have F := factsK cs s hg
  refine ⟨fun t c u ht hc hu => ?_, fun t c u ht hc hu => ?_⟩
  · match t, ht with
    | 0, _ => exact Part.less hg F.f5d hc hu (by show 18728 + (14564 + c * 16 + u) = _; omega)
    | 1, _ => exact Part.less hg F.f6c hc hu (by show 18728 + (16291 + c * 8 + u) = _; omega)
    | 2, _ => exact Part.less hg F.f7 hc hu (by show 18728 + (17027 + c * 4 + u) = _; omega)
    | 3, _ => exact Part.less hg F.f8 hc hu (by show 18728 + (17395 + c * 2 + u) = _; omega)
    | 4, _ => exact Part.less hg F.f9 hc hu (by show 18728 + (17579 + c * 1 + u) = _; omega)
  · match t, ht with
    | 0, _ => exact Part.less hg F.f12 hc hu (by show 18728 + (17671 + c * 16 + u) = _; omega)
    | 1, _ => exact Part.less hg F.f13 hc hu (by show 18728 + (20007 + c * 8 + u) = _; omega)
    | 2, _ => exact Part.less hg F.f14 hc hu (by show 18728 + (21175 + c * 4 + u) = _; omega)
    | 3, _ => exact Part.less hg F.f15 hc hu (by show 18728 + (21759 + c * 2 + u) = _; omega)
theorem outK_eq (u : Val → Fq) (n : Nat) : (R.outK cs s u).p n =
    if n < 2816 then outK s (R.zp cs) n (28092 + n) else if n < 2944 then gamV s (R.zp cs) (n - 2816) else if n < 4480 then 0
    else if n < 4482 then outK s (R.zp cs) (3141 + (n - 4480)) (39020 + (n - 4480)) else if n < 4494 then s (.inr (49 + (n - 4482)))
    else if n < 4543 then s (.inr (n - 4494)) else 0 := by
  have F := factsK cs s hg
  rw [PE.outK_p]
  generalize (keygen realC).out (R.zp cs) = o at F
  simp only [PE.outKp, Par.plc]
  split
  · next h => exact F.os n h
  split
  · exact F.oγ _
  split
  · rfl
  split
  · exact F.ob _ (by omega)
  rfl
end Key
end Threshold.Moulin.Val
