-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyCheckRound`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyPad
import MoulinMajority.Counted.Proof.Programs.AlgQuad
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
variable {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ}
abbrev Pairing := InnerProduct

theorem seekUp (E : Library) (v : Val) (n N : ℕ) [h : Up E v n k c m] [l : Le k N] : Ev E v n (upto N) c m :=
  h.ev.as fun _ u => ⟨u.1, u.2.trans l.out⟩

def gaps {K : Type} [_root_.Field K] [Algebra Fp K] (n : ℕ) (x : ℕ → Fp) (a : ℕ) (r : K) : K :=
  ∏ b ∈ range n, if b = a then 1 else r - algebraMap Fp K (x b)
def gapsP (n : ℕ) (x : ℕ → Fp) (a : ℕ) (r : Fp) : Fp := ∏ b ∈ range n, if b = a then 1 else r - x b
theorem prod_erase_range {K : Type} [CommMonoid K] {d : DecidableEq ℕ} (f : ℕ → K) :
    ∏ j ∈ @erase _ d (range n) a, f j = ∏ j ∈ range n, if j = a then 1 else f j := by
  rw [← filter_ne', prod_filter]; exact prod_congr rfl fun j _ => by by_cases e : j = a <;> simp [e]
theorem weightAt_eq (x : ℕ → Fp) (r : Kp) : weightAt (range n) x a r = (gapsP n x a (x a))⁻¹ • gaps n x a r := by
  rw [weightAt, prod_mul_distrib, ← map_prod, prod_inv_distrib, prod_erase_range, prod_erase_range, Algebra.smul_def, mul_comm]
  unfold gaps gapsP; congr!
theorem gaps_map (x : ℕ → Fp) (e : Fp) : gaps n x a (algebraMap Fp Kp e) = algebraMap Fp Kp (gapsP n x a e) := by
  rw [gaps, gapsP, map_prod]; exact prod_congr rfl fun j _ => by split_ifs <;> simp
def weightP (n : ℕ) (x : ℕ → Fp) (e : Fp) (a : ℕ) : Fp := (gapsP n x a (x a))⁻¹ * gapsP n x a e
theorem weightAt_map (x : ℕ → Fp) (e : Fp) (y : Kp) : weightAt (range n) x a (algebraMap Fp Kp e) • y = weightP n x e a • y := by
  rw [weightAt_eq, gaps_map, weightP, smul_assoc, algebraMap_smul, mul_smul]
abbrev spots : _root_.Cost.Rep (ℕ → Fp) := lower 4100 fp
theorem gapsP_made : Made 800 fun g => ∀ E N (x : ℕ → Fp) (n a : ℕ) (r : Fp) u₁ u₂ u₃ u₄, N ≤ 4099 → Has spots x u₁ → Has (upto N) n u₂ →
    Has (upto 4099) a u₃ → Has fp r u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (gapsP n x a r) fp g (N * 17000 + 100) := by
  apply Exists.intro; refine ⟨fun E N x n a r u₁ u₂ u₃ u₄ hN _ _ _ _ => ?_, ?_⟩
  · have h1 := fun (i : Held (upto N)) (_ : i.a < n) =>
      have : Has (upto 4099) i.a i.w := ⟨i.ok.1, i.ok.2.trans hN⟩
      seekAs E (pair (pair (pair (pair u₁ u₂) u₃) u₄) i.w) (if i.a = a then 1 else r - x i.a) fp
    have : N.size ≤ 13 := Nat.size_le.2 (by omega)
    refine (ev_prod (f := fun b => if b = a then 1 else r - x b) (N := N) Ev.want h1).le ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left N (show _ ≤ 17000 from ?_)) _) _) _) (by omega)
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (show 2 * N.size ≤ 26 by omega) _) _) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_gapsP {x : ℕ → Fp} {r : Fp} (N : ℕ) (hN : N ≤ 4099) (h₁ : Ev E v x spots c₁ m₁) (h₂ : Ev E v n (upto N) c₂ m₂)
    (h₃ : Ev E v a (upto 4099) c₃ m₃) (h₄ : Ev E v r fp c₄ m₄) : Ev E v (gapsP n x a r) fp
      (.comp gapsP_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + (N * 17000 + 100) + 4) :=
  use4 h₁ h₂ h₃ h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => gapsP_made.spec E N x n a r _ _ _ _ hN ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
theorem inv_made : Made 2000 fun g => ∀ E (z : Held fp), Ev E z.w z.a⁻¹ fp g (2 ^ 20 + 2 ^ 17) :=
  ⟨_, fun _ _ => Ev.le (seekAs _ _ _ _) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem unders_made : Made 3000 fun g => ∀ E N (x : ℕ → Fp) (n : ℕ) u₁ u₂, N ≤ 4099 → Has spots x u₁ → Has (upto N) n u₂ →
    Ev E (pair u₁ u₂) (fun a => (gapsP n x a (x a))⁻¹) (lower n fp) g (N * (N * 17000 + 2 ^ 21) + 20) := by
  apply Exists.intro; refine ⟨fun E N x n u₁ u₂ hN _ p => ?_, ?_⟩
  · have : N.size ≤ 13 := Nat.size_le.2 (by omega)
    refine (ev_lower (m := N * 17000 + 2 ^ 20 + 2 ^ 18) (ev_snd p.out) fun i l =>
      have : Has (upto 4099) i.a i.w := ⟨i.ok.1, i.ok.2.trans hN⟩
      ((ev_gapsP N hN (seek E _ x) (⟨_, 3, rfl, p.out, le_rfl⟩ : Ev E (pair (pair u₁ u₂) i.w) n (upto N) (.comp .snd .fst) 3) (ev_snd this.out)
        (Ev.le (n := 100) (ev_at (n := 4100) (seek E _ x) (ev_snd (sized_le (b := 14) (by decide +kernel) (upto_sized this.out)))
          (Nat.lt_succ_of_le this.out.2)) (by decide +kernel))).comp fun u q => inv_made.spec E ⟨_, u, q⟩).le (by omega)).le ?_
    rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_left N (by omega)) (by omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev prefixCode (d c₁ g c : Code) : Code := .comp .snd (upToBy d (.pair c₁ (.num 0))
  (.pair (.comp g (.pair (.comp .fst .snd) (.comp c .fst))) (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd)))))
theorem ev_prefix [CommMonoid γ] {r t : _root_.Cost.Rep γ} {f : ℕ → γ} [A : Muls r t c' m' g k] (hn : Ev E v n (upto N) d j) (hN : N < 2 ^ 13)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v (fun a => ∏ b ∈ range a, f b) (lower n t) (prefixCode d c' g c) (N * (m + k + 100) + m' + j + 20) := by
  have := A.sub
  have hs : N.size ≤ 13 := Nat.size_le.2 hN
  refine ((Ev.upToBy (m := m + k + 50) (e := ()) (r' := fun _ s => lower n t (fun a => ∏ b ∈ range a, f b) s.snd)
    (fun i s => t (∏ b ∈ range i, f b) s.fst ∧ lower i t (fun a => ∏ b ∈ range a, f b) s.snd) hn
    ((A.one E v).two (ev_num 0 1)) (fun _ ⟨_, _, e, p, _⟩ => e ▸ ⟨p, fun _ l => absurd l (Nat.not_lt_zero _)⟩) (fun i e s u => ?_)
    fun _ u => u.2).comp (m' := 1) fun _ u => ⟨_, _, rfl, u, le_rfl⟩).le (by
      have := Nat.mul_le_mul_left N (show m + k + 50 + 2 * N.size + 17 ≤ m + k + 100 by omega); omega)
  have l := e.le.trans hn.most
  have := Nat.size_le_size l
  have h1 := call2 (f := (· * ·)) (A.mul E) (⟨_, 3, rfl, u.1, le_rfl⟩ : Ev E (pair (pair v (num i)) s) _ t (.comp .fst .snd) 3)
    (h ⟨i, num i, rfl, l⟩ e).inRound
  have h2 : Ev E (pair (pair v (num i)) s) () (fun _ w => w = s.snd.put (num i).path s.fst)
      (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd))) 40 :=
    ⟨_, 3 + (3 + 3 + 1) + 1 + 2 * (i.size + 1) + 1, rfl, rfl, by omega⟩
  refine ((h1.two h2).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, p, rfl⟩
  refine ⟨by rw [prod_range_succ]; exact p, fun a g => ?_⟩
  show t _ ((s.snd.put (num i).path s.fst).get (num a).path)
  rw [get_put]; split_ifs with e'
  · obtain rfl := Val.num.inj e'; exact u.1
  · exact u.2 a (lt_of_le_of_ne (by omega) fun q => e' (congrArg num q))
theorem prod_apart [CommMonoid γ] (f : ℕ → γ) (h : a < n) : ∏ b ∈ range n, (if b = a then 1 else f b) =
    (∏ b ∈ range a, f b) * ∏ b ∈ range (n - 1 - a), f (n - 1 - b) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = a + 1 + k := ⟨n - a - 1, by omega⟩
  rw [prod_range_add, prod_range_succ, if_pos rfl, mul_one, show a + 1 + k - 1 - a = k by omega,
    ← prod_range_reflect (fun x => if a + 1 + x = a then 1 else f (a + 1 + x)) k]
  exact congrArg₂ _ (prod_congr rfl fun b e => if_neg (mem_range.1 e).ne) (prod_congr rfl fun b e => by
    have := mem_range.1 e
    rw [if_neg (by omega), show a + 1 + (k - 1 - b) = a + 1 + k - 1 - b by omega])
theorem weights_made : Made 6400 fun g => ∀ E (x : ℕ → Fp) (n : ℕ) (r : Kp) u₁ u₂ u₃ u₄, Has spots x u₁ → Has (upto 4099) n u₂ →
    Has four r u₃ → Has (lower n fp) (fun a => (gapsP n x a (x a))⁻¹) u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (fun a => if a < n then weightAt (range n) x a r else 0) (table four) g (105 * 2 ^ 26) := by
  apply Exists.intro; refine ⟨fun E x n r u₁ u₂ u₃ u₄ _ _ _ p => ?_, ?_⟩
  · have h1 := ev_prefix (f := fun b => r - algebraMap Fp Kp (x b)) (seek E (pair (pair (pair u₁ u₂) u₃) u₄) n) (by omega) fun i _ => seek E _ _
    have h2 := ev_prefix (f := fun b => r - algebraMap Fp Kp (x (n - 1 - b))) (seek E (pair (pair (pair u₁ u₂) u₃) u₄) n) (by omega) fun i _ =>
      have := seekUp E (pair (pair (pair (pair u₁ u₂) u₃) u₄) i.w) (n - 1 - i.a) 4099
      have := ev_at (n := 4100) (seek E _ x) (this.as fun _ => upto_sized) (Nat.lt_succ_of_le this.most)
      seek E _ _
    have h3 := fun (z : Held (_root_.Cost.both (lower n four) (lower n four))) (y : Held (lower n fp)) (i : Held (upto 4099)) (l : i.a < n) =>
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (f := z.a.1) (r := four) Ev.want Ev.wantCode l
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (f := z.a.2) (r := four) (x := n - 1 - i.a) (n := n)
        Ev.want Ev.wantCode (by omega)
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (f := y.a) (r := fp) Ev.want Ev.wantCode l
      seekAs E (pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (y.a i.a • (z.a.1 i.a * z.a.2 (n - 1 - i.a))) four
    exact ((ev_pair h1 h2).keep fun u q => ev_table (N := 4099) (have : Has _ _ u := ⟨q⟩; Ev.want) (fun i l => (h3 ⟨_, u, q⟩ ⟨_, u₄, p.out⟩ i l).as fun _ g => by
      rw [if_pos l, weightAt_eq, gaps, prod_apart _ l]; exact g) fun i l => by rw [if_neg (not_lt.2 l)]; exact Blank.out).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem weightsP_made : Made 4200 fun g => ∀ E (x : ℕ → Fp) (n : ℕ) (e : Fp) u₁ u₂ u₃ u₄, Has spots x u₁ → Has (upto 2049) n u₂ →
    Has fp e u₃ → Has (lower n fp) (fun a => (gapsP n x a (x a))⁻¹) u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (fun a => if a < n then weightP n x e a else 0) (table fp) g (5 * 2 ^ 24) := by
  apply Exists.intro; refine ⟨fun E x n r u₁ u₂ u₃ u₄ _ _ _ p => ?_, ?_⟩
  · have h1 := ev_prefix (f := fun b => r - x b) (seek E (pair (pair (pair u₁ u₂) u₃) u₄) n) (by omega) fun i _ => seekAs E _ _ fp
    have h2 := ev_prefix (f := fun b => r - x (n - 1 - b)) (seek E (pair (pair (pair u₁ u₂) u₃) u₄) n) (by omega) fun i _ =>
      have := seekUp E (pair (pair (pair (pair u₁ u₂) u₃) u₄) i.w) (n - 1 - i.a) 4099
      have := ev_at (n := 4100) (seek E _ x) (this.as fun _ => upto_sized) (Nat.lt_succ_of_le this.most)
      seekAs E _ _ fp
    have h3 := fun (z : Held (_root_.Cost.both (lower n fp) (lower n fp))) (y : Held (lower n fp)) (i : Held (upto 2049)) (l : i.a < n) =>
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (f := z.a.1) (r := fp) Ev.want Ev.wantCode l
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (f := z.a.2) (r := fp) (x := n - 1 - i.a) (n := n)
        Ev.want Ev.wantCode (by omega)
      have := ev_at (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (f := y.a) (r := fp) Ev.want Ev.wantCode l
      seekAs E (pair (pair (pair (pair (pair u₁ u₂) u₃) y.w) z.w) i.w) (y.a i.a * (z.a.1 i.a * z.a.2 (n - 1 - i.a))) fp
    exact ((ev_pair h1 h2).keep fun u q => ev_table (N := 2049) (have : Has _ _ u := ⟨q⟩; Ev.want) (fun i l =>
      (h3 ⟨_, u, q⟩ ⟨_, u₄, p.out⟩ i l).as fun _ g => by
      rw [if_pos l, weightP, show gapsP n x i.a r = _ from prod_apart (fun b => r - x b) l]; exact g) fun i l => by rw [if_neg (not_lt.2 l)]; exact Blank.out).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem ev_val4 {x : Kp} {i : Fin 8} (h : Ev E v x four c m) (h' : Ev E v i (sized b) c' m') :
    Ev E v (Check.coords x i) fp (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p.1 i, Nat.mul_le_mul_left 2 p'.2⟩

def xy (c : Pairing) (n : ℕ) : Kp × Kp := (c.x n, c.y n)
def pairing : _root_.Cost.Rep Pairing := fun c w => table (_root_.Cost.both four four) (xy c) w.fst ∧ four c.z w.snd
def rounding : _root_.Cost.Rep Fold := fun R w => upto 2049 R.len (place 0 w) ∧ upto 2048 R.size (place 1 w) ∧ upto 1 R.first (place 2 w) ∧
  spots R.at (place 3 w)
section
variable {C : Pairing} {R : Fold}
scoped instance [h : Ev E v C pairing c m] : Ev E v (xy C) (table (_root_.Cost.both four four)) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
scoped instance [h : Ev E v C pairing c m] : Ev E v C.z four (.comp .snd c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
scoped instance [h : Ev E v (xy C n).1 four c m] : Ev E v (C.x n) four c m := h
scoped instance [h : Ev E v (xy C n).2 four c m] : Ev E v (C.y n) four c m := h
theorem ev_pairing (h : Ev E v (xy C) (table (_root_.Cost.both four four)) c m) (h' : Ev E v C.z four c' m') :
    Ev E v C pairing (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
variable [h : Ev E v R rounding c m]
scoped instance : Ev E v R.len (upto 2049) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) := h.place 0 fun _ u => u.1
scoped instance : Ev E v R.size (upto 2048) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) := h.place 1 fun _ u => u.2.1
scoped instance : Ev E v R.first (upto 1) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) := h.place 2 fun _ u => u.2.2.1
scoped instance : Ev E v R.at spots (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) := h.place 3 fun _ u => u.2.2.2
end
end MoulinMajority.Adaptive.Code.Early
