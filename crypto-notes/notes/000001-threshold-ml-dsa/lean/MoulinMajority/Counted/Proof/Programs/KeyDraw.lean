import MoulinMajority.Counted.Proof.Programs.BoxNonce
import MoulinMajority.Counted.Proof.Programs.KeyTries
open Cost Shared.Gauss.Numbers Moulin Moulin.Proof Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Nonce
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Key
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs.Box
open Cost.Data (code)
open Moulin.Proof.Box (Stage)
open Shared.Gauss.Numbers (gaussAt)
variable {Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c c' : Code} {a b m m' π : ℕ}

theorem dot_le (w : Fin 14 → ℤ) (η) : |dot w η| ≤ ∑ k, |w k| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by cases η k <;> simp [sg])
theorem tv_le (ω : Om) : |tv ω| ≤ 2 ^ 17 := by
  have h1 := dot_le M ω.1; have h2 := dot_le V ω.1
  rw [show ∑ k, |M k| = 56090 by decide] at h1; rw [show ∑ k, |V k| = 14728 by decide] at h2
  have h3 : |lc ω| ≤ 7 := (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ 1 fun k _ => by cases ω.2 k <;> simp [bt]).trans (by simp))
  have h4 : |lb ω| ≤ 7364 := by have := two_lb ω; rw [abs_le] at *; omega
  have h5 : |lb ω * lc ω| ≤ 7364 * 7 := (abs_mul _ _).trans_le (mul_le_mul h4 h3 (abs_nonneg _) (by norm_num))
  have := two_la ω
  unfold tv; rw [abs_le] at *; omega
theorem hd_le (g h) : |Hd g h| ≤ 1 := by unfold Hd Pal; split_ifs <;> simp
class Tame (y : Fin 11264 → ℤ) : Prop where out : ∀ g, |y g| ≤ 2 ^ 31
instance {x : Block} : Tame x.nonce := ⟨fun g => by
  have : |∑ h, Hd g h * tv (x.2 h)| ≤ 2 ^ 31 := (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ 17) fun h _ => (abs_mul _ _).trans_le
      ((mul_le_mul (hd_le g h) (tv_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))).trans (by simp))
  unfold Block.nonce sign; split_ifs <;> simpa using this⟩
theorem size_of_abs {z : ℤ} (h : |z| ≤ 2 ^ 31) : (code z).size ≤ 36 := by
  rw [abs_le] at h; have := size_int z; have : z.natAbs.size ≤ 32 := Nat.size_le.2 (by omega); omega
theorem pairs_made : Made 200 fun c => ∀ E (x : Pair) w, pairOf' 50 x w → Ev E w x (pairs 50) c (2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E x w h => ?_, ?_⟩
  · refine (((refit (ev_fst' h.1)).two (refit (ev_snd'' h.2))).as ?_).le (by decide +kernel)
    rintro _ ⟨u, u', rfl, p, p'⟩
    exact ⟨⟨p.1, p'.1⟩, (Nat.succ_le_succ (Nat.add_le_add p.2 p'.2)).trans (by decide +kernel)⟩
  · exact Sized.out.trans (by decide +kernel)
def oneTry (y : Fin 11264 → ℤ) (i : Fin 4) (a u : Both Fp) : Attempt :=
  ⟨Proof.slice y i, 0, 0, a, (fun k => (u.1 k).valMinAbs, fun k => (u.2 k).valMinAbs), 0, .made⟩
theorem oneTry_made : Made (2 ^ 12) fun c => ∀ E (x : (Fin 11264 → ℤ) × Fin 4 × Both Fp × Both Fp) w, Tame x.1 →
    _root_.Cost.both (table (sized 48)) (_root_.Cost.both (sized 4) (_root_.Cost.both offset offset)) x w → Ev E w (oneTry x.1 x.2.1 x.2.2.1 x.2.2.2) keyTry c (2 ^ 24) := by
  apply Exists.intro; refine ⟨fun E x w t h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have h1 : Ev E w (Proof.slice x.1 x.2.1) (pairOf' 36) _ _ := (inferInstance : Ev E w (Proof.slice x.1 x.2.1) (pairOf' 48) _ _).as fun _ p =>
      ⟨fun k => ⟨(p.1 k).1, (p.1 k).1 ▸ size_of_abs (t.out _)⟩, fun k => ⟨(p.2 k).1, (p.2 k).1 ▸ size_of_abs (t.out _)⟩⟩
    have h2 : Ev E w ((fun k => (x.2.2.2.1 k).valMinAbs, fun k => (x.2.2.2.2 k).valMinAbs) : Pair) (pairOf' 50) _ _ :=
      (inferInstance : Ev E w _ (_root_.Cost.both (table (sized _)) (table (sized _))) _ _).as fun _ p =>
        ⟨fun k => sized_le (by decide +kernel) (p.1 k), fun k => sized_le (by decide +kernel) (p.2 k)⟩
    have h3 := h2.comp (pairs_made.spec E _)
    have h4 : Ev E w (0 : Pair) (pairOf' 64) _ _ := (inferInstance : Ev E w ((0, 0) : Pair) (pairOf' 3) _ _).as fun _ p =>
      ⟨fun k => sized_le (by decide) (p.1 k), fun k => sized_le (by decide) (p.2 k)⟩
    have h5 : Ev E w x.2.2.1 offset _ _ := inferInstance
    refine (evTryKey (s := ⟨fun _ _ => id⟩) (h := (h1.two (h5.two (h3.two (h4.two evMade)))).as ?_)).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, p1, _, _, rfl, p2, _, _, rfl, p3, _, _, rfl, p4, p5⟩
    exact ⟨p1, p2, p3, p4, p5⟩
  · exact Sized.out.trans (by decide +kernel)
instance evOneTry {y i s u ρ} [t : Tame y] [h : Ev E v (y, i, s, u) ρ c m]
    [p : _root_.Cost.Sub ρ (_root_.Cost.both (table (sized 48)) (_root_.Cost.both (sized 4) (_root_.Cost.both offset offset)))] :
    Ev E v (oneTry y i s u) keyTry (.comp oneTry_made.code c) (m + 2 ^ 24 + 1) :=
  h.useAs' p fun w => oneTry_made.spec E (y, i, s, u) w t
def fourTries (y : Fin 11264 → ℤ) (s u : Fin 4 → Both Fp) : Fin 4 → Attempt := fun i => oneTry y i (s i) (u i)
theorem fourTries_made : Made (2 ^ 13) fun c => ∀ E (x : (Fin 11264 → ℤ) × (Fin 4 → Both Fp) × (Fin 4 → Both Fp)) w, Tame x.1 →
    _root_.Cost.both (table (sized 48)) (_root_.Cost.both (table offset) (table offset)) x w → Ev E w (fourTries x.1 x.2.1 x.2.2) (table keyTry) c (2 ^ 27) := by
  apply Exists.intro; refine ⟨fun E x w t h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    exact Ev.le (by unfold fourTries; infer_instance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evFourTries {y s u ρ} [t : Tame y] [h : Ev E v (y, s, u) ρ c m]
    [p : _root_.Cost.Sub ρ (_root_.Cost.both (table (sized 48)) (_root_.Cost.both (table offset) (table offset)))] :
    Ev E v (fourTries y s u) (table keyTry) (.comp fourTries_made.code c) (m + 2 ^ 27 + 1) :=
  h.useAs' p fun w => fourTries_made.spec E (y, s, u) w t
theorem made_eq (s) : made s = (unif (Block × (Fin 4 → Both Fp))).map fun x => fourTries x.1.nonce s x.2 := by
  unfold made fourTries oneTry; with_reducible rfl
theorem made_made : Made (2 ^ 15) fun c => ∀ (E : Library) [Dice E] [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R)
    (s : Fin 4 → Both Fp) w, table offset s w → _root_.Cost.Ex E δ J w (sample (made s)) (table keyTry) c (2 ^ 42 + 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun E _ _ δ Q R J s w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    rw [made_eq]
    exact Ex.mono inferInstance (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) exMade [Dice E] [Flips E] {s ρ} [h : Ev E v s ρ c m] [p : _root_.Cost.Sub ρ (table offset)] :
    _root_.Cost.Ex E δ J v (sample (made s)) (table keyTry) (.comp made_made.code c) (m + (2 ^ 42 + 2 ^ 30) + 1) :=
  Ex.from h fun w g => made_made.spec E δ Q R J s w (p.out _ _ g)

def inRange : _root_.Cost.Rep ℤ := fun u w => w = code u ∧ |u| < 2 ^ 80
theorem near_made (two : Bool) : Made 30 fun c => ∀ (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) (x : Row × ℤ) w,
    _root_.Cost.both row inRange x w → _root_.Cost.Ex E δ J w (sample (gauss (Chain.width (if two then x.1.d2 else x.1.d1)) (x.2 / Moulin.P))) (sized 64) c (π + 40) := by
  refine ⟨.comp (.draw 4) (.pair (ap .add (ap .add (.num 1) (ap .add .fst .fst)) (.num two.toNat)) .snd), fun E δ π g Q R J x w h => ?_,
    by cases two <;> decide +kernel⟩
  obtain ⟨⟨k, e, e'⟩, e'', l⟩ := h
  rw [e]
  refine (Ex.from (x := ()) (r := fun _ u => u = code (1 + 2 * (code k).nat + two.toNat, x.2)) (n := 39) ⟨_, _, rfl, ?_, ?_⟩
    fun _ u => u ▸ g.near Q R J k two x.2 l).mono (fun _ _ => id) (by omega)
  · simp only [Val.fst, Val.snd] at *; rw [e', e'', two_mul]; rfl
  · simp only [Val.fst, Val.snd] at *; rw [e']; cases k <;> cases two <;> decide +kernel
instance exNear1 [Gauss E δ π] {r : Row} {u : ℤ} [h : Ev E v (r, u) (_root_.Cost.both row inRange) c m] :
    _root_.Cost.Ex E δ J v (sample (gauss (Chain.width r.d1) (u / Moulin.P))) (sized 64) (.comp (near_made false).code c) (m + (π + 40) + 1) :=
  Ex.from h ((near_made false).spec E δ π Q R J (r, u))
instance exNear2 [Gauss E δ π] {r : Row} {u : ℤ} [h : Ev E v (r, u) (_root_.Cost.both row inRange) c m] :
    _root_.Cost.Ex E δ J v (sample (gauss (Chain.width r.d2) (u / Moulin.P))) (sized 64) (.comp (near_made true).code c) (m + (π + 40) + 1) :=
  Ex.from h ((near_made true).spec E δ π Q R J (r, u))
instance (priority := 430) evUnfit {x : Pair} {r r'} [h : Ev E v x (fits b (_root_.Cost.both r r')) c m] : Ev E v x (_root_.Cost.both r r') c m :=
  h.as fun _ g => g.1
def numer (r : Row) (τ : Attempt) : Pair :=
  (fun k => q * (r.lift1 * τ.x.1 k + (-(r.lift1 * τ.a.1 k)).val) + τ.e.1 k,
    fun k => q * (r.lift2 * τ.x.2 k + (-(r.lift2 * τ.a.2 k)).val) + τ.e.2 k)
theorem numer_lt {l : ℕ} {x e : ℤ} (y : Fp) (hl : l < 2 ^ 18) (hx : (code x).size ≤ 36) (he : (code e).size ≤ 50) :
    |q * (l * x + y.val) + e| < 2 ^ 80 := by
  have := size_int x; have := size_int e
  have h1 : x.natAbs < 2 ^ 33 := Nat.size_le.1 (by omega); have h2 : e.natAbs < 2 ^ 47 := Nat.size_le.1 (by omega)
  have h3 : (l * x).natAbs ≤ 2 ^ 18 * 2 ^ 33 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hl.le h1.le
  have h4 : y.val < 16476570255361 := ZMod.val_lt y
  rw [show ((q : ℕ) : ℤ) = 8380417 from rfl, abs_lt]
  generalize l * x = z at *
  omega
theorem numer_made : Made (2 ^ 12) fun c => ∀ E (x : Row × Attempt) w, _root_.Cost.both row keyTry x w →
    Ev E w (numer x.1 x.2) (_root_.Cost.both (table inRange) (table inRange)) c (2 ^ 27) := by
  apply Exists.intro; refine ⟨fun E x w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    obtain ⟨⟨k, e, -⟩, ⟨x1, x2⟩, -, -, -, ⟨⟨e1, e2⟩, -⟩, -⟩ := h
    have l : x.1.lift1 < 2 ^ 18 ∧ x.1.lift2 < 2 ^ 18 := by rw [e]; cases k <;> decide
    exact (Ev.as (e := numer x.1 x.2) (r := _root_.Cost.both (table (sized _)) (table (sized _))) (by unfold numer; infer_instance) fun _ p => ⟨fun i => ⟨(p.1 i).1, numer_lt _ l.1 ((x1 i).1 ▸ (x1 i).2) ((e1 i).1 ▸ (e1 i).2)⟩,
      fun i => ⟨(p.2 i).1, numer_lt _ l.2 ((x2 i).1 ▸ (x2 i).2) ((e2 i).1 ▸ (e2 i).2)⟩⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem around_made : Made (2 ^ 13) fun c => ∀ (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) (x : Row × Attempt) w,
    _root_.Cost.both row keyTry x w → _root_.Cost.Ex E δ J w (sample (Shared.Gauss.Numbers.gaussAt (Chain.width x.1.d1) (Chain.width x.1.d2) (centre x.1 x.2))) (pairOf' 64) c
      (2 ^ 28 + 2816 * π) := by
  apply Exists.intro; refine ⟨fun E δ π _ Q R J x w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    exact (Ex.once (fun n : Pair => sample (Shared.Gauss.Numbers.gaussAt (Chain.width x.1.d1) (Chain.width x.1.d2) (fun k => n.1 k / Moulin.P, fun k => n.2 k / Moulin.P)))
      (numer_made.spec E x w h) fun z => by unfold Shared.Gauss.Numbers.gaussAt; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log', Nat.mul_add]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) exAround [Gauss E δ π] {r τ ρ} [h : Ev E v (r, τ) ρ c m] [p : _root_.Cost.Sub ρ (_root_.Cost.both row keyTry)] :
    _root_.Cost.Ex E δ J v (sample (Shared.Gauss.Numbers.gaussAt (Chain.width r.d1) (Chain.width r.d2) (centre r τ))) (pairOf' 64) (.comp around_made.code c)
                  (m + (2 ^ 28 + 2816 * π) + 1) := Ex.from h fun w g => around_made.spec E δ π Q R J (r, τ) w (p.out _ _ g)
end MoulinMajority.Counted.Programs.Key
