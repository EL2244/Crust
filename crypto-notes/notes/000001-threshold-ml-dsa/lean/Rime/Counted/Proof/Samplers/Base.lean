import Rime.Counted.Proof.Library.IntTest
import Rime.Counted.Proof.Library.Math
import Rime.Counted.Proof.Library.MathBase
import Rime.Counted.Proof.Library.Potential.Kept
import Rime.Counted.Proof.Port
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

instance rowFact {x φ} [L : Lends E x φ] : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
theorem row_facts : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5 ∧ 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.K ≤ 244 ∧ 1 ≤ ρ.L ∧ ρ.L ≤ 6 ∧ 10 ≤ bits 1 ∧ bits 1 ≤ 13 ∧
    ρ.nb ≤ 9 := by decide +kernel
def cst (b n : ℕ) : Code := .num (n % 2 ^ b)
instance sizedCst : Sized (cst b n) (b + 1) := ⟨Nat.succ_le_succ (Nat.size_le.2 (Nat.mod_lt _ (by positivity)))⟩
theorem ev_cst {N : ℕ} (h : n ≤ N) (h' : N < 2 ^ b) : Ev E v n (upto N) (cst b n) (b + 1) :=
  ⟨_, _, rfl, ⟨congrArg num (Nat.mod_eq_of_lt (h.trans_lt h')), h⟩, sizedCst.out⟩
variable {ρ : Row}
instance partiesLe [h : Fact (ρ ∈ Rime.rows)] : Fact (ρ.n ≤ 5) := ⟨(row_facts ρ h.out).1⟩
instance (priority := 1100) upParties [h : Fact (ρ ∈ Rime.rows)] : Up E v ρ.n 5 (cst 3 ρ.n) 4 := ⟨ev_cst (row_facts ρ h.out).1 (by decide)⟩
instance (priority := 1100) upTries [h : Fact (ρ ∈ Rime.rows)] : Up E v ρ.K 244 (cst 8 ρ.K) 9 :=
  ⟨ev_cst (row_facts ρ h.out).2.2.2.1 (by decide)⟩

section
variable [Data α] {P P' : α → Prop} {x : α}
instance subExact : _root_.Cost.Sub (sized b : _root_.Cost.Rep α) exact := ⟨fun _ _ h => h.1⟩
instance subCoded : _root_.Cost.Sub (coded P) exact := ⟨fun _ _ h => h.1⟩
instance joinExact' : Join (exact : _root_.Cost.Rep α) (sized b) exact := ⟨fun _ _ => id, fun _ _ h => h.1⟩
theorem Ev.small [s : _root_.Cost.Small α b] (h : Ev E v x exact c m) : Ev E v x (sized b) c m := h.as fun _ g => ⟨g, g ▸ s.out x⟩
variable (α) in
class Tight (b : outParam ℕ) : Prop where out : ∀ x : α, (code x).size ≤ b
variable (α) in
class Bound (b : outParam ℕ) : Prop where out : ∀ x : α, (code x).size ≤ b
instance [h : Tight α b] : Bound α b := ⟨h.out⟩
instance (priority := 460) evSmall [s : Bound α b] [h : Ev E v x exact c m] : Ev E v x (sized b) c m := h.as fun _ g => ⟨g, g ▸ s.out x⟩
instance asMaybeExact : AsMaybe (exact : _root_.Cost.Rep (Option α)) exact := ⟨fun o _ h => by subst h; cases o; exacts [rfl, ⟨rfl, rfl⟩]⟩
end
abbrev five' : _root_.Cost.Rep (Vec 5 Fq) := sized 32001
abbrev six : _root_.Cost.Rep (Vec 6 Fq) := sized 38401
abbrev highs : _root_.Cost.Rep High := sized 18433
abbrev wides : _root_.Cost.Rep Wide := sized 38401
abbrev wrapped {t : ℕ} : _root_.Cost.Rep (Wrap t) := sized 23041
abbrev wraps : _root_.Cost.Rep (Masked.Wraps ρ) := sized 5622249
abbrev use : _root_.Cost.Rep Use := coded UseFits

theorem Slim.mono {e : Pair} (h : Slim a e) (l : a ≤ b) : Slim b e :=
  have p : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ one_le_two l
  ⟨fun i => (h.1 i).trans_le p, fun i => (h.2 i).trans_le p⟩
instance subPairs [l : _root_.Cost.Le a b] : _root_.Cost.Sub (pairs a) (pairs b) := ⟨fun _ _ h => ⟨h.1, h.2.mono l.out⟩⟩
instance joinPairs : Join (pairs a) (pairs b) (pairs (max a b)) :=
  ⟨fun _ _ h => ⟨h.1, h.2.mono (le_max_left ..)⟩, fun _ _ h => ⟨h.1, h.2.mono (le_max_right ..)⟩⟩
theorem size_abs {z : ℤ} (h : |z| < 2 ^ n) : (code z).size ≤ n + 4 := by
  have := (size_int z).2.1
  have : z.natAbs.size ≤ n := Nat.size_le.2 (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)
  omega
theorem size_list [Data α] {f : Fin n → α} (h : ∀ i, (code (f i)).size ≤ b) : (code f).size ≤ n * (b + 1) + 1 := by
  have := (code_of_many (many_spine (r := sized b) (f := f) ⟨_, code_listed _, fun i => ⟨rfl, h i⟩⟩ le_rfl)).2
  rwa [List.length_ofFn] at this
theorem Slim.size {e : Pair} (h : Slim b e) : (code e).size ≤ 2816 * (b + 5) + 3 := by
  have := size_list fun i => size_abs (h.1 i); have := size_list fun i => size_abs (h.2 i)
  change (code e.1).size + (code e.2).size + 1 ≤ _; omega
theorem loadPair_made : Made 200 fun c => ∀ b E (e : Pair) w, pairs b e w → Ev E w e (pairOf (b + 4)) c 240000 :=
  ⟨_, fun b E e w p => by
    have h₁ : Ev E w e.1 (listed (sized (b + 4))) .fst 1 :=
      ⟨_, _, rfl, ⟨_, p.1 ▸ code_listed e.1, fun i => ⟨rfl, size_abs (p.2.1 i)⟩⟩, le_rfl⟩
    have h₂ : Ev E w e.2 (listed (sized (b + 4))) .snd 1 :=
      ⟨_, _, rfl, ⟨_, p.1 ▸ code_listed e.2, fun i => ⟨rfl, size_abs (p.2.2 i)⟩⟩, le_rfl⟩
    exact (((h₁.load fun z => ev_id z.ok).two (h₂.load fun z => ev_id z.ok)).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 340) evLoadPair {e : Pair} [h : Ev E v e (pairs b) c m] :
    Ev E v e (pairOf (b + 4)) (.comp loadPair_made.code c) (m + 240000 + 1) := h.comp (loadPair_made.spec b E e)
theorem storePair_made : Made 200 fun c => ∀ a a' b E (e : Pair) w, both (table (sized a)) (table (sized a')) e w → Slim b e →
    Ev E w e (pairs b) c 350000 :=
  ⟨_, fun a a' b E e w p s => (((ev_fst p.1).store.two (ev_snd' p.2).store).as
    fun _ ⟨_, _, e, g, g'⟩ => ⟨by rw [e, g, g']; rfl, s⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem Ev.storePair {e : Pair} {a' : ℕ} (h : Ev E v e (both (table (sized a)) (table (sized a'))) c m) (s : Slim b e) :
    Ev E v e (pairs b) (.comp storePair_made.code c) (m + 350000 + 1) := h.comp fun w p => storePair_made.spec a a' b E e w p s
theorem store_made (n : ℕ) : Made (wd n + 60) fun c => ∀ (α : Type) [Data α] a b E (f : Fin n → α) w, table (sized a) f w →
    (∀ i, (code (f i)).size ≤ b) → Ev E w f (sized (n * (b + 1) + 1)) c (n * (7 * wd n + 40) + wd n + 14) :=
  ⟨_, fun α _ a b E f w p s => by
    have : Fixed n := ⟨⟩
    exact ((ev_id p).store.as fun _ g => ⟨g, g ▸ size_list s⟩).le (by simp only [wd_eq]; nlinarith),
    Sized.out.trans (by simp only [wd_eq, sz]; omega)⟩
theorem Ev.out' [Data α] {f : Fin n → α} (h : Ev E v f (table (sized a)) c m) (s : ∀ i, (code (f i)).size ≤ b) :
    Ev E v f (sized (n * (b + 1) + 1)) (.comp (store_made n).code c) (m + (n * (7 * wd n + 40) + wd n + 14) + 1) :=
  h.comp fun w p => (store_made n).spec α a b E f w p s
theorem fq_size (y : Fq) : (code y).size ≤ 24 := (Small.out y).trans (by rw [wd_eq]; decide +kernel)
theorem fin_size (h : n ≤ 2 ^ b) (i : Fin n) : (code i).size ≤ b + 1 := Nat.succ_le_succ (Nat.size_le.2 (i.2.trans_le h))
instance : Tight (Fin 1024) 11 := ⟨fin_size (b := 10) (by decide)⟩
instance : Tight (Fin (2 ^ 23)) 24 := ⟨fin_size le_rfl⟩
instance [h : Fact (ρ ∈ Rime.rows)] : Tight (Fin ρ.n) 4 := ⟨fin_size (b := 3) (by have := (row_facts ρ h.out).1; omega)⟩
instance [h : Fact (ρ ∈ Rime.rows)] : Tight (Fin ρ.K) 9 := ⟨fin_size (b := 8) (by have := (row_facts ρ h.out).2.2.2.1; omega)⟩
instance [e : Is (8 * n + 2) a] : Tight (Fin n → Fin 256) a := ⟨e.out ▸ Small.out⟩
class Places (n : ℕ) (N : outParam ℕ) : Prop where out : n ≤ N
instance [Fixed n] : Places n n := ⟨le_rfl⟩
instance (priority := 1100) [h : Fact (ρ ∈ Rime.rows)] : Places ρ.n 5 := ⟨(row_facts ρ h.out).1⟩
instance (priority := 1100) [h : Fact (ρ ∈ Rime.rows)] : Places ρ.K 244 := ⟨(row_facts ρ h.out).2.2.2.1⟩
instance (priority := 900) [Data α] {N} [h : Tight α b] [l : Places n N] [e : Is (N * (b + 1) + 1) a] : Tight (Fin n → α) a :=
  ⟨fun f => (size_list fun i => h.out (f i)).trans (by have := Nat.mul_le_mul_right (b + 1) l.out; have := e.out; omega)⟩
class ToCode [Data α] (r : _root_.Cost.Rep α) (c : outParam Code) (n : outParam ℕ) : Prop where out : ∀ E x w, r x w → Ev E w x exact c n
instance [Data α] {r : _root_.Cost.Rep α} [s : _root_.Cost.Sub r exact] : ToCode r .id 1 := ⟨fun _ _ _ p => ev_id (s.out _ _ p)⟩
theorem Ev.toCode [Data α] {x : α} {r} (h : Ev E v x r c m) [s : ToCode r c' m'] : Ev E v x exact (.comp c' c) (m + m' + 1) :=
  h.comp (s.out E x)
theorem matIn_made : Made 300 fun c => ∀ E (A : Mat), Ev E (code A) A mat c 600000 :=
  ⟨_, fun E A => by
    have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E (code A) A _ .id 1 := ⟨_, _, rfl, listed_code (listed_code (listed_code one)) A, le_rfl⟩
    exact Ev.le (hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 350) evMatIn {A : Mat} [h : Ev E v A (sized a) c m] : Ev E v A mat (.comp matIn_made.code c) (m + 600000 + 1) :=
  h.comp fun _ p => p.1 ▸ matIn_made.spec E A

def sparse (W : ℕ) : _root_.Cost.Rep Challenge := coded fun c => (∀ k, |c k| ≤ 1) ∧ #{k | c k ≠ 0} ≤ W
class Weight (r : _root_.Cost.Rep Challenge) (W : outParam ℕ) : Prop where out : ∀ c w, r c w → sparse W c w
instance {W} : Weight (coded fun c => (∀ k, |c k| ≤ 1) ∧ #{k | c k ≠ 0} ≤ W) W := ⟨fun _ _ => id⟩
theorem loadChal_made : Made 100 fun c => ∀ W E (e : Challenge) w, sparse W e w → Ev E w e ball c 20000 :=
  ⟨_, fun W E e w p => by
    have h₁ : Ev E w e (listed (sized 5)) .id 1 :=
      ⟨_, _, rfl, ⟨_, p.1 ▸ code_listed e, fun i => ⟨rfl, size_abs (n := 1) ((p.2.1 i).trans_lt (by norm_num))⟩⟩, le_rfl⟩
    exact (h₁.load fun z => ev_id z.ok).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev Sets (n k : ℕ) := {C : Finset (Fin n) // #C = k}
def bySets (r : _root_.Cost.Rep α) : _root_.Cost.Rep (Sets n k → α) := fun f w => many r 10 ((sets n k).map f) w
def onSets [Data α] (P : α → Prop) : _root_.Cost.Rep (Sets n k → α) := coded fun f => ∀ C, P (f C)
abbrev pieces : _root_.Cost.Rep (Sets n k → Pair) := onSets (Slim 9)
end Rime.Counted
