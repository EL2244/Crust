import Cost.Proof.ShapeMore
import Rime.Counted.Proof.Library.BlocksPad
import Rime.Counted.Proof.Library.BytesSig
import Rime.Counted.Proof.Steering.BestEq
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}

namespace Quick
scoped instance (priority := 1100) {x : ℕ} [h : Ev E v (x % 2 ^ 8) (sized a) c m] : Ev E v (Fin.ofNat 256 (x % 2 ^ 8)) (sized 9) c m :=
  (h.fin (Nat.mod_mod _ _)).tight (Nat.succ_le_succ (Nat.size_le.2 (Fin.isLt _)))
end Quick
theorem ext_made (M : ℕ) : Made (wd M + 90) fun c => ∀ E P j u w, table (upto M) P u → upto 1023 j w →
    Ev E (pair u w) (ext M P j) (upto M) c (3 * wd M + 110) :=
  ⟨_, fun E P j u w p p' => by
    have : Has _ P u := ⟨p⟩; have : Has _ j w := ⟨p'⟩; have : Fixed M := ⟨⟩
    exact (Ev.upto (by unfold ext; infer_instance) (ext_le (fun k => (p k).2) j)).le (by norm_num [wd_eq, size_log]; omega),
    Sized.out.trans (by norm_num [wd_eq, size_log]; omega)⟩
instance {M P j} [h : Ev E v P (table (upto M)) c m] [h' : Ev E v j (upto N) c' m'] [l : Le N 1023] :
    Ev E v (ext M P j) (upto M) (.comp (ext_made M).code (.pair c c')) (m + m' + 1 + (3 * wd M + 110) + 1) :=
  h.via h' fun u w p p' => (ext_made M).spec E P j u w p ⟨p'.1, p'.2.trans l.out⟩
abbrev grid : _root_.Cost.Rep Grid := table (table (upto 65536))
abbrev scores : _root_.Cost.Rep (Fin 256 → Fin 256 → ℕ) := table row
namespace Quick
scoped instance {x y : Val} [h : Ev E v x itself c m] [h' : Ev E v y itself c' m'] : Ev E v (pair x y) itself (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g']; rfl
scoped instance {x : ℕ} [h : Ev E v x (sized a) c m] : Ev E v (num x) itself c m := h.as fun _ g => g.1
end Quick
def leaf (S : Fin 256 → ℕ) (s : Fin 256) : Val := pair (num (S s)) (num 0)
def grow (S : Fin 256 → ℕ) (T : Fin 256 → Val) (e : ℕ) (s : Fin 256) : Val :=
  pair (num (S s)) (pair (T s) (T (.ofNat _ ((s.val + e) % 2 ^ 8))))
def Strides (S : Fin 256 → ℕ) (e : ℕ) (T : Fin 256 → Val) : Prop := ∀ s y, e * y < 256 →
  (T s).get (y.bits.flatMap (fun b => [true, b]) ++ [false]) = num (S (.ofNat _ ((s.val + e * y) % 2 ^ 8)))
theorem ofNat_self (s : Fin 256) : Fin.ofNat 256 (s.val % 2 ^ 8) = s := Fin.ext (by have := s.isLt; rw [Fin.val_ofNat]; omega)
theorem Strides.leaf (S) : Strides S 256 (In.leaf S) := fun s y h => by
  obtain rfl : y = 0 := by omega
  rw [mul_zero, add_zero, ofNat_self]; rfl
theorem Strides.grow {S e T} (h : Strides S (2 * e) T) : Strides S e (In.grow S T e) := fun s y l => by
  induction y using Nat.binaryRec' with
  | zero => rw [mul_zero, add_zero, ofNat_self]; rfl
  | bit b y g _ =>
    rw [Nat.bits_append_bit _ _ g]
    cases b <;> simp only [Nat.bit_false, Nat.bit_true] at l ⊢
    · exact (h s y (by linarith)).trans (by rw [show 2 * e * y = e * (2 * y) by ring])
    · refine (h _ y (by nlinarith)).trans (congrArg (fun x => num (S (.ofNat _ x))) ?_)
      rw [Fin.val_ofNat, show e * (2 * y + 1) = e + 2 * e * y by ring]; omega
def grown (S : Fin 256 → ℕ) : Fin 256 → Val := [128, 64, 32, 16, 8, 4, 2, 1].foldl (grow S) (leaf S)
theorem strides_grown (S) : Strides S 1 (grown S) :=
  .grow (.grow (e := 2) (.grow (e := 4) (.grow (e := 8) (.grow (e := 16) (.grow (e := 32) (.grow (e := 64) (.grow (e := 128) (.leaf S))))))))
theorem rowOf_made : Made 500 fun c => ∀ E r w, upto 43 r w → Ev E w (rowOf (scoreAt r)) scores c 507400 :=
  ⟨_, fun E r w p => by
    have : Has _ r w := ⟨p⟩
    have b (i) : scoreAt r i ≤ 1849 := (Nat.pow_le_pow_left ((Nat.sub_le ..).trans p.2) 2).trans (by norm_num)
    have S : Ev E w (scoreAt r) (table (sized _)) _ _ := Ev.as (e := scoreAt r) (r := table (sized _)) (by unfold scoreAt; infer_instance) fun _ => id
    have G := S.once (f := grown) (r' := table itself) fun z => Ev.foldl (r := sized 9) (k := 8) (table itself)
      ((inferInstance : Ev E z.w (lit [128, 64, 32, 16, 8, 4, 2, 1]) _ _ _).as fun _ g => g.1 ▸
        many_code (l := [128, 64, 32, 16, 8, 4, 2, 1]) fun x e => ⟨rfl, by revert x; decide +kernel⟩)
      (by unfold leaf; infer_instance) fun _ => by unfold grow; infer_instance
    have T := G.once (f := fun T s => pair (T s) (num 0)) (r' := table itself) fun _ => inferInstance
    refine (T.as fun _ g x y => ?_).le (by decide +kernel)
    rw [g x]
    exact ⟨(strides_grown _ x y (by omega)).trans (by rw [one_mul]; rfl), b _⟩, Sized.out.trans (by decide +kernel)⟩
theorem rowsAt_made : Made 430 fun c => ∀ E (z : Held (both scores (both grid (both grid (sized 5 : _root_.Cost.Rep (Fin 8)))))),
    Ev E z.w (rowsAt z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (seq (sixes row) 256) c 886900 :=
  ⟨_, fun E z => (Ev.toSeq (by unfold rowsAt; infer_instance)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem keysAt_made : Made 420 fun c => ∀ E (z : Held grid),
    Ev E z.w (fun (j : Fin 513) k => keysAt z.a (j + k)) (table (seq (sixes (sized 9)) 256)) c 1707100 :=
  ⟨_, fun E z => (Ev.tails (Ev.toSeq (n := 513 + 256) (by unfold keysAt; infer_instance))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {X Y} [h : Ev E v X (seq (sixes row) 256) c m] [h' : Ev E v Y (seq (sixes (sized 9)) 256) c' m'] :
    Ev E v (∑ k ∈ range 256, hit (X k) (Y k)) (sized 23) (.comp score_made.code (.pair c c')) (m + m' + 1 + 104230 + 1) :=
  h.via h' fun u w p p' => (score_made.spec E X Y u w p p').as fun _ g => sized_le (by decide +kernel) (upto_sized g)
instance {R W A h} [g : Ev E v (R, W, A, h) (both scores (both grid (both grid (sized 5)))) c m] :
    Ev E v (rowsAt R W A h) (seq (sixes row) 256) (.comp rowsAt_made.code c) (m + 886900 + 1) :=
  g.comp fun w p => rowsAt_made.spec E ⟨(R, W, A, h), w, p⟩
theorem wd8 : wd 8 = 5 := by decide +kernel
def bestOf (z : ℕ × Grid × Grid × Grid) : Fin 4096 :=
  ((List.finRange 4096).argmin (scoreOf (rowsAt (rowOf (scoreAt z.1)) z.2.1 z.2.2.2) fun j k => keysAt z.2.2.1 (j + k))).getD 0
theorem best_made : Made 2100 fun c => ∀ E (z : Held (both (upto 43) (both grid (both grid grid)))), Ev E z.w (bestOf z.a) (sized 14) c 439600000 :=
  ⟨_, fun E z => by
    have R := (inferInstance : Want E z.w z.a.1 (upto 43) _ _).out.comp (rowOf_made.spec E z.a.1)
    have X := Ev.once (E := E) (v := z.w) (x := (rowOf (scoreAt z.a.1), z.a.2.1, z.a.2.2.2)) (r := both scores (both grid grid))
      (f := fun y => rowsAt y.1 y.2.1 y.2.2) (r' := table (seq (sixes row) 256)) inferInstance fun y =>
        evTable (s := fun _ => _) (h := fun i => have : Has (sized 5) i.a i.w := ⟨wd8 ▸ i.ok⟩; inferInstance)
    have Y := (inferInstance : Ev E z.w z.a.2.2.1 grid _ _).once (f := fun A (j : Fin 513) k => keysAt A (j + k)) (keysAt_made.spec E)
    have h := Ev.once (E := E) (v := z.w) (x := (rowsAt (rowOf (scoreAt z.a.1)) z.a.2.1 z.a.2.2.2, fun (j : Fin 513) k => keysAt z.a.2.2.1 (j + k)))
      (r := both (table (seq (sixes row) 256)) (table (seq (sixes (sized 9)) 256)))
      (f := fun y => ((List.finRange 4096).argmin (scoreOf y.1 y.2)).getD 0) ((X.two Y).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩)
      fun y => Ev.wantCode (h := by unfold scoreOf; infer_instance)
    exact (h.tight (b := 14) (Small.out _ |>.trans (by decide +kernel))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
