import Common.Hops.Proof.Eval
import Rime.Counted.Proof.Library.BytesSig
import Rime.Counted.Proof.Library.EncPack
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common Cost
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
variable {α β : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}

theorem stack_split (b : ℕ) (f : Fin (m * n) → ℕ) :
    stack b f = stack (b * n) fun i : Fin m => stack b fun j : Fin n => f (finProdFinEquiv (i, j)) := by
  simp only [stack, sum_mul]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← pow_add, finProdFinEquiv_apply_val]; congr 2; ring
def chunk (b : ℕ) (f : Fin (12 * 8 * 16) → ℕ) (i : Fin (12 * 8)) : ℕ := stack b fun j : Fin 16 => f (finProdFinEquiv (i, j))
theorem stack_eq (b : ℕ) (f : Fin (6 * 256) → ℕ) : stack b f =
    stack (b * 16 * 8) fun i : Fin 12 => stack (b * 16) fun j : Fin 8 => chunk b f (finProdFinEquiv (i, j)) :=
  (stack_split (m := 12 * 8) (n := 16) b f).trans (stack_split (m := 12) (n := 8) _ _)
theorem chunk4_made : Made 75 fun c => ∀ E f i u w, table (sized 5) f u → sized 8 i w → Ev E (pair u w) (chunk 4 f i) (sized 86) c 6752 :=
  ⟨_, fun E f i u w p p' => have : Has _ f u := ⟨p⟩; have : Has _ i w := ⟨p'⟩
    Ev.le (by unfold chunk; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem chunk10_made : Made 76 fun c => ∀ E f i u w, table (sized 11) f u → sized 8 i w → Ev E (pair u w) (chunk 10 f i) (sized 188) c 11776 :=
  ⟨_, fun E f i u w p p' => have : Has _ f u := ⟨p⟩; have : Has _ i w := ⟨p'⟩
    Ev.le (by unfold chunk; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem party_size (i : Fin (12 * 8)) : (code i).size ≤ 8 := Nat.succ_le_succ (Nat.size_le.2 (i.isLt.trans (by norm_num)))
instance {f i} [h : Ev E v f (table (sized 5)) c m] [h' : Ev E v i (sized a) c' m'] :
    Ev E v (chunk 4 f i) (sized 86) (.comp chunk4_made.code (.pair c c')) (m + m' + 1 + 6752 + 1) :=
  h.via (h'.tight (party_size i)) (chunk4_made.spec E f i)
instance {f i} [h : Ev E v f (table (sized 11)) c m] [h' : Ev E v i (sized a) c' m'] :
    Ev E v (chunk 10 f i) (sized 188) (.comp chunk10_made.code (.pair c c')) (m + m' + 1 + 11776 + 1) :=
  h.via (h'.tight (party_size i)) (chunk10_made.spec E f i)
theorem bitPack_eq (b : ℕ) (f : Fin (6 * 256) → ℕ) : bitPack b f = Shared.Games.Groups.le (6 * 256 * b / 8)
    (stack (b * 16 * 8) fun i : Fin 12 => stack (b * 16) fun j : Fin 8 => chunk b f (finProdFinEquiv (i, j))) := by
  rw [bitPack_le, ← stack_eq]; rfl
theorem pack4_made : Made 250 fun c => ∀ E (f : Fin (6 * 256) → ℕ) w, table (sized 5) f w → Ev E w (bitPack 4 f) (sized 6146) c 1107300 :=
  ⟨_, fun E f w p => have : Has (table (sized 5) : _root_.Cost.Rep (Fin (12 * 8 * 16) → ℕ)) f w := ⟨p⟩
    Ev.le (by rw [bitPack_eq]; exact Enc.wide _ Ev.wantCode) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem pack10_made : Made 255 fun c => ∀ E (f : Fin (6 * 256) → ℕ) w, table (sized 11) f w → Ev E w (bitPack 10 f) (sized 15362) c 2242600 :=
  ⟨_, fun E f w p => have : Has (table (sized 11) : _root_.Cost.Rep (Fin (12 * 8 * 16) → ℕ)) f w := ⟨p⟩
    Ev.le (by rw [bitPack_eq]; exact Enc.wide _ Ev.wantCode) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem Ev.ofCells [Data α] {f : Fin n → α} (h : Ev E v (List.ofFn f) (many (sized b) k) c m) : Ev E v f (sized (n * (b + 1) + 1)) c m :=
  h.as fun _ g => by have := code_of_many g; rw [List.length_ofFn] at this; exact this
theorem Ev.mapCells [Data β] {f : Fin n → α} {g : α → β} {r : _root_.Cost.Rep α} (h : Ev E v (List.ofFn f) (many r n) c m)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (g z.a) (sized b) c' m') : Ev E v (fun i => g (f i)) (sized (n * (b + 1) + 1))
      (walk (walk c (.num 0) (.pair (atCell c') (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst)))
      (m + 1 + n * (5 + m' + 1 + 3 + 1 + n.size + 23) + 16 + 1 + n * (5 + n.size + 23) + 16) :=
  Ev.ofCells (k := n) (by
    have := (inferInstance : Ev E v ((List.ofFn f).map g) (many (sized b) n) _ _)
    rwa [List.map_ofFn] at this)
theorem cellsOf [Data α] {f : Fin n → α} {r : _root_.Cost.Rep α} (e : ∀ i, r (f i) (code (f i))) : Ev E (code f) (List.ofFn f) (many r n) .id 1 :=
  ev_id (many_spine ⟨_, code_listed f, e⟩ le_rfl)
theorem fq_sized (y : Fq) : sized 24 y (code y) := ⟨rfl, (Small.out y).trans (by decide +kernel)⟩
theorem high_eq (t : Vec 6 Fq) : high t = fun i => Fin.ofNat 1024 (((t i).val + 4095) / 2 ^ 13 % 2 ^ 10) := funext fun i => by
  have := ZMod.val_lt (t i)
  refine Fin.ext ?_
  simp only [high_form, modpm, Fin.val_ofNat, q] at *
  split_ifs <;> omega
theorem high_fast : Made 130 fun c => ∀ E (t : Vec 6 Fq), Ev E (code t) (high t) (sized 18433) c 322600 :=
  ⟨_, fun E t => by
    rw [high_eq]
    exact (Ev.mapCells (g := fun y : Fq => Fin.ofNat 1024 ((y.val + 4095) / 2 ^ 13 % 2 ^ 10)) (cellsOf fun i => fq_sized _)
      fun z => Ev.fin (b := 10 + 1) (x := (z.a.val + 4095) / 2 ^ 13 % 2 ^ 10) inferInstance (by rw [Fin.val_ofNat]; omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem cast_eq {z : ℤ} (h : |z| < 2 ^ 40) :
    (z : Fq).val = (if z < 0 then 2196876034048 - z.natAbs else z.natAbs) % lit q := by
  have := ZMod.val_intCast (n := q) z
  rw [abs_lt] at h; simp only [lit, q] at *; split_ifs <;> omega
theorem modq_fast (n : ℕ) : Made 180 fun c => ∀ E (x : Vec n ℤ), (∀ i, (code (x i)).size ≤ 44 ∧ |x i| < 2 ^ 40) →
    Ev E (code x) (modq x) (sized (n * 256 * (24 + 1) + 1)) c (n * 256 * (1280 + 2 * (n * 256).size) + 40) :=
  ⟨_, fun E x p => (Ev.mapCells (g := fun y : ℤ => (y : Fq))
      (cellsOf (r := fun z w => sized 44 z w ∧ |z| < 2 ^ 40) fun i => ⟨⟨rfl, (p i).1⟩, (p i).2⟩)
      fun z => have : Has _ z.a z.w := ⟨z.ok.1⟩
        Ev.tight (Ev.zmod inferInstance (cast_eq z.ok.2)) (fq_sized _).2).le (by
          generalize (n * 256).size = s; norm_num [wd_eq, size_log]; nlinarith), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
