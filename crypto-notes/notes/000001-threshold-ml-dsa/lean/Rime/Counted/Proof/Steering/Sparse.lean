import Rime.Counted.Proof.Steering.Cells
import Rime.Counted.Proof.Steering.SparseEq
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
variable {α β : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}

def below (n : ℕ) (r : _root_.Cost.Rep α) : _root_.Cost.Rep (ℕ → α) := fun f w => ∀ i < n, r (f i) (w.get (num i).path)
theorem Ev.below {f : ℕ → α} {r : _root_.Cost.Rep α} (h : Ev E v (fun i : Fin n => f i) (table r) c m) : Ev E v f (In.below n r) c m :=
  h.as fun _ g i e => g ⟨i, e⟩
theorem Ev.readBelow {f : ℕ → α} {r : _root_.Cost.Rep α} {i : ℕ} (h : Ev E v f (In.below n r) c m) (h' : Ev E v i (sized b) c' m') (e : i < n) :
    Ev E v (f i) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ g g' => ⟨g'.1 ▸ g i e, Nat.mul_le_mul_left 2 g'.2⟩
theorem extAll_made (M : ℕ) : Made (wd M + 170) fun c => ∀ E a, wd M ≤ a → ∀ z : Held (table (upto M)),
    Ev E z.w (ext M z.a) (below 768 (sized a)) c (768 * (3 * wd M + 184) + 21) :=
  ⟨_, fun E a l z => (Ev.below (Ev.tabulate fun j => (inferInstance : Want E _ (ext M z.a j.a) (upto M) _ _).out.as
    fun _ g => sized_le l (upto_sized g))).le (by (conv_lhs => norm_num [wd_eq, size_log]); rw [wd_eq, size_log]; omega), Sized.out.trans (by norm_num [wd_eq, size_log]; omega)⟩
theorem Ev.recell [Data α] {l : List α} {r : _root_.Cost.Rep α} (h : Ev E v l (many (sized a) k) c m) (e : ∀ x ∈ l, r x (code x)) (e' : l.length ≤ n) :
    Ev E v l (many r n) c m := h.as fun _ g => (code_of_many g).1 ▸ (many_code e).le e'
theorem starts_made : Made 275 fun c => ∀ E W (x : Challenge) w, table (sized 5) x w → #{k | x k ≠ 0} ≤ W →
    Ev E w (starts x) (many (upto 512) W) c 94600 :=
  ⟨_, fun E W x w p l => have : Has _ x w := ⟨p⟩
    (Ev.recell (by unfold starts; infer_instance) (fun a e => ⟨rfl, starts_le x a e⟩) (starts_length x ▸ l)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev termRound : Code :=
  ap .add (.comp .snd .fst) (ap .get (.comp .fst (.comp .fst .fst)) (ap .add .snd (.comp .fst (.comp .snd (.comp .fst .fst)))))
theorem termSum_made : Made 70 fun c => ∀ E a b W (X : ℕ → ℕ) (L : List ℕ) (k : Fin 256) u w t, W < 2 ^ b → below 768 (sized (a + 1)) X u →
    sized 9 k w → many (upto 512) W L t → Ev E (pair u (pair w t)) (termSum X L k) (sized (a + b + 1)) c (W * (2 * a + 2 * b + 90) + 20) :=
  ⟨walk (.comp .snd .snd) (.num 0) termRound, fun E a b W X L k u w t l p p' p'' => by
    have mem : ∀ {d : List ℕ} {t}, many (upto 512) W d t → ∀ y ∈ d, y ≤ 512 := fun g y e => by
      obtain ⟨f, -, h⟩ := listed_of_many g; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e; exact (h ⟨i, hi⟩).2
    have bound (d : List ℕ) (h : ∀ y ∈ d, y ≤ 512) (e : d.length ≤ W) : (termSum X d k).size ≤ a + b := by
      have : (d.map fun y => X (y + k)).sum ≤ (d.map fun y => X (y + k)).length • 2 ^ a := List.sum_le_card_nsmul _ _ fun z g => by
        obtain ⟨y, g', rfl⟩ := List.mem_map.1 g
        exact (Nat.size_le.1 (Nat.le_of_succ_le_succ (sized_num.1 (p _ (by have := h y g'; have := k.isLt; omega))).2)).le
      rw [List.length_map, smul_eq_mul] at this
      exact Nat.size_le.2 (this.trans_lt (by rw [pow_add, mul_comm]; exact Nat.mul_lt_mul_of_pos_left (e.trans_lt l) (by positivity)))
    refine (Ev.walk (x := ()) (s₀ := fun _ s => s = num 0) (m := 3) (m' := 1) (m'' := 2 * a + b + 67) (fun d s => s = num (termSum X d k))
      ⟨_, _, rfl, p'', le_rfl⟩ ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ => id) (fun d y r e _ s ⟨g, g'⟩ hs => ?_)
      fun s hs => sized_num.2 ⟨hs, Nat.succ_le_succ (bound L (mem p'') p''.1)⟩).le (by
        have := Nat.mul_le_mul_left W (Nat.size_le.2 l); nlinarith)
    subst g
    have h1 : Ev E (pair (pair (pair u (pair w t)) s) (num y)) (termSum X d k) (sized (a + b + 1)) (.comp .snd .fst) 3 :=
      ⟨_, _, rfl, sized_num.2 ⟨hs, Nat.succ_le_succ (bound d (fun z h => mem p'' z (by simp [e, h]))
        (by have := p''.1; rw [e, List.length_append] at this; omega))⟩, le_rfl⟩
    have h2 : Ev E (pair (pair (pair u (pair w t)) s) (num y)) X _ (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p, le_rfl⟩
    have h3 : Ev E (pair (pair (pair u (pair w t)) s) (num y)) k.val (sized 9) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 :=
      ⟨_, _, rfl, p', le_rfl⟩
    have h4 : Ev E (pair (pair (pair u (pair w t)) s) (num y)) y (sized 11) .snd 1 :=
      ⟨_, _, rfl, sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩, le_rfl⟩
    have := k.isLt
    have h5 := Ev.readBelow h2 ((inferInstance : Ev E _ (y + k.val) (sized _) _ _).tight (b := 11)
      (Nat.succ_le_succ (Nat.size_le.2 (by omega)))) (by omega)
    exact ((inferInstance : Ev E _ (termSum X d k + X (y + k)) (sized _) _ _).le (by omega)).as fun _ g => by
      rw [g.1]; simp [termSum, code], by decide +kernel⟩
theorem columns_made : Made 130 fun c => ∀ E a b W, W < 2 ^ b → ∀ z : Held (both (below 768 (sized (a + 1))) (many (upto 512) W)),
    Ev E z.w (termSum z.a.1 z.a.2) (table (sized (a + b + 1))) c (256 * (W * (2 * a + 2 * b + 90) + 95) + 20) :=
  ⟨_, fun E a b W l z => (Ev.tabulate fun k => (evVal (c := .pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst))) (n := 9) rfl).comp
    fun _ e => (show _ = _ from e) ▸ termSum_made.spec E a b W _ _ k.a z.w.fst k.w z.w.snd l z.ok.1
      ⟨k.ok.1, k.ok.1 ▸ Nat.succ_le_succ (Nat.size_le.2 k.a.isLt)⟩ z.ok.2).le (by norm_num [wd_eq, size_log]; omega), Sized.out.trans (by decide +kernel)⟩

theorem chal_cells {x : Challenge} (h : ∀ k, |x k| ≤ 1) (k) : sized 5 (x k) (code (x k)) := ⟨rfl, by
  obtain g | g | g : x k = 0 ∨ x k = 1 ∨ x k = -1 := by have := abs_le.1 (h k); omega
  all_goals rw [g]; decide +kernel⟩
theorem loadChal {x : Challenge} (h : ∀ k, |x k| ≤ 1) : Ev E (code x) x (table (sized 5)) (loadVec_made 256).code 19737 :=
  ((loadVec_made 256).spec ℤ _ E x (chal_cells h)).le (by decide +kernel)
def valGrid (y : Vec n Fq) (i : Fin n) (k : Fin 256) : ℕ := (y (finProdFinEquiv (i, k))).val
theorem scale_eq {x : Challenge} (h : ∀ k, |x k| ≤ 1) (y : Vec n Fq) :
    scale x y = fun p => (lane 31 (termSum (lanes 31 q (valGrid y)) (starts x) p.modNat) p.divNat : Fq) := funext fun p => by
  have : (starts x).length ≤ 256 := starts_length x ▸ (card_filter_le ..).trans (by simp)
  rw [lane_sum (G := valGrid y) (fun i k => (ZMod.val_lt _).le) (by simp only [q]; omega),
    termSum_cast (P := valGrid y p.divNat) (B := 0) (u := fun e => y (finProdFinEquiv (p.divNat, e))) (fun k => ⟨(ZMod.val_lt _).le, by simp [valGrid]⟩)
      (by rw [mul_zero, ZMod.natCast_self]) h]
  simp [scale, ringMul]
instance {s x i} [Fixed s] [h : Ev E v (x / 2 ^ (lit s * i) % 2 ^ s) (sized a) c m] : Ev E v (lane s x i) (sized a) c m := h
theorem wide_q : wd (stack 31 fun _ : Fin 5 => q) = 148 ∧ wd (stack 31 fun _ : Fin 6 => q) = 179 := by decide +kernel
theorem scale5_fast : Made 1500 fun c => ∀ E W (x : Challenge) (y : Vec 5 Fq), (∀ k, |x k| ≤ 1) → #{k | x k ≠ 0} ≤ W → W ≤ 256 →
    Ev E (code (x, y)) (scale x y) (sized 32001) c (3420000 + 103000 * W) :=
  ⟨_, fun E W x y hx l l' => by
    have L := (Ev.onCode (codeFst (E := E) (y := y)) (loadChal hx)).comp fun w p => starts_made.spec E W x w p l
    have G := (Ev.onCode (codeSnd (E := E) (x := x)) ((loadVec_made _).spec Fq (sized (wd q)) E y fun i => ⟨rfl, Small.out _⟩)).once
      (f := fun y => packed 31 (valGrid y)) (r' := table (upto (stack 31 fun _ : Fin 5 => q))) fun z => Ev.tabulate fun k =>
        Ev.upto (by unfold packed valGrid; infer_instance) (packed_le (fun _ _ => (ZMod.val_lt _).le) _)
    have X := G.once (f := ext (stack 31 fun _ : Fin 5 => q)) ((extAll_made _).spec E (147 + 1) (by decide +kernel))
    have C := (bothOf X L).once (f := fun z => termSum z.1 z.2) (columns_made.spec E 147 9 W (by omega))
    rw [scale_eq hx, lanes_eq (G := valGrid y) fun _ _ => (ZMod.val_lt _).le]
    refine (Ev.ofCells (k := 5 * 256) (b := 24) ((C.once (f := fun C p => (lane 31 (C p.modNat) p.divNat : Fq)) (r' := listed (sized 24))
      fun z => Ev.listBy fun p => Ev.tight inferInstance (fq_sized _).2).as fun _ g => many_spine g le_rfl)).le ?_
    rw [wide_q.1]
    norm_num [wd_eq, size_log]; omega, Sized.out.trans (by decide +kernel)⟩
theorem scale6_fast : Made 1500 fun c => ∀ E W (x : Challenge) (y : Vec 6 Fq), (∀ k, |x k| ≤ 1) → #{k | x k ≠ 0} ≤ W → W ≤ 256 →
    Ev E (code (x, y)) (scale x y) (sized 38401) c (4290000 + 119000 * W) :=
  ⟨_, fun E W x y hx l l' => by
    have L := (Ev.onCode (codeFst (E := E) (y := y)) (loadChal hx)).comp fun w p => starts_made.spec E W x w p l
    have G := (Ev.onCode (codeSnd (E := E) (x := x)) ((loadVec_made _).spec Fq (sized (wd q)) E y fun i => ⟨rfl, Small.out _⟩)).once
      (f := fun y => packed 31 (valGrid y)) (r' := table (upto (stack 31 fun _ : Fin 6 => q))) fun z => Ev.tabulate fun k =>
        Ev.upto (by unfold packed valGrid; infer_instance) (packed_le (fun _ _ => (ZMod.val_lt _).le) _)
    have X := G.once (f := ext (stack 31 fun _ : Fin 6 => q)) ((extAll_made _).spec E (178 + 1) (by decide +kernel))
    have C := (bothOf X L).once (f := fun z => termSum z.1 z.2) (columns_made.spec E 178 9 W (by omega))
    rw [scale_eq hx, lanes_eq (G := valGrid y) fun _ _ => (ZMod.val_lt _).le]
    refine (Ev.ofCells (k := 6 * 256) (b := 24) ((C.once (f := fun C p => (lane 31 (C p.modNat) p.divNat : Fq)) (r' := listed (sized 24))
      fun z => Ev.listBy fun p => Ev.tight inferInstance (fq_sized _).2).as fun _ g => many_spine g le_rfl)).le ?_
    rw [wide_q.2]
    norm_num [wd_eq, size_log]; omega, Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
