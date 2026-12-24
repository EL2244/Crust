import Rime.Counted.Proof.Samplers.Accept
import Rime.Proof.Lemmas.Sampler.Bound
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
namespace Samplers
open Rime.Lemmas.Sampler
theorem held_made [Data α] (b : ℕ) (x : α) : Made (b + 1) fun c => (code x).size ≤ b → ∀ E v, Ev E v x (sized b) c b := by
  by_cases h : (code x).size ≤ b
  · exact ⟨quote (code x), fun _ E v => ⟨_, _, run_quote E v _, ⟨rfl, h⟩, h⟩, by rw [size_quote]; omega⟩
  · exact ⟨.id, fun g => absurd g h, by simp [Code.size]⟩
def bitsAt : _root_.Cost.Rep (ℕ → Bool) := fun X w => ∀ p < 5440, ∃ x < 2 ^ 32, w.get (num (p / 32)).path = num x ∧ x.testBit (p % 32) = X p
theorem code_bool (y : Bool) : code y = num y.toNat := by cases y <;> rfl
theorem ev_low {x : ℕ} {y : Bool} (h : Ev E v x (sized a) c m) (e : y.toNat = x % 2) : Ev E v y (sized 2) (ap .low c (.num 1)) (m + 2 + 1 + (a + 2) + 1) :=
  (h.low (ev_num 1 2)).as fun _ t => have : _ = code y := t.1.trans (by rw [code_bool, e]; rfl); ⟨this, this ▸ Small.out y⟩
theorem ev_toNat {y : Bool} (h : Ev E v y (sized a) c m) : Ev E v y.toNat (sized a) c m := h.as fun _ t => ⟨t.1.trans (code_bool y), t.2⟩
theorem ev_bit {X : ℕ → Bool} {p : ℕ} (h : Ev E v X bitsAt c m) (h' : Ev E v p (sized 14) c' m') (l : p < 5440) :
    Ev E v (X p) (sized 2) (.comp (ap .low (ap .shr (ap .get .fst (ap .shr .snd (.num 5))) (ap .low .snd (.num 5))) (.num 1)) (.pair c c'))
      (m + m' + 156) :=
  (h.via h' fun u w g g' => by
    obtain ⟨x, hx, e, e'⟩ := g p l
    have P : Ev E (pair u w) p (sized 14) .snd 1 := ev_snd g'
    have A := (P.shr (ev_num 5 4)).tight (b := 9) (size_lt.2 (by omega))
    have B := (P.low (ev_num 5 4)).tight (b := 6) (size_lt.2 (by omega))
    have C : Ev E (pair u w) x (sized 33) _ _ := (ev_fst (r := fun _ t => t = u) (x := ()) rfl).op .get A fun _ _ hu hu' =>
      ⟨by rw [hu, hu'.1]; exact sized_num.2 ⟨e, size_lt.2 hx⟩, Nat.mul_le_mul_left 2 hu'.2⟩
    exact ev_low (C.shr B) (by rw [← e', Nat.toNat_testBit]; rfl)).le (by omega)
theorem bitsNat_succ (X : ℕ → Bool) (pos : ℕ → ℕ) (k : ℕ) : bitsNat X pos (k + 1) = (X (pos 0)).toNat + bitsNat X (fun t => pos (t + 1)) k * 2 ^ 1 := by
  simp only [bitsNat, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  congr 1
  · cases X (pos 0) <;> rfl
  · exact congrArg List.sum (List.map_congr_left fun t _ => by simp only [Function.comp, Nat.succ_eq_add_one]; split_ifs <;> simp [pow_succ])
abbrev hornerCode (k : ℕ) (c : Code) : Code := upTo k (.num 0)
  (ap .add (.comp c (.pair (.comp .fst .fst) (ap .sub (.num (k - 1)) (.comp .snd .fst)))) (ap .shl .snd (.num 1)))
theorem ev_bits {f : ℕ → Bool} (k : ℕ) (hk : k ≤ 60) (h : ∀ j < k, Ev E (pair v (num j)) (f j) (sized 2) c m) :
    Ev E v (bitsNat f id k) (sized (k + 1)) (hornerCode k c) (k * (m + 2 * k + 73) + 20) :=
  (Ev.upTo (m := m + 2 * k + 44) (fun i s => s = num (bitsNat f (fun t => k - i + t) i)) (ev_num 0 1) (fun _ e => e.1) (fun i hi s e => by
      have S : Ev E (pair (pair v (num i)) s) (bitsNat f (fun t => k - i + t) i) (sized k) .snd 1 :=
        ev_snd (sized_num.2 ⟨e, le_trans (size_lt.2 (bitsNat_lt ..)) hi⟩)
      have s₁ : (k - 1).size ≤ 6 := Nat.size_le.2 (by omega); have s₂ : i.size ≤ 6 := Nat.size_le.2 (by omega)
      have B : Ev E (pair (pair v (num i)) s) (f (k - 1 - i)).toNat (sized 2) _ (30 + m + 1) := Ev.comp (e := ()) (r := fun _ t => t = pair v (num (k - 1 - i)))
        (c := .pair (.comp .fst .fst) (ap .sub (.num (k - 1)) (.comp .snd .fst))) ⟨_, 3 + ((k - 1).size + 1 + 3 + 1 + ((k - 1).size + i.size + 1) + 1) + 1, rfl, rfl, by omega⟩
        fun _ t => t ▸ ev_toNat (h _ (by omega))
      refine ((Ev.plus B (S.shl (ev_num 1 2) le_rfl)).as fun _ t => t.1.trans (congrArg num ?_)).le (by omega)
      rw [bitsNat_succ, show k - (i + 1) + 0 = k - 1 - i by omega]; congr 3; funext t; omega)
    fun s e => sized_num.2 ⟨by simpa [← Function.id_def] using e, size_lt.2 (bitsNat_lt ..)⟩).le (by
      have : k.size ≤ 6 := Nat.size_le.2 (by omega)
      nlinarith)
theorem strided_made (a k : ℕ) : Made (wd a + 2 * wd k + 130) fun c => a ≤ 396 → k ≤ 36 → ∀ E (X : ℕ → Bool) (g : ℕ) u w, bitsAt X u → upto 43 g w →
    Ev E (pair u w) (bitsNat X (fun t => a + 44 * t + g) k) (sized (k + 1)) c (k * (2 * k + 350) + 60) :=
  ⟨_, fun ha hk E X g u w p p' => by
    have A : Ev E (pair u w) (a + g) (sized 10) _ _ := (Ev.plus (ev_num a 10 (size_lt.2 (by omega))) (ev_snd (sized_le (b := 7) (by decide +kernel) (upto_sized p')))).tight
      (size_lt.2 (by have := p'.2; omega))
    have H := (Ev.beside' (ev_fst p) A).comp fun s q => ev_bits (f := fun t => X (a + 44 * t + g)) k (by omega) fun j hj =>
      have J : Ev E (pair s (num j)) j (sized 7) .snd 1 := ev_snd ⟨rfl, size_lt.2 (by omega)⟩
      have G : Ev E (pair s (num j)) (a + g) (sized 10) (.comp .snd .fst) 3 := ⟨_, _, rfl, q.2, le_rfl⟩
      have P : Ev E (pair s (num j)) (a + 44 * j + g) (sized 14) _ _ := (Ev.plus G (inferInstance : Ev E _ (44 * j) (sized _) _ _)).as fun _ t =>
        sized_num.2 ⟨t.1.trans (congrArg num (by ring)), size_lt.2 (by have := p'.2; omega)⟩
      ev_bit (⟨_, 3, rfl, q.1, le_rfl⟩ : Ev E (pair s (num j)) X bitsAt (.comp .fst .fst) 3) P (by have := p'.2; omega)
    exact H.le (by simp only [show wd 44 = 7 by decide +kernel]; nlinarith), Sized.out.trans (by
      have := Nat.size_le_size (Nat.sub_le k 1); simp only [wd_eq, sz, show Nat.size 44 = 6 ∧ Nat.size 5 = 3 by decide +kernel]; omega)⟩
theorem lo_made : Made 500 fun c => ∀ E (X : ℕ → Bool) (g : ℕ) u w, bitsAt X u → upto 43 g w → Ev E (pair u w) (loOf X g) (sized 61) c 47200 :=
  ⟨_, fun E X g u w p p' => by
    have l := p'.2; have : Has (sized 7) g w := ⟨sized_le (by decide +kernel) (upto_sized p')⟩
    have A := (inferInstance : Ev E (pair u w) (2040 + g) (sized _) _ _).tight (b := 13) (size_lt.2 (by omega))
    have B := (inferInstance : Ev E (pair u w) (2143 + 2 * g) (sized _) _ _).tight (b := 13) (size_lt.2 (by omega))
    have H := (Ev.beside' (ev_fst p) (Ev.beside' A B)).comp fun s q => ev_bits (f := fun t => X (1980 + t) ^^ X (2040 + g + t) ^^ X (2143 + 2 * g + t)) 60 le_rfl
      fun j hj =>
      have J : Ev E (pair s (num j)) j (sized 7) .snd 1 := ev_snd ⟨rfl, size_lt.2 (by omega)⟩
      have T : Ev E (pair s (num j)) X bitsAt (.comp .fst .fst) 3 := ⟨_, 3, rfl, q.1, le_rfl⟩
      have b₁ := ev_bit T ((Ev.plus (ev_num 1980 12 (by decide +kernel)) J).as fun _ => sized_le (by decide)) (by omega)
      have b₂ := ev_bit T (Ev.plus (⟨_, 5, rfl, q.2.1, le_rfl⟩ : Ev E (pair s (num j)) (2040 + g) (sized 13) (.comp .fst (.comp .snd .fst)) 5) J) (by omega)
      have b₃ := ev_bit T (Ev.plus (⟨_, 5, rfl, q.2.2, le_rfl⟩ : Ev E (pair s (num j)) (2143 + 2 * g) (sized 13) (.comp .snd (.comp .snd .fst)) 5) J) (by omega)
      ev_low (Ev.plus (Ev.plus (ev_toNat b₁) (ev_toNat b₂)) (ev_toNat b₃))
        (by cases X (1980 + j) <;> cases X (2040 + g + j) <;> cases X (2143 + 2 * g + j) <;> rfl)
    exact H.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ladder_made : Made 200 fun c => ∀ k E (X : ℕ → Bool) (ws : List ℕ) (a s : ℕ) u t, bitsAt X u → many (sized 13) k ws t → s ≤ 24 →
    a + s * ws.length < 5440 + s → wsum ws (fun _ => true) 0 < 2 ^ 16 → k ≤ 127 →
    Ev E (pair (pair u t) (code (a, s))) (wsum ws (fun r => X (a + s * r)) 0) (sized 17) c (k * 290 + 40) :=
  ⟨_, fun k E X ws a s u t p p' hs ha hw hk => by
    have L : Ev E (pair (pair u t) (code (a, s))) ws (many (sized 13) k) (.comp .snd .fst) 3 := ⟨_, _, rfl, p', le_rfl⟩
    have le (d r : List ℕ) (e : ws = d ++ r) : wsum d (fun r => X (a + s * r)) 0 < 2 ^ 16 := by
      have := wsum_le_all d (fun r => X (a + s * r)) 0; rw [e, wsum_append] at hw; omega
    have H := L.walk (e := wsum ws (fun r => X (a + s * r)) 0) (s₁ := fun y t => sized 17 y t.snd) (x := ()) (s₀ := fun _ z => z = pair (num a) (num 0))
      (c' := .pair (.comp .fst .snd) (.num 0)) (m' := 5) (m'' := 260) (fun d z => z = pair (num (a + s * d.length)) (num (wsum d (fun r => X (a + s * r)) 0)))
      ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => e) (fun d y r e w z q e' => by
        have l : d.length + 1 ≤ ws.length := by rw [e]; simp
        have l' : a + s * d.length < 5440 := by have := Nat.mul_le_mul_left s l; rw [Nat.mul_succ] at this; omega
        have P : Ev E (pair (pair (pair (pair u t) (code (a, s))) z) w) (a + s * d.length) (sized 14) (.comp .fst (.comp .snd .fst)) 5 :=
          ⟨_, _, rfl, by rw [e']; exact ⟨rfl, size_lt.2 (by omega)⟩, le_rfl⟩
        have S : Ev E (pair (pair (pair (pair u t) (code (a, s))) z) w) (wsum d (fun r => X (a + s * r)) 0) (sized 17) (.comp .snd (.comp .snd .fst)) 5 :=
          ⟨_, _, rfl, by rw [e']; exact ⟨rfl, size_lt.2 (le d _ e)⟩, le_rfl⟩
        have D : Ev E (pair (pair (pair (pair u t) (code (a, s))) z) w) s (sized 6) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 :=
          ⟨_, _, rfl, ⟨rfl, size_lt.2 (by omega)⟩, le_rfl⟩
        have B := ev_bit (⟨_, 7, rfl, p, le_rfl⟩ : Ev E (pair (pair (pair (pair u t) (code (a, s))) z) w) X bitsAt (.comp .fst (.comp .fst (.comp .fst .fst))) 7) P l'
        have N := B.branch (e := wsum (d ++ [y]) (fun r => X (a + s * r)) 0) (r := exact) (fun _ => test_bool)
          (fun b => (Ev.plus S (ev_snd q)).as fun _ t => t.1.trans (by rw [wsum_append]; simp [wsum, b]))
          fun b => S.as fun _ t => t.1.trans (by rw [wsum_append]; simp [wsum, b])
        exact (((Ev.plus P D).two N).as fun _ ⟨_, _, e₁, g, g'⟩ => by rw [e₁, g.1, g', List.length_append]; simp [code, Nat.mul_succ, add_assoc]).le (by decide))
      fun z e => by rw [e]; exact ⟨rfl, size_lt.2 (le ws [] (by simp))⟩
    refine (H.comp fun _ g => ev_snd' g).le ?_
    have : k.size ≤ 7 := Nat.size_le.2 (by omega)
    nlinarith, Sized.out.trans (by decide +kernel)⟩
end Samplers
end Rime.Counted
