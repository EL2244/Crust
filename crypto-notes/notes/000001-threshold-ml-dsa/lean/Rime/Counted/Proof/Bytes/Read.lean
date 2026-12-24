import Cost.Proof.Switch
import Rime.Counted.Proof.Bytes.Cut
import Rime.Counted.Proof.Bytes.Defs
open Cost
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes Vec)
open Cost.Data (code)
variable {x : Caps} {E : Library} {v : Val} {c : Code} {j n p s : ℕ} {o : Encoding.Stream}

abbrev c32 : Code := headBytes 32 .snd
abbrev c48 : Code := headBytes 48 .snd
abbrev c64 : Code := headBytes 64 .snd
def imagesCode (x : Caps) (c : Code) : Code := pick c (List.ofFn fun i : Party x.G => widesCode (dealtBy i).length .snd) 0
theorem led_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (dealtBy i).length ≤ 6 :=
  (by decide +kernel : ∀ ρ ∈ Rime.rows, ∀ i : Fin ρ.n, ((sets ρ.n (ρ.t - 1)).filter fun C =>
    (List.finRange ρ.n).find? (· ∉ C.1) = some i).length ≤ 6) _ h i
theorem reach_ge (h : x.ρ ∈ Rime.rows) : 256 ≤ x.L ∧ 64 + 192 * bits 1 * x.ρ.K ≤ x.L ∧ 32 * x.G.width ≤ x.L ∧ x.G.width ≤ 15 ∧
    (∀ i : Party x.G, 64 + 4416 * (dealtBy i).length ≤ x.L) ∧ x.L ≤ 642000 := by
  have wr : 192 * bits 1 * x.ρ.K ≤ 192 * bits x.ρ.t * x.ρ.K :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((show bits 1 ≤ 11 by decide).trans (row_bits h).1))
  have := row_bits h
  have := row_small h; have := parts_le h
  have e : x.L = 100 + 4416 * (pieceSets x.G).length + 32 * x.G.width + 192 * bits x.ρ.t * (x.ρ.K + 4) := rfl
  have w : x.G.width = x.ρ.n + (pieceSets x.G).length := rfl
  rw [mul_add] at e
  refine ⟨by omega, by omega, by omega, by omega, fun i => ?_, Witness.reach_le x h⟩
  have : (dealtBy i).length ≤ (pieceSets x.G).length := List.length_filter_le ..
  omega
variable (h : x.ρ ∈ Rime.rows)
include h
theorem images_ev (P : Ev E v p (sized s) .snd 1) (g : Shows n o p) (e : ∀ i : Party x.G, 64 + 4416 * (dealtBy i).length ≤ n) (i : Party x.G)
    (t : run E c v = pure (num i, j)) : Ev E v (fun k : Fin (dealtBy i).length => o.wide (64 + 4416 * k)) exact (imagesCode x c)
      (2 * s + 14200100 + 5 * j) := by
  have : i.val < x.ρ.n := i.2
  have := (row_small h).1
  have : i.val.size ≤ 3 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul (show i.val + 1 ≤ 5 by omega) (show j + 3 * i.val.size + 6 ≤ j + 15 by omega)
  exact (Ev.pick t (by simp) (wides_ev P g (e i) ((led_le h i).trans (by decide)))).le (by omega)
theorem images_size : (imagesCode x c).size ≤ 5 * c.size + 13000 := by
  have := size_pick (tag := c) (s := 2500) (b := 3) le_rfl (List.ofFn fun i : Party x.G => widesCode (dealtBy i).length .snd) 0 (fun d hd => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    have := led_le h i; have := cut_size (b := 23) le_rfl 11 1536
    refine (each_size le_rfl (by omega) 3).trans ?_
    simp +ground only [Code.size, chopSize] at *) (Nat.size_le.2 (by have := (row_small h).1; simp; omega))
  have l : (List.ofFn fun i : Party x.G => widesCode (dealtBy i).length .snd).length ≤ 5 := by simpa using (row_small h).1
  have := Nat.mul_le_mul_right (c.size + 2500 + 3 + 5) l
  unfold imagesCode; omega
theorem read_sizes : Sized (blocksCode 32 4 x.G.width .snd) 800 ∧ Sized (headBytes (32 * x.G.width) .snd) 50 ∧
    Sized (wrapsCode (bits 1) x.ρ.K .snd) 3000 ∧ ∀ c s [Sized c s], Sized (imagesCode x c) (5 * s + 13000) := by
  have := reach_ge h; have := row_small h
  have : (8 * (32 * x.G.width)).size ≤ 12 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul (show 1536 * bits 1 ≤ 19968 by omega) (show x.ρ.K ≤ 244 by omega)
  have := cut_size (b := bits 1) (B := 13) (by omega) 11 1536
  refine ⟨⟨(each_size le_rfl (by omega) 4).trans (by decide +kernel)⟩, ⟨by simp only [Code.size, Nat.size_one]; omega⟩,
    ⟨(each_size (W := 19968) (by omega) (by omega) 8).trans ?_⟩, fun c s u => ⟨(images_size h).trans (by have := u.out; omega)⟩⟩
  simp +ground only [Code.size, chopSize] at * <;> omega
theorem reading_at : Made 24000 fun c => ∀ E (z : Ora x.T) o p, (∀ rho, z ≠ .a rho) → Shows x.L o p → p.size < 5136002 →
    Ev E (pair (code z) (num p)) (x.C.reading o z) exact c (readWork z) := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ := read_sizes h
  refine ⟨pick (.comp .fst .fst) [pick (.comp .fst (.comp .snd .fst)) [
      c32, c64, c64, c64, pick (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) [c32, c64, c64, c32, c32] 0,
      c64, c64, c64, c64, blocksCode 32 4 x.G.width .snd, c64, c64, c64, c64, c64, headBytes (32 * x.G.width) .snd, c64, c64, c64,
      c32, pick (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) [c32, c32, c32, c48] 0, twoBytes 32 32 .snd, c64, c64,
      twoBytes 32 64 .snd, c32, .pair c64 (imagesCode x (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))))] 0, .id,
    pick (.comp .fst (.comp .snd .fst)) [c64, c64, c64, c64, c64, .pair c64 (wrapsCode (bits 1) x.ρ.K .snd), c64, c64] 0,
    headBytes 256 .snd] 0, fun E z o p hz g l => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain ⟨l₁, l₂, l₃, l₄, hL, -⟩ := reach_ge h
  have := row_small h
  have P : Ev E (pair (code z) (num p)) p (sized 5136002) .snd 1 := ev_snd (sized_num.2 ⟨rfl, l⟩)
  have a := head_ev (m := 32) (M := 32) P g (by omega) le_rfl
  have b := head_ev (m := 64) (M := 64) P g (by omega) le_rfl
  have d := head_ev (m := 48) (M := 48) P g (by omega) le_rfl
  have kk := two_ev (a := 32) (m := 32) P g (by omega) (by omega) (by omega)
  have kd := two_ev (a := 32) (m := 64) P g (by omega) (by omega) (by omega)
  have pad := (blocks_ev (m := 32) (K := 15) 4 P g l₃ l₄ (by decide) (by decide)).le (n := 5240000) (by decide +kernel)
  have box := head_ev (M := 480) P g l₃ (by omega)
  rcases z with z | z | z | z
  · cases z with
    | identity => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 0) (m := 5) rfl rfl a)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | description => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 1) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | other => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 2) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | run => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 3) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | entry e => cases e <;> exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 5) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | round => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 6) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | view => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 7) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | pair => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 8) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | pad => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 9) (m := 5) rfl rfl pad)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | tag => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 10) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | give => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 11) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | group => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 12) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | publicValues => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 13) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | mac => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 14) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | box => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 15) (m := 5) rfl rfl box)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | certify => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 16) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | id => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 17) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | piece => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 18) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | pieceKey => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 19) (m := 5) rfl rfl a)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | rootKey => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 21) (m := 5) rfl rfl kk)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | coin => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 22) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | dealDigest => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 23) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | rho => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 24) (m := 5) rfl rfl kd)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | pairKey => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 25) (m := 5) rfl rfl a)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | image V i s => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 26) (m := 5) rfl rfl (Ev.pairs b (images_ev h P g hL i rfl)))) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | draw _ _ u => cases u with
      | nonce => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 5) rfl rfl (Ev.pick (k := 0) (m := 11) rfl rfl a))) (by simp +ground only [readWork, Heavy, if_true, if_false])
      | role => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 5) rfl rfl (Ev.pick (k := 1) (m := 11) rfl rfl b))) (by simp +ground only [readWork, Heavy, if_true, if_false])
      | kem => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 5) rfl rfl (Ev.pick (k := 2) (m := 11) rfl rfl b))) (by simp +ground only [readWork, Heavy, if_true, if_false])
      | sig => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 5) rfl rfl (Ev.pick (k := 3) (m := 11) rfl rfl a))) (by simp +ground only [readWork, Heavy, if_true, if_false])
      | m => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 5) rfl rfl (Ev.pick (k := 4) (m := 11) rfl rfl a))) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | dealDraw _ u => cases u with
      | coin => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 20) (m := 5) rfl rfl (Ev.pick (k := 0) (m := 9) rfl rfl a))) (by simp +ground only [readWork, Heavy, if_true, if_false])
      | root => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 20) (m := 5) rfl rfl (Ev.pick (k := 1) (m := 9) rfl rfl a))) (by simp +ground only [readWork, Heavy, if_true, if_false])
      | seed => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 20) (m := 5) rfl rfl (Ev.pick (k := 2) (m := 9) rfl rfl a))) (by simp +ground only [readWork, Heavy, if_true, if_false])
      | opening => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.pick (k := 20) (m := 5) rfl rfl (Ev.pick (k := 3) (m := 9) rfl rfl d))) (by simp +ground only [readWork, Heavy, if_true, if_false])
  · exact absurd rfl (hz z)
  · cases z with
    | handle => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 0) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | token => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 1) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | nonce => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 2) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | coin => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 3) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | mask => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 4) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | commit => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 5) (m := 5) rfl rfl (Ev.pairs b (wraps_ev P g (by omega) (by omega) (by omega))))) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | session => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 6) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
    | challenges => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.pick (k := 7) (m := 5) rfl rfl b)) (by simp +ground only [readWork, Heavy, if_true, if_false])
  · exact Ev.le (Ev.pick (k := 3) (m := 3) rfl rfl (head_ev (M := 256) P g l₁ le_rfl)) (by simp +ground only [readWork, Heavy, if_true, if_false])
omit h in
theorem use_at : Made 11000 fun c => ∀ E (u : Use) o p, Shows (useLen u) o p → p.size < 8 * useLen u + 2 →
    Ev E (pair (code u) (num p)) (useRead o u) exact c (blocks u * 37000) := by
  apply Exists.intro (pick (.comp .fst .fst) [_, _, _, _, _, _, _, _, _, _] 0); refine ⟨fun E u o p g l => ?_, ?_⟩
  · have P : Ev E (pair (code u) (num p)) p (sized (8 * useLen u + 2)) .snd 1 := ev_snd (sized_num.2 ⟨rfl, l⟩)
    cases u with
    | id => exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (head_ev (M := 64) P g le_rfl le_rfl)) (by simp only [useLen, blocks]; decide +kernel)
    | mask => exact Ev.le (Ev.pick (k := 1) (m := 3) rfl rfl (blocks_ev (K := 99) 7 P g le_rfl le_rfl (by decide) (by decide))) (by simp only [useLen, blocks]; decide +kernel)
    | nonce => exact Ev.le (Ev.pick (k := 2) (m := 3) rfl rfl (blocks_ev (K := 320) 9 P g le_rfl le_rfl (by decide) (by decide))) (by simp only [useLen, blocks]; decide +kernel)
    | sd => exact Ev.le (Ev.pick (k := 3) (m := 3) rfl rfl (head_ev (M := 48) P g le_rfl le_rfl)) (by simp only [useLen, blocks]; decide +kernel)
    | rnd => exact Ev.le (Ev.pick (k := 4) (m := 3) rfl rfl (head_ev (M := 32) P g le_rfl le_rfl)) (by simp only [useLen, blocks]; decide +kernel)
    | coins => exact Ev.le (Ev.pick (k := 5) (m := 3) rfl rfl (blocks_ev (K := 160) 8 P g le_rfl le_rfl (by decide) (by decide))) (by simp only [useLen, blocks]; decide +kernel)
    | piece => exact Ev.le (Ev.pick (k := 6) (m := 3) rfl rfl (blocks_ev (K := 320) 9 P g le_rfl le_rfl (by decide) (by decide))) (by simp only [useLen, blocks]; decide +kernel)
    | seeds => exact Ev.le (Ev.pick (k := 7) (m := 3) rfl rfl (seeds_ev P g le_rfl)) (by simp only [useLen, blocks]; decide +kernel)
    | tag => exact Ev.le (Ev.pick (k := 9) (m := 3) rfl rfl (head_ev (M := 80) P g le_rfl le_rfl)) (by simp only [useLen, blocks]; decide +kernel)
    | dither => exact Ev.le (Ev.pick (k := 8) (m := 3) rfl rfl (blocks_ev (K := 320) 9 P g le_rfl le_rfl (by decide) (by decide))) (by simp only [useLen, blocks]; decide +kernel)
  · decide +kernel
end Rime.Counted.Strings
