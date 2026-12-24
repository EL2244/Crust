import Cost.Proof.Switch
import Rime.Counted.Proof.Samplers.Accept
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
set_option maxRecDepth 100000
variable {x : Caps} {φ : Fees}
namespace Samplers
theorem size_le_of_lt (h : n < 2 ^ b) : n.size + 1 ≤ b + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem size_lit : Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 99 = 7 ∧ Nat.size 160 = 8 ∧ Nat.size 320 = 9 := by decide +kernel
abbrev cutCode (a m : ℕ) (c : Code) : Code := ap .add (ap .low (ap .shr c (.num (8 * a))) (.num (8 * m))) (.num (2 ^ (8 * m)))
theorem pack_cut (y : Block) (h : a + m ≤ 136) : pack (List.ofFn (y.cut a m)) = pack (List.ofFn y) / 2 ^ (8 * a) % 2 ^ (8 * m) + 2 ^ (8 * m) := by
  have e : List.ofFn (y.cut a m) = ((List.ofFn y).drop a).take m := List.ext_getElem (by simp; omega) fun i p _ => by
    simp only [List.length_ofFn] at p
    simp only [Block.cut, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    exact congrArg y (Fin.ext (Nat.mod_eq_of_lt (by omega)))
  have l : ((List.ofFn y).take a).length = a := by simp; omega
  have l' : (((List.ofFn y).drop a).take m).length = m := by simp; omega
  have p := pack_div ((List.ofFn y).take a) ((List.ofFn y).drop a)
  have p' := pack_mod (((List.ofFn y).drop a).take m) (((List.ofFn y).drop a).drop m)
  rw [List.take_append_drop, l] at p; rw [List.take_append_drop, l'] at p'
  rw [e, pack_eq, l', p, p']
theorem code_bytes (y : B n) : code y = num (pack (List.ofFn y)) := rfl
theorem ev_field {y : ℕ} (a m : ℕ) (h : Ev E v y (sized 1090) c n) (l : a + m ≤ 96) :
    Ev E v (y / 2 ^ (8 * a) % 2 ^ (8 * m) + 2 ^ (8 * m)) exact (cutCode a m c) (n + 2240 + 24 * m) := by
  have s (k : ℕ) (e : k ≤ 96) : (8 * k).size + 1 ≤ 11 := size_le_of_lt (b := 10) (by omega)
  have h1 := (h.shr (ev_num (8 * a) 11 (s a (by omega)))).low (ev_num (8 * m) 11 (s m (by omega)))
  have h2 : Ev E v (2 ^ (8 * m)) (sized (8 * m + 2)) (.num (2 ^ (8 * m))) (8 * m + 2) := ev_num _ _ (by rw [Nat.size_pow])
  have h3 : Ev E v (y / 2 ^ (8 * a) % 2 ^ (8 * m)) (sized (8 * m + 1)) _ _ :=
    h1.as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (Nat.mod_lt _ (by positivity))⟩
  clear h1
  unfold cutCode
  generalize y / 2 ^ (8 * a) % 2 ^ (8 * m) = p at h3 ⊢
  generalize 2 ^ (8 * m) = q at h2 ⊢
  have h4 := (inferInstance : Ev E v (p + q) _ _ _)
  refine Ev.mono h4 (fun _ t => t.1) ?_
  omega
theorem ev_cut {y : Block} (a m : ℕ) (h : Ev E v y (sized 1090) c n) (l : a + m ≤ 96 := by decide) :
    Ev E v (y.cut a m) exact (cutCode a m c) (n + 2240 + 24 * m) :=
  (ev_field a m (h.as fun _ u => ⟨u.1.trans (code_bytes y), u.2⟩) l).as fun _ u => by
    rw [exact, code_bytes, pack_cut y (by omega)]; exact u
abbrev blockCode (p : ℕ) (c c' c'' : Code) : Code := .comp (.box 12) (.pair c (.pair (.num p) (.pair c' c'')))
theorem ev_block [L : Lends E x φ] {K : Key} {k : ℕ} {l : Dig} (p : ℕ) (h : Ev E v K exact c m) (h' : Ev E v k exact c' m')
    (h'' : Ev E v l exact c'' m'') (hk : k < 2 ^ 32) (hp : p < 16 := by decide) :
    Ev E v (x.W₀.prf K p k l) (sized 1090) (blockCode p c c' c'') (m + m' + m'' + φ.ψ + 9) :=
  ((h.two ((ev_num p 5 (size_le_of_lt hp)).two (h'.two h''))).comp fun _ ⟨_, _, e, u, _, _, e', u', _, _, e'', g, g'⟩ => by
    rw [e, e', e'', u, u'.1, g, g']; exact L.prf K p k l hp hk).le (by omega)
abbrev rest : Code := .comp .snd .snd
theorem at_key {K : Key} {w : Val} : Ev E (pair (code K) w) K exact .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem at_lab {l : Dig} {w t : Val} : Ev E (pair w (pair t (code l))) l exact rest 3 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem at_round {i : ℕ} : Ev E (pair v (num i)) i exact .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem exactly [Data β] {y : β} (h : Ev E v y (sized b) c m) : Ev E v y exact c m := h.as fun _ u => u.1
abbrev rowCode (p : ℕ) : Code := blockCode p (.comp .fst .fst) .snd (.comp rest .fst)
theorem ev_row [L : Lends E x φ] {K : Key} {l : Dig} {t : Val} (p : ℕ) (i : Fin n) (hn : n ≤ 320) (hp : p < 16 := by decide) :
    Ev E (pair (pair (code K) (pair t (code l))) (num i)) (x.W₀.prf K p i l) (sized 1090) (rowCode p) (φ.ψ + 18) :=
  (ev_block p at_key.inRound at_round at_lab.inRound (by omega) hp).le (by omega)
def useCodes : List Code := [cutCode 0 64 (blockCode 1 .fst (.comp .fst rest) (.comp .snd rest)),
  downCode 99 (blockCode 3 (.comp .fst .fst) (ap .add (ap .shl (.comp (.comp .fst rest) .fst) (.num 8)) .snd) (.comp (.comp .snd rest) .fst)),
  downCode 320 (rowCode 2), cutCode 0 48 (blockCode 4 .fst (.num 2) rest), cutCode 0 32 (blockCode 4 .fst (.num 3) rest),
  downCode 160 (cutCode 0 8 (rowCode 5)), downCode 320 (rowCode 7),
  downCode 160 (.comp (.pair (cutCode 0 48 .id) (cutCode 48 48 .id)) (rowCode 8)), downCode 320 (rowCode 9)]
theorem use_pick {y : β} {r : Cost.Rep β} {K w : Val} (k : ℕ) (h : Ev E (pair K (pair (num k) w)) y r c m) (hc : useCodes[k]? = some c := by rfl)
    (hk : k < 9 := by decide) : Ev E (pair K (pair (num k) w)) y r (Cost.pick (.comp .fst .snd) useCodes 0) (m + 190) :=
  (Ev.pick (m := 3) rfl hc h).le (by
    have : k.size ≤ 4 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul (show k + 1 ≤ 9 by omega) (show 3 + 3 * k.size + 6 ≤ 21 by omega); omega)
def useSteps : Use → ℕ
  | .coins _ => 160 * 2530 | .seeds _ => 160 * 6900 | .mask .. => 99 * 260 | .nonce _ | .piece _ | .dither _ => 320 * 100 | _ => 4000
theorem useBy_made : Made 3000 fun c => ∀ x E φ [Lends E x φ] (K : Key) (u : Use), UseFits u →
    Ev E (pair (code K) (code u)) (x.W₀.prf.use K u) exact c (blocks u * φ.ψ + useSteps u) := by
  refine ⟨Cost.pick (.comp .fst .snd) useCodes 0, fun x E φ L K u h => ?_, by decide +kernel⟩
  have one {n} {k : Fin n} : Ev E (num k) k exact .id 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  cases u with
  | id k l =>
    exact (use_pick 0 (ev_cut 0 64 (ev_block (m' := 5) (m'' := 5) 1 at_key ⟨_, _, rfl, rfl, le_rfl⟩ ⟨_, _, rfl, rfl, le_rfl⟩ h))).le
      (by simp [blocks, useSteps]; omega)
  | mask k l =>
    refine (use_pick 1 (evDown (n := 99) (m := φ.ψ + 160) fun i => ?_)).le (by norm_num [blocks, useSteps, size_lit]; omega)
    have hk : k < 2 ^ 23 := h
    have h1 : Ev E (pair (pair (code K) (code (Use.mask k l))) (num i)) k (sized 24) (.comp (.comp .fst rest) .fst) 7 :=
      ⟨_, _, rfl, ⟨rfl, size_le_of_lt hk⟩, le_rfl⟩
    have h2 := h1.shl (ev_num 8 5) le_rfl
    have h3 : Ev E (pair (pair (code K) (code (Use.mask k l))) (num i)) i.val (sized 8) .snd 1 :=
      ⟨_, _, rfl, ⟨rfl, size_le_of_lt (b := 7) (by omega)⟩, le_rfl⟩
    have h4 := (inferInstance : Ev E (pair (pair (code K) (code (Use.mask k l))) (num i)) (k * 2 ^ 8 + i.val) _ _ _)
    exact (exactly (ev_block (k := 256 * k + i) (m'' := 7) 3 at_key.inRound (h4.as fun _ u => u.1.trans (by rw [mul_comm]; rfl))
      ⟨_, _, rfl, rfl, le_rfl⟩ (by omega))).le (by omega)
  | nonce l => exact (use_pick 2 (evDown (n := 320) fun i => exactly (ev_row (φ := φ) 2 i (by decide)))).le (by norm_num [blocks, useSteps, size_lit]; omega)
  | sd l =>
    exact (use_pick 3 (ev_cut 0 48 (ev_block 4 at_key (exactly (ev_num 2 3)) at_lab (by norm_num)))).le
      (by norm_num [blocks, useSteps, size_lit]; omega)
  | rnd l =>
    exact (use_pick 4 (ev_cut 0 32 (ev_block 4 at_key (exactly (ev_num 3 3)) at_lab (by norm_num)))).le
      (by norm_num [blocks, useSteps, size_lit]; omega)
  | coins l => exact (use_pick 5 (evDown (n := 160) fun i => ev_cut 0 8 (ev_row (φ := φ) 5 i (by decide)))).le (by norm_num [blocks, useSteps, size_lit]; omega)
  | piece l => exact (use_pick 6 (evDown (n := 320) fun i => exactly (ev_row (φ := φ) 7 i (by decide)))).le (by norm_num [blocks, useSteps, size_lit]; omega)
  | seeds l =>
    refine (use_pick 7 (evDown (n := 160) fun i => (ev_row (φ := φ) 8 i (by decide)).comp (m' := 6787) fun w u => ?_)).le
      (by norm_num [blocks, useSteps, size_lit]; omega)
    exact ((ev_cut 0 48 (ev_id u)).two (ev_cut 48 48 (ev_id u))).as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g']; rfl
  | tag => exact h.elim
  | dither l => exact (use_pick 8 (evDown (n := 320) fun i => exactly (ev_row (φ := φ) 9 i (by decide)))).le (by norm_num [blocks, useSteps, size_lit]; omega)
theorem useSteps_le (u : Use) : useSteps u ≤ blocks u * 6900 := by cases u <;> dsimp only [useSteps, blocks] <;> decide +kernel
end Samplers
open Rime.Counted.Samplers
theorem use_made : Made 3000 fun c => ∀ x E φ [Lends E x φ] (K : Key) (u : Use), UseFits u →
    Ev E (code (K, u)) (x.W₀.prf.use K u) exact c (blocks u * (φ.ψ + 6900) + 200) :=
  ⟨_, fun x E φ _ K u h => (useBy_made.spec x E φ K u h).le (by have := useSteps_le u; rw [Nat.mul_add]; omega), Sized.out⟩

theorem slice_cut (y : Block) (h : a + m ≤ 136) : B.slice a m y = y.cut a m := funext fun i => by
  rw [B.slice, dif_pos (by omega)]; exact congrArg y (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
theorem le_slice (y : Block) (h : a + m ≤ 136) : le (B.slice a m y) = pack (List.ofFn y) / 2 ^ (8 * a) % 2 ^ (8 * m) := by
  rw [slice_cut y h, le_low, pack_cut y h, Nat.add_mod_right, Nat.mod_mod]
theorem field_made : Made 120 fun c => ∀ E (y k : ℕ) u w, sized 1090 y u → sized 5 k w →
    Ev E (pair u w) ((y / 2 ^ (80 * k) % 2 ^ 80 : ℕ) : Fq) exact c 4300 :=
  ⟨_, fun E y k u w p p' => by
    have : Has _ y u := ⟨p⟩; have : Has _ k w := ⟨p'⟩
    exact ((inferInstance : Ev E (pair u w) (y / 2 ^ (80 * k) % 2 ^ 80 % lit q) (sized _) _ _).as fun _ e =>
      e.1.trans (congrArg num (ZMod.val_natCast ..).symm)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mask_eq (X : Fin 99 → Block) (i : Fin (5 * 256)) :
    maskOf X i = ((pack (List.ofFn (X (Fin.ofNat 99 (i.val / 13)))) / 2 ^ (80 * (i.val % 13)) % 2 ^ 80 : ℕ) : Fq) := by
  rw [maskOf, le_slice _ (by omega), show (⟨i.val / 13, by omega⟩ : Fin 99) = Fin.ofNat 99 (i.val / 13) from
    Fin.ext (Nat.mod_eq_of_lt (by omega)).symm, show 8 * (10 * (i.val % 13)) = 80 * (i.val % 13) by ring]
theorem mask_made : Made 1000 fun c => ∀ E (X : Fin 99 → Block), Ev E (code X) (maskOf X) five' c 6300000 :=
  ⟨_, fun E X => by
    have h : Ev E (code X) X (table (sized 1090)) _ _ := Ev.load (r := sized 1090) (ev_id (listed_code (fun y => ⟨rfl, Small.out y⟩) X)) fun z => ev_id z.ok
    have H := h.comp fun w p => Ev.fit (Ev.down (f := maskOf X) (r := exact) fun i =>
      have : Has _ X w := ⟨p⟩
      (((inferInstance : Ev E (pair w i.w) (X (Fin.ofNat 99 (i.a.val / 13))) (sized 1090) _ _).via
        ((inferInstance : Ev E (pair w i.w) (i.a.val % 13) (sized _) _ _).tight (b := 5) (size_le_of_lt (n := i.a.val % 13) (b := 4) (by omega))) fun u w p p' =>
          field_made.spec E (pack (List.ofFn (X (Fin.ofNat 99 (i.a.val / 13))))) (i.a.val % 13) u w ⟨p.1.trans (code_bytes _), p.2⟩ p').as fun _ g => by rw [mask_eq]; exact g)) (vec_size _)
    exact H.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
