import Cost.Proof.Switch
import Rime.Counted.Proof.Kem.Base
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Common Cost.Val Rime Rime.Keygen
open Common (Bytes)
open Cost.Data (code)
open Rime.Counted.Library.Programs (size_le_of_lt)
variable {β : Type} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ} {x : Caps} {φ : Fees}

abbrev downCode (n : ℕ) (c : Code) : Code :=
  upTo n (.num 0) (.pair (.comp c (.pair (.comp .fst .fst) (ap .sub (.num (n - 1)) (.comp .snd .fst)))) .snd)
theorem evDown [Cost.Data β] {f : Fin n → β} (h : ∀ i : Fin n, Ev E (pair v (num i)) (f i) exact c m) :
    Ev E v f exact (downCode n c) (n * (m + 5 * n.size + 34) + n.size + 11) :=
  (Ev.upTo (m := m + 3 * n.size + 17) (m' := 1) (x := ()) (r := fun _ s => s = num 0) (fun i s => s = code ((List.ofFn f).drop (n - i)))
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ u => by rw [u, List.drop_eq_nil_of_le (by simp)]; rfl) (fun i e s u => by
      have e' : n - 1 - i < n := by omega
      obtain ⟨w, j, h1, h2, h3⟩ := (h ⟨n - 1 - i, e'⟩).out
      have := Nat.size_le_size (Nat.sub_le n 1); have := Nat.size_le_size e.le
      refine ⟨pair w s, 3 + ((n - 1).size + 1 + 3 + 1 + ((n - 1).size + i.size + 1) + 1) + 1 + j + 1 + 1 + 1, ?_, ?_, by omega⟩
      · simp only [run]; show ((run E c (pair v (num (n - 1 - i)))).bind _).bind _ = _; rw [h1]; rfl
      · rw [show n - (i + 1) = n - 1 - i by omega, List.drop_eq_getElem_cons (by simpa using e'), List.getElem_ofFn,
          show n - 1 - i + 1 = n - i by omega, h2, u]; rfl)
    fun _ u => by rw [Nat.sub_self, List.drop_zero] at u; exact u).le (by ring_nf; omega)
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
  have s (k : ℕ) (e : k ≤ 96) : (8 * k).size + 1 ≤ 11 := size_le_of_lt (d := 10) (by omega)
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
  ((h.two ((ev_fixed (b := 4) p hp).two (h'.two h''))).comp fun _ ⟨_, _, e, u, _, _, e', u', _, _, e'', g, g'⟩ => by
    rw [e, e', e'', u, u'.1, g, g']; exact L.prf K p k l hp hk).le (by omega)
abbrev rest : Code := .comp .snd .snd
theorem at_key {K : Key} {w : Val} : Ev E (pair (code K) w) K exact .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem at_lab {l : Dig} {w t : Val} : Ev E (pair w (pair t (code l))) l exact rest 3 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem at_round {i : ℕ} : Ev E (pair v (num i)) i exact .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem exactly [Cost.Data β] {y : β} (h : Ev E v y (sized b) c m) : Ev E v y exact c m := h.as fun _ u => u.1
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
theorem use_made : Made 3000 fun c => ∀ x E φ [Lends E x φ] (K : Key) (u : Use), UseFits u →
    Ev E (pair (code K) (code u)) (x.W₀.prf.use K u) exact c (blocks u * φ.ψ + useSteps u) := by
  refine ⟨Cost.pick (.comp .fst .snd) useCodes 0, fun x E φ L K u h => ?_, by decide +kernel⟩
  have one {n} {k : Fin n} : Ev E (num k) k exact .id 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  cases u with
  | id k l =>
    exact (use_pick 0 (ev_cut 0 64 (ev_block (m' := 5) (m'' := 5) 1 at_key ⟨_, _, rfl, rfl, le_rfl⟩ ⟨_, _, rfl, rfl, le_rfl⟩ h))).le
      (by simp [blocks, useSteps]; omega)
  | mask k l =>
    refine (use_pick 1 (evDown (n := 99) (m := φ.ψ + 160) fun i => ?_)).le (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
    have hk : k < 2 ^ 23 := h
    have h1 : Ev E (pair (pair (code K) (code (Use.mask k l))) (num i)) k (sized 24) (.comp (.comp .fst rest) .fst) 7 :=
      ⟨_, _, rfl, ⟨rfl, size_le_of_lt hk⟩, le_rfl⟩
    have h2 := h1.shl (ev_num 8 5) le_rfl
    have h3 : Ev E (pair (pair (code K) (code (Use.mask k l))) (num i)) i.val (sized 8) .snd 1 :=
      ⟨_, _, rfl, ⟨rfl, size_le_of_lt (d := 7) (by omega)⟩, le_rfl⟩
    have h4 := (inferInstance : Ev E (pair (pair (code K) (code (Use.mask k l))) (num i)) (k * 2 ^ 8 + i.val) _ _ _)
    exact (exactly (ev_block (k := 256 * k + i) (m'' := 7) 3 at_key.inRound (h4.as fun _ u => u.1.trans (by rw [mul_comm]; rfl))
      ⟨_, _, rfl, rfl, le_rfl⟩ (by omega))).le (by omega)
  | nonce l => exact (use_pick 2 (evDown (n := 320) fun i => exactly (ev_row (φ := φ) 2 i (by decide)))).le (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
  | sd l =>
    exact (use_pick 3 (ev_cut 0 48 (ev_block 4 at_key (exactly (ev_num 2 3)) at_lab (by norm_num)))).le
      (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
  | rnd l =>
    exact (use_pick 4 (ev_cut 0 32 (ev_block 4 at_key (exactly (ev_num 3 3)) at_lab (by norm_num)))).le
      (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
  | coins l => exact (use_pick 5 (evDown (n := 160) fun i => ev_cut 0 8 (ev_row (φ := φ) 5 i (by decide)))).le (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
  | piece l => exact (use_pick 6 (evDown (n := 320) fun i => exactly (ev_row (φ := φ) 7 i (by decide)))).le (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
  | seeds l =>
    refine (use_pick 7 (evDown (n := 160) fun i => (ev_row (φ := φ) 8 i (by decide)).comp (m' := 6787) fun w u => ?_)).le
      (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
    exact ((ev_cut 0 48 (ev_id u)).two (ev_cut 48 48 (ev_id u))).as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g']; rfl
  | tag => exact h.elim
  | dither l => exact (use_pick 8 (evDown (n := 320) fun i => exactly (ev_row (φ := φ) 9 i (by decide)))).le (by norm_num [blocks, useSteps, Safe.size_lit]; omega)
scoped instance [Lends E x φ] {K : Key} {u : Use} [h : Ev E v K (sized a) c m] [h' : Ev E v u (coded UseFits) c' m'] :
    Ev E v (x.W₀.prf.use K u) exact (.comp use_made.code (.pair c c')) (m + m' + 1 + (blocks u * φ.ψ + useSteps u) + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g.1, g'.1]; exact use_made.spec x E φ K u g'.2
end Rime.Counted.Kem
