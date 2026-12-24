import Rime.Counted.Proof.Bytes.Write
import Rime.Counted.Proof.Library.Programs.LawCodeBase
import Rime.Counted.Proof.Library.Tables.Flat
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes Vec)
open Cost.Data (code)
variable {α : Type} {E : Library} {v : Val} {c c' : Code} {a b j k m m' n p s w : ℕ} {o : Encoding.Stream}

def Shows (n : ℕ) (o : Encoding.Stream) (p : ℕ) : Prop := ∀ i < n, (o i).val = slice p i 1
theorem shows_pack (d : B n) : Shows n (Whole.stream d) (pack d.bytes) := fun i hi => by
  rw [slice, mul_one, pack_byte (by simpa using hi)]; simp [Whole.stream, B.bytes, hi, List.getD_eq_getElem?_getD]
theorem Shows.low (h : Shows n o p) (e : m ≤ n) : Shows m o (p % 2 ^ (8 * m)) := fun i hi => by
  rw [slice_low (by omega), h i (by omega)]
def asBytes (m N : ℕ) : B m := Library.Tables.bytesOf (num N)
theorem Shows.cut (h : Shows n o p) (e : a + m ≤ n) : o.cut a m = asBytes m (slice p a m) := funext fun i => Fin.ext (by
  have := i.2
  rw [Stream.cut, h _ (by omega), ← slice_slice (N := m) (by omega), slice, ← pow8]; rfl)
theorem Shows.field (h : Shows n o p) (hb : b ≤ 25) {i : ℕ} (e : 8 * a + b * i + b ≤ 8 * n) :
    o.field a b i = p / 2 ^ (8 * a + b * i) % 2 ^ b := by
  have byte (j) (hj : j < n) : (o j).val = p / 256 ^ j % 256 := by rw [h j hj, slice, pow8]; rfl
  rw [Stream.field, Whole.field_bytes (N := p) (Nat.mod_lt _ (by norm_num)) hb (fun _ => byte _ (by omega)) (fun _ => byte _ (by omega))
    (fun _ => byte _ (by omega)) fun _ => byte _ (by omega), show 8 * (a + b * i / 8) + b * i % 8 = 8 * a + b * i by omega]
theorem field_low {N i : ℕ} (e : b * i + b ≤ w) : N % 2 ^ w / 2 ^ (b * i) % 2 ^ b = N / 2 ^ (b * i) % 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, w = b * i + (b + d) := ⟨w - b * i - b, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
theorem field_shift (N a b : ℕ) : N / 2 ^ a / 2 ^ b = N / 2 ^ (a + b) := by rw [Nat.div_div_eq_div_mul, ← pow_add]

abbrev topCode (m : ℕ) (c : Code) : Code := ap .add c (ap .shl (.num 1) (.num (8 * m)))
theorem top_ev {N M : ℕ} (h : Ev E v N (under (8 * m)) c j) (e : m ≤ M) (l : M < 2 ^ 20 := by decide) :
    Ev E v (asBytes m N) exact (topCode m c) (j + 24 * M + 61) := by
  obtain ⟨_, _, -, ⟨-, lt⟩, -⟩ := h.out
  have A := h.as fun _ u => u.sized (W := 8 * M) (by omega)
  have T := (ev_num (E := E) (v := v) 1 2).shl (d := 8 * M) (ev_num (8 * m) 24 (size_lt.2 (by omega))) (by omega)
  exact ((inferInstance : Ev E v (N + 1 * 2 ^ (8 * m)) (sized _) _ _).as fun _ u => u.1.trans (Library.Programs.Code.code_bytes lt).symm).le (by omega)
theorem low_ev (h : Ev E v p (sized s) c j) (l : w < 2 ^ 24) : Ev E v (p % 2 ^ w) (under w) (ap .low c (.num w)) (j + s + 52) :=
  ((h.low (ev_num w 25 (size_lt.2 l))).as fun _ u => ⟨u.1, Nat.mod_lt _ (by positivity)⟩).le (by omega)
theorem high_ev (h : Ev E v p (sized s) c j) (l : w < 2 ^ 24) : Ev E v (p / 2 ^ w) (sized s) (ap .shr c (.num w)) (j + s + 52) :=
  (h.shr (ev_num w 25 (size_lt.2 l))).le (by omega)
abbrev headBytes (m : ℕ) (c : Code) : Code := topCode m (ap .low c (.num (8 * m)))
abbrev someBytes (a m : ℕ) (c : Code) : Code := headBytes m (ap .shr c (.num (8 * a)))
theorem head_ev {M : ℕ} (h : Ev E v p (sized s) c j) (g : Shows n o p) (e : m ≤ n) (e' : m ≤ M) (l : M < 2 ^ 20 := by decide) :
    Ev E v (o.cut 0 m) exact (headBytes m c) (j + s + 24 * M + 113) :=
  ((top_ev (low_ev h (by omega)) e' l).as fun _ u => by rw [g.cut (by omega), slice]; simpa using u).le (by omega)
theorem some_ev (h : Ev E v p (sized s) c j) (g : Shows n o p) (e : a + m ≤ n) (l : a + m < 2 ^ 20 := by decide) :
    Ev E v (o.cut a m) exact (someBytes a m c) (j + 2 * s + 24 * m + 165) :=
  ((top_ev (low_ev (high_ev h (by omega)) (by omega)) le_rfl (by omega)).as fun _ u => by rw [g.cut e]; exact u).le (by omega)
theorem Ev.pairs {β : Type} [Data α] [Data β] {y : α} {z : β} (h : Ev E v y exact c j) (h' : Ev E v z exact c' m) :
    Ev E v (y, z) exact (.pair c c') (j + m + 1) := (h.two h').as fun _ ⟨_, _, e, a, b⟩ => by rw [e, a, b]; rfl
abbrev twoBytes (a m : ℕ) (c : Code) : Code := .comp (.pair (headBytes a .id) (someBytes a m .id)) (ap .low c (.num 768))
theorem two_ev (h : Ev E v p (sized s) c j) (g : Shows n o p) (e : a + m ≤ n) (e' : a + m ≤ 96) (e'' : 96 ≤ n) :
    Ev E v (o.cut 0 a, o.cut a m) exact (twoBytes a m c) (j + s + 7300) :=
  ((low_ev h (w := 768) (by decide)).comp fun _ u => Ev.pairs (head_ev (M := 96) (ev_id (u.sized le_rfl)) (g.low e'') (by omega) (by omega))
    (some_ev (ev_id (u.sized le_rfl)) (g.low e'') e' (by omega))).le (by omega)

theorem many_exact [Data α] : ∀ {l : List α} {k u}, many exact k l u → u = code l
  | [], _, _, h => many_nil.1 h
  | _ :: _, _, _, h => by obtain ⟨_, _, rfl, a, b⟩ := h.split; rw [a, many_exact b]; rfl
theorem fields_ofFn (b k N : ℕ) : fieldsOf b k N = List.ofFn fun i : Fin k => N / 2 ^ (b * i) % 2 ^ b :=
  List.ext_getElem (by simp [fieldsOf]) fun _ _ _ => by simp [fieldsOf]
abbrev eachCode (w J k : ℕ) (c c' : Code) : Code :=
  .comp (turnCode (walk (cutCode w J k) (.num 0) (.pair (atCell c') (.comp .snd .fst)))) (ap .low c (.num (w * k)))
def eachSteps (W J k m : ℕ) : ℕ := cutSteps W J + k * (m + 2 * k.size + 61) + 87
theorem each_ev [Data α] {g : ℕ → α} {W K : ℕ} (J : ℕ) (h : Ev E v p (sized s) c j) (H : ∀ u (z : _root_.Cost.Held (under w)), Ev E (pair u z.w) (g z.a) exact c' m)
    (e : w ≤ W) (hk : k ≤ K) (hK : K ≤ 2 ^ J) (l : W * K < 2 ^ 24) :
    Ev E v (fun i : Fin k => g (p / 2 ^ (w * i) % 2 ^ w)) exact (eachCode w J k c c') (j + s + eachSteps W J K m) := by
  refine ((low_ev h ((Nat.mul_le_mul e hk).trans_lt l)).comp (m' := cutSteps W J + K * (m + 2 * K.size + 61) + 34) fun u ⟨eu, lt⟩ => ?_).le
    (by unfold eachSteps; omega)
  subst eu
  have A := (cut_ev (E := E) e J (hk.trans hK) (lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left w (hk.trans hK))))).as
    (r' := many (under w) K) fun _ g => g.le (g.1.trans hk)
  have H' := H (num (p % 2 ^ (w * k)))
  refine ((inferInstance : Ev E _ ((fieldsOf w k (p % 2 ^ (w * k))).map g) (many exact K) _ _).as fun _ t => (many_exact t).trans ?_).le
    (by ring_nf; omega)
  rw [fields_ofFn, List.map_ofFn]
  refine congrArg (fun f => code (List.ofFn f)) (funext fun i => congrArg g (field_low ?_))
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w i.2
theorem each_size {W : ℕ} (e : w ≤ W) (l : w * k < 2 ^ 24) (J : ℕ) : (eachCode w J k c c').size ≤ c.size + c'.size + chopSize W J + J + 240 := by
  have := cut_size e J k; have := Nat.size_le.2 l
  simp only [Code.size, Nat.size_zero, Nat.size_one]; omega
theorem vec_read [Data α] {B : ℕ} {g : ℕ → α} (e : ∀ N < 2 ^ b, code (g N) = num N) (hb : b ≤ B) {u : Val} (z : _root_.Cost.Held (under (1536 * b))) :
    Ev E (pair u z.w) (fun i : Fin (6 * 256) => g (z.a / 2 ^ (b * i) % 2 ^ b)) exact (.comp (cutCode b 11 1536) .snd) (cutSteps B 11 + 2) := by
  refine ((ev_snd z.ok).comp fun _ ⟨t, lt⟩ => t ▸ (cut_ev hb 11 (by decide)
    (lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))).as fun _ t => ?_).le (by omega)
  have := many_map (r' := exact) (f := g) (r := under b) (fun N _ t => t.1.trans (e N t.2).symm) t
  rw [fields_ofFn, List.map_ofFn] at this
  exact many_exact this
abbrev widesCode (k : ℕ) (c : Code) : Code := eachCode (1536 * 23) 3 k (ap .shr c (.num (8 * 64))) (.comp (cutCode 23 11 1536) .snd)
theorem wides_ev (h : Ev E v p (sized s) c j) (g : Shows n o p) (e : 64 + 4416 * k ≤ n) (hk : k ≤ 8) :
    Ev E v (fun i : Fin k => o.wide (64 + 4416 * i)) exact (widesCode k c) (j + 2 * s + 14200000) := by
  refine ((each_ev (g := fun N (i : Fin (6 * 256)) => Fin.ofNat (2 ^ 23) (N / 2 ^ (23 * i.val) % 2 ^ 23)) 3 (high_ev h (by decide)) (fun _ z => vec_read
    (fun N l => congrArg num (Nat.mod_eq_of_lt l)) le_rfl z) le_rfl hk le_rfl (by decide)).as fun _ u => u.trans (congrArg code ?_)).le ?_
  · funext i t; have := i.2; have := t.2
    rw [Stream.wide, g.field (by decide) (by omega), field_low (by omega), field_shift, field_shift]; congr 4; omega
  · have : eachSteps (1536 * 23) 3 8 (cutSteps 23 11 + 2) ≤ 14190000 := by decide +kernel
    omega
abbrev wrapsCode (b k : ℕ) (c : Code) : Code := eachCode (1536 * b) 8 k (ap .shr c (.num (8 * 64))) (.comp (cutCode b 11 1536) .snd)
theorem wraps_ev {t : ℕ} (h : Ev E v p (sized s) c j) (g : Shows n o p) (e : 64 + 192 * bits t * k ≤ n) (hk : k ≤ 244) (ht : bits t ≤ 13) :
    Ev E v (fun i : Fin k => o.wrap t (64 + 192 * bits t * i)) exact (wrapsCode (bits t) k c) (j + 2 * s + 349000000) := by
  refine ((each_ev (g := fun N (i : Fin (6 * 256)) => ((N / 2 ^ (bits t * i.val) % 2 ^ bits t : ℕ) : ZMod (2 ^ bits t))) (W := 19968) 8
    (high_ev h (by decide)) (fun _ z => vec_read (B := 13) (fun N l => congrArg num (ZMod.val_cast_of_lt l)) ht z) (by omega) hk (by decide)
    (by decide)).as fun _ u => u.trans (congrArg code ?_)).le ?_
  · funext i r
    have a₁ : bits t * r + bits t ≤ 1536 * bits t := by have := r.2; nlinarith
    have a₂ : 192 * bits t * i + 192 * bits t ≤ 192 * bits t * k := by have := i.2; nlinarith
    rw [Stream.wrap, g.field (by omega) (by omega), field_low a₁, field_shift, field_shift]; congr 4; ring
  · have : eachSteps 19968 8 244 (cutSteps 13 11 + 2) ≤ 348900000 := by decide +kernel
    omega
abbrev blocksCode (m J k : ℕ) (c : Code) : Code := eachCode (8 * m) J k c (topCode m .snd)
theorem blocks_ev {K : ℕ} (J : ℕ) (h : Ev E v p (sized s) c j) (g : Shows n o p) (e : m * k ≤ n) (hk : k ≤ K) (hK : K ≤ 2 ^ J)
    (l : 8 * m * K < 2 ^ 24 ∧ m < 2 ^ 20) :
    Ev E v (fun i : Fin k => o.cut (m * i) m) exact (blocksCode m J k c) (j + s + eachSteps (8 * m) J K (24 * m + 62)) :=
  (each_ev (g := asBytes m) (m := 24 * m + 62) J h (fun _ z => (top_ev (ev_snd z.ok) le_rfl l.2).le (by omega)) le_rfl hk hK l.1).as fun _ u =>
    u.trans (congrArg code (funext fun i => by
      rw [g.cut (le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m i.2) e), slice, mul_assoc]))
theorem seeds_ev (h : Ev E v p (sized s) c j) (g : Shows n o p) (e : 15360 ≤ n) :
    Ev E v (fun i : Fin 160 => (o.cut (96 * i) 48, o.cut (96 * i + 48) 48)) exact
      (eachCode 768 8 160 c (.pair (headBytes 48 .snd) (someBytes 48 48 .snd))) (j + s + 4100000) := by
  refine ((each_ev (g := fun N => (asBytes 48 (N % 2 ^ (8 * 48)), asBytes 48 (N / 2 ^ (8 * 48) % 2 ^ (8 * 48)))) (W := 768) (K := 160) 8 h (fun _ z => Ev.pairs
    (top_ev (m := 48) (low_ev (ev_snd (z.ok.sized le_rfl)) (by decide)) le_rfl) (top_ev (m := 48) (low_ev (high_ev (w := 8 * 48)
      (ev_snd (z.ok.sized le_rfl)) (by decide)) (by decide)) le_rfl)) le_rfl le_rfl (by decide) (by decide)).as fun _ u => u.trans (congrArg code (funext fun i => ?_))).le ?_
  · have := i.2
    rw [g.cut (by omega), g.cut (by omega), ← slice_slice (N := 96) le_rfl, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide))]
    simp only [slice, ← mul_assoc]; rfl
  · exact Nat.add_le_add_left (by decide +kernel) _
end Rime.Counted.Strings
