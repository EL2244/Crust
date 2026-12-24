import Rime.Counted.Proof.Bytes.Halve
import Rime.Counted.Proof.Bytes.Test
open Common Cost Rime.Encoding Shared.Games
noncomputable section
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
set_option synthInstance.maxSize 4000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes Vec Fq bitPack)
open Rime.Encoding (setNo digs wide wraps wrapBytes le16)
open Cost.Data (code)
variable {α : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n : ℕ}

instance (priority := 940) {y : α} {r} [h : Var w y r c n] : Var (pair v w) y r (.comp c .snd) (n + 2) :=
  ⟨fun E => (Ev.comp (e := ()) (r := fun _ u => u = w) ⟨w, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h.out E).le (by omega)⟩
instance {d : B n} [h : Ev E v d (sized a) c m] : Ev E v d.bytes (sized a) c m := h.as fun _ => id
instance [h : Ev E v (Groups.le 2 k) (sized a) c m] : Ev E v (le16 k) (sized a) c m := le16_eq k ▸ h
instance {s : String} : Ev E v (ascii s) (sized (8 * s.length + 2)) (word (ascii s)) (8 * s.length + 2) := ev_word _ (ascii_len s).le
instance {s : String} : _root_.Cost.Sized (word (ascii s)) (8 * s.length + 2) := ⟨ascii_len s ▸ Sized.out⟩
def headCode (s : String) : Code := word (padded s)
theorem padded_max (s : String) : (padded s).length = max s.length 64 := by simp [padded, ascii_len]; omega
instance {s : String} : _root_.Cost.Sized (headCode s) (8 * max s.length 64 + 2) := ⟨padded_max s ▸ Sized.out (c := word (padded s))⟩
instance {s : String} : Ev E v (padded s) (sized (8 * max s.length 64 + 2)) (headCode s) (8 * max s.length 64 + 2) :=
  ev_word _ (padded_max s).le
instance {s ps} [h : Ev E v (padded s ++ puts ps) (sized a) c m] : Ev E v (frame s ps) (sized a) c m := by
  have : frame s ps = padded s ++ puts ps := by simp only [frame_eq, puts, List.flatMap_def, le64_eq]; rfl
  exact this ▸ h
instance {S : {S : Finset (Fin n) // #S = k}} [h : Ev E v S (sized a) c m] : Ev E v (setNo S.1) (sized a) c m := h.as fun _ => id
instance {G : Setting} {i : Party G} [h : Ev E v (i.val + 1) (sized a) c m] : Ev E v (number i) (sized a) c m := h

instance (priority := 1100) {y z : Bytes} [h : Ev E v y (sized a) c m] [h' : Ev E v z (sized b) c' m'] : Ev E v (y ++ z) (sized (a + b))
    (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair c c')) (m + m' + 7 * a + 2 * b + 62) :=
  (inferInstance : Ev E v (y ++ z) (sized _) _ _).le (by have := wd_small a; omega)
theorem put_made : Made 150 fun g => ∀ E a (y : Bytes) w, sized a y w → Ev E w (Groups.put y) (sized (a + 66)) g (4 * a + 800) := by
  apply Exists.intro; refine ⟨fun E a y w u => ?_, ?_⟩
  · have Y := ev_id (E := E) u
    have := wd_small a
    exact (inferInstance : Ev E w (Groups.le 8 y.length ++ y) (sized _) _ _).mono (fun _ t => ⟨t.1, t.2.trans (by omega)⟩)
      (by simp +ground only [wd_eq] at *; omega)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) {y : Bytes} [h : Ev E v y (sized a) c m] :
    Ev E v (Groups.put y) (sized (a + 66)) (.comp put_made.code c) (m + (4 * a + 800) + 1) := h.comp (put_made.spec E a y)

theorem many_map {β : Type} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {f : α → β} (e : ∀ y w, r y w → r' (f y) w) :
    ∀ {l : List α} {k w}, many r k l w → many r' k (l.map f) w
  | [], _, _, h => h
  | _ :: _, _, _, h => by
    obtain ⟨u, t, rfl, p, q⟩ := h.split
    exact ((many_map e (q.le le_rfl)).cons (e _ _ p)).le (by simpa using h.1)
@[irreducible] def glue (k b : ℕ) : ℕ := 2 + k * (6 * (k * b + 2) + 2 * b + 4 * wd (k * b + 2) + 34 + k.size + 23) + 16
abbrev glueCode (c : Code) : Code :=
  walk c (.num 1) (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair (.comp .snd .fst) .snd))
theorem Ev.glued {l : List Bytes} (h : Ev E v l (many (sized b) k) c m) : Ev E v l.flatten (sized (k * b + 2)) (glueCode c) (m + glue k b) :=
  (inferInstance : Ev E v l.flatten _ _ _).le (by unfold glue; omega)
theorem Ev.joined {l : List (B n)} (h : Ev E v l (many (sized b) k) c m) :
    Ev E v (l.flatMap B.bytes) (sized (k * b + 2)) (glueCode c) (m + glue k b) :=
  Ev.glued (l := l.map B.bytes) (h.as fun _ => many_map (r := sized b) (r' := sized b) (f := B.bytes) fun _ _ => id)
instance {l : List Dig} [h : Ev E v l (many (sized b) k) c m] : Ev E v (digs l) (sized (k * b + 2)) (glueCode c) (m + glue k b) := Ev.joined h
instance {l : List Key} [h : Ev E v l (many (sized b) k) c m] : Ev E v (flat l) (sized (k * b + 2)) (glueCode c) (m + glue k b) := Ev.joined h
instance {l : List α} {f : α → Bytes} [h : Ev E v (l.map f) (many (sized b) k) c m] :
    Ev E v (l.flatMap f) (sized (k * b + 2)) (glueCode c) (m + glue k b) := Ev.glued h
theorem glue_le (k : ℕ) : glue k 514 ≤ 3214 * k ^ 2 + 1130 * k + 18 ∧ glue k 258 ≤ 3214 * k ^ 2 + 1130 * k + 18 := by
  have s : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
  have a := wd_small (k * 514 + 2); have b := wd_small (k * 258 + 2)
  have a' := Nat.mul_le_mul_left k (show 6 * (k * 514 + 2) + 2 * 514 + 4 * wd (k * 514 + 2) + 34 + k.size + 23 ≤ 3214 * k + 1130 by omega)
  have b' := Nat.mul_le_mul_left k (show 6 * (k * 258 + 2) + 2 * 258 + 4 * wd (k * 258 + 2) + 34 + k.size + 23 ≤ 3214 * k + 1130 by omega)
  unfold glue; constructor <;> nlinarith

theorem digits_sum (B : ℕ) : ∀ {n} (f : Fin n → ℕ), Nat.ofDigits B (List.ofFn f) = ∑ i, f i * B ^ i.val
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.ofFn_succ, Nat.ofDigits_cons, digits_sum B, Fin.sum_univ_succ, mul_sum]
    simp [pow_succ, mul_comm, mul_left_comm]
theorem body_pack {f : Fin (6 * 256) → ℕ} (h : ∀ i, f i < 2 ^ b) (hb : 0 < b) : body (bitPack b f) = Nat.ofDigits (2 ^ b) (List.ofFn f) := by
  have := Nat.ofDigits_lt_base_pow_length (l := List.ofFn f) (Nat.one_lt_two_pow hb.ne') (List.forall_mem_ofFn_iff.2 h)
  rw [List.length_ofFn, ← pow_mul] at this
  rw [bitPack_le, body_le, show 8 * (6 * 256 * b / 8) = b * (6 * 256) by omega, ← Nat.mod_eq_of_lt this, digits_sum]
  simp only [← pow_mul]
theorem body_rows {g : α → Bytes} (len : ∀ a, (g a).length = m) :
    ∀ l : List α, body (l.flatMap g) = Nat.ofDigits (2 ^ (8 * m)) (l.map fun a => body (g a))
  | [] => rfl | a :: l => by rw [List.flatMap_cons, body_append, body_rows len l, len, List.map_cons, Nat.ofDigits_cons, mul_comm]
theorem vec_ev {B : ℕ} [Data α] {f : Fin (6 * 256) → α} {val : α → ℕ} (e : ∀ a, code a = num (val a)) (h : ∀ a, val a < 2 ^ b) (hb : 0 < b)
    (hB : b ≤ B) : Ev E (code f) (body (bitPack b fun i => val (f i))) (under (8 * (192 * b))) (joinCode b 11) (joinSteps B 1536 11) := by
  have l := body_lt (bitPack b fun i => val (f i))
  rw [bitPack_length, show 6 * 256 * b / 8 = 192 * b by omega] at l
  refine (join_ev 11 hB (by decide) ⟨List.ofFn fun i => val (f i), ?_, (body_pack (fun _ => h _) hb).symm⟩).as fun _ u => ⟨u, l⟩
  have := many_map (r' := under b) (f := val) (fun _ _ => id) (many_code (l := List.ofFn f) (r := fun a w => under b (val a) w) fun a _ => ⟨e a, h a⟩)
  rwa [List.map_ofFn, List.length_ofFn] at this
abbrev rowsCode (m J : ℕ) (c c' : Code) : Code := .comp (ap .add (joinCode (8 * m) J) (ap .shl (.num 1) (ap .mul (.num (8 * m))
  (walk .id (.num 0) (ap .add (.comp .snd .fst) (.num 1)))))) (turnCode (walk c (.num 0) (.pair (atCell c') (.comp .snd .fst))))
@[irreducible] def rowsSteps (W k J m : ℕ) : ℕ :=
  k * (m + 4 * k.size + 93) + joinSteps W k J + (W.size + 1) * (k.size + 1) + 2 * W.size + k.size + 3 * (W * k) + 70
theorem rows_ev {l : List α} {g : α → Bytes} {r : _root_.Cost.Rep α} {j W : ℕ} (J : ℕ) (len : ∀ a, (g a).length = m) (h : Ev E v l (many r k) c j)
    (H : ∀ z : _root_.Cost.Held r, Ev E (pair v z.w) (body (g z.a)) (under (8 * m)) c' m') (hk : k ≤ 2 ^ J) (hW : 8 * m ≤ W) :
    Ev E v (l.flatMap g) (sized (W * k + 2)) (rowsCode m J c c') (j + rowsSteps W k J m') := by
  have A : Ev E v (l.map fun a => body (g a)) (many (under (8 * m)) k) _ _ := inferInstance
  have L := Encoding.flat_len g m len l
  have lk := Nat.mul_le_mul hW h.long
  refine (A.comp (m' := joinSteps W k J + k * (2 * k.size + 32) + (W.size + 1) * (k.size + 1) + 2 * W.size + k.size + 3 * (W * k) + 35)
    fun u p => ?_).le (by unfold rowsSteps; ring_nf; omega)
  have lt := body_lt (l.flatMap g)
  rw [L, ← mul_assoc] at lt
  have B : Ev E u (body (l.flatMap g)) (sized (W * k + 1)) _ _ := (join_ev J hW hk ⟨_, p, (body_rows len l).symm⟩).as fun _ t =>
    sized_num.2 ⟨t, size_lt.2 (lt.trans_le (Nat.pow_le_pow_right two_pos lk))⟩
  have U := ev_id (E := E) p
  have N : Ev E u l.length (sized (k.size + 1)) _ _ := (inferInstance : Ev E u (l.map fun a => body (g a)).length (upto k) _ _).as
    fun _ t => sized_num.2 ⟨by simpa using t.1, Nat.succ_le_succ (Nat.size_le_size h.long)⟩
  have K := ev_const (E := E) (v := u) hW
  have T := (ev_num 1 2).shl (d := W * k) (inferInstance : Ev E u (8 * m * l.length) (sized (W.size + 1 + (k.size + 1))) _ _) lk
  refine ((inferInstance : Ev E u (body (l.flatMap g) + 1 * 2 ^ (8 * m * l.length)) (sized _) _ _).as fun _ t =>
    sized_pack.2 ⟨by rw [t.1, pack_eq, L, one_mul, mul_assoc]; rfl, by rw [L, ← mul_assoc]; omega⟩).le (by ring_nf; omega)
theorem wide_body (z : _root_.Cost.Held (sized a : _root_.Cost.Rep Wide)) : Ev E (pair v z.w) (body (Encoding.wide z.a)) (under (8 * 4416)) (.comp (joinCode 23 11) .snd) 2400000 :=
  ((ev_snd z.ok).comp fun _ u => u.1 ▸ vec_ev (val := Fin.val) (fun _ => rfl) (fun a => a.2) (by decide) le_rfl).le (by decide +kernel)
instance : _root_.Cost.Sized (joinCode 23 11) 1800 := ⟨(join_size 11 le_rfl).trans (by decide +kernel)⟩
instance : _root_.Cost.Sized (joinCode (8 * 4416) 4) 700 := ⟨(join_size 4 le_rfl).trans (by decide +kernel)⟩
instance {l : List Wide} [h : Ev E v l (many (sized a) 10) c m] : Ev E v (l.flatMap Encoding.wide) (sized 353282)
    (rowsCode 4416 4 c (.comp (joinCode 23 11) .snd)) (m + 34000000) :=
  (rows_ev 4 wide_len h wide_body (by decide) le_rfl).le (Nat.add_le_add_left (by unfold rowsSteps; decide +kernel) _)
theorem code_of (f : Vec 6 Fq) : code (Wide.of f) = code f := by
  rw [code_listed, code_listed]
  exact congrArg (fun g => spine (List.ofFn g)) (funext fun i => congrArg num (Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide))))
theorem wraps_made {t K : ℕ} (ht : 0 < bits t ∧ bits t ≤ 13) (hK : K ≤ 244) : Made 3500 fun g => ∀ E (f : Fin K → Wrap t),
    Ev E (code f) (wraps f) (sized 4872194) g 740000000 := by
  refine ⟨rowsCode (192 * bits t) 8 .id (.comp (joinCode (bits t) 11) .snd), fun E f => ?_, ?_⟩
  · have h : Ev E (code f) (List.ofFn f) (many exact 244) .id 1 := ev_id ((many_code (l := List.ofFn f) (r := exact) fun _ _ => rfl).le (by simpa using hK))
    exact (rows_ev (W := 19968) 8 Whole.wrap_len h (fun z => (ev_snd z.ok).comp fun _ u => u ▸ vec_ev (B := 13) (val := ZMod.val)
      (fun _ => rfl) ZMod.val_lt ht.1 ht.2) (by decide) (by omega)).le (by unfold rowsSteps; decide +kernel)
  · have a := join_size 11 ht.2; have b := join_size 8 (show 8 * (192 * bits t) ≤ 19968 by omega)
    have c := Nat.size_le_size (show 8 * (192 * bits t) ≤ 19968 by omega)
    simp +ground only [joinSize] at a b c
    simp only [Code.size, Nat.size_zero, Nat.size_one]; omega
end Rime.Counted.Strings
