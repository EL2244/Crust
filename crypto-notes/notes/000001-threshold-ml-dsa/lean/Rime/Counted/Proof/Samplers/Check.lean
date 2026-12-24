import Rime.Counted.Proof.Library.Programs.BoxPoly
import Rime.Counted.Proof.Samplers.CheckHalf
import Rime.Counted.Proof.Samplers.CheckTurn
import Rime.Counted.Proof.Samplers.Share
open Common Cost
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
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ} {ρ : Row}
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
namespace Samplers
theorem fixed_made [Data α] (b : ℕ) (x : α) : Made (b + 1) fun c => (code x).size ≤ b → ∀ E v, Ev E v x (sized b) c b := by
  by_cases h : (code x).size ≤ b
  · exact ⟨quote (code x), fun _ E v => ⟨_, _, run_quote E v _, ⟨rfl, h⟩, h⟩, by rw [size_quote]; omega⟩
  · exact ⟨.id, fun g => absurd g h, by simp [Code.size]⟩
theorem natAbs_lt {z : ℤ} (h : |z| ≤ 2 ^ 27) : z.natAbs < 2 ^ 28 := by rw [Int.abs_eq_natAbs] at h; omega
theorem clamp_eq (a : Fin 128 → ℤ) : clamp a = fun m => if m = 0 then 0 else if 2 ^ 27 < (a m).natAbs then signed (a m < 0) (2 ^ 27) else a m :=
  funext fun m => by unfold clamp signed; split_ifs <;> omega
theorem clamp_made : Made 157 fun c => ∀ E (a : Fin 128 → ℤ) w, table (sized 62) a w → Ev E w (clamp a) (table (sized 32)) c 50000 :=
  ⟨_, fun E a w p => have : Has _ a w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by rw [clamp_eq]; infer_instance) (fun _ t i => ⟨(t i).1, (t i).1 ▸ size_abs (n := 28)
      ((abs_clamp a i).trans_lt (by norm_num))⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem square_made' : Made 2100 fun c => ∀ E (a : Fin 128 → ℤ) w, table (sized 32) (clamp a) w → Ev E w (square' a) (table (sized 67)) c 19502000 :=
  ⟨_, fun E a w p => by
    have : Has _ (clamp a) w := ⟨p⟩; have : Source w (clamp a) := ⟨⟩
    have M := (ev_id (E := E) p).once (f := mirrored) (r' := table (sized _)) fun _ => by unfold mirrored; infer_instance
    have s (i) : (code (mirrored (clamp a) i)).size ≤ 32 := size_abs (n := 28) ((abs_mirrored a i).trans_lt (by norm_num))
    have H := M.comp fun t g => half_made.spec E _ t (fun i => ⟨(g i).1, (g i).1 ▸ s i⟩) fun k => natAbs_lt (abs_mirrored a k)
    exact H.mono (fun _ t i => ⟨(t i).1, (t i).1 ▸ size_abs (n := 63) ((abs_times (abs_mirrored a) (abs_mirrored a) _).trans_lt (by norm_num))⟩)
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem spill_made : Made 257 fun c => ∀ E (z : _root_.Cost.Held (both (both (table (sized 32)) (sized 67)) (both (upto 49) (sized 11)) :
    _root_.Cost.Rep (((Fin 128 → ℤ) × ℤ) × ℕ × ℕ))), |z.a.1.2| ≤ 2 ^ 62 → Ev E z.w (spill z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (sized 56) c 82000 :=
  ⟨_, fun E z h => by
    have R := ((inferInstance : Ev E z.w (z.a.1.2.toNat / 255) (sized _) _ _).tight (b := 57) (size_lt.2 (by rw [abs_le] at h; omega))).comp (root_made.spec E _)
    have H := Ev.once (E := E) (v := z.w) (x := (z.a.1.1, z.a.2.1, 2 * (z.a.1.2.toNat / 255).sqrt * z.a.2.2 / 2 ^ 8))
      (f := fun y => (y.2.1 - 1) * y.2.2 + 2 * ∑ m, (2 * (y.1 m).natAbs - y.2.2)) (r' := sized _) inferInstance fun _ => inferInstance
    exact Ev.mono (r := sized _) H (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_spill {v' s k t} (p : both (both (table (sized 32)) (sized 67)) (both (upto 49) (sized 11)) ((v', s), k, t) w) (h : |s| ≤ 2 ^ 62) :
    Ev E w (spill v' s k t) (sized 56) spill_made.code 82000 := spill_made.spec E ⟨_, w, p⟩ h
theorem factor_lt (u k : ℕ) (h : k ≤ 49) : factor u k < 2 ^ 37 := by
  have a := psiTo_lt (x := min u (2 ^ 33) * min u (2 ^ 33) / 2 ^ 30 + 1)
    (by have := Nat.mul_le_mul (min_le_right u (2 ^ 33)) (min_le_right u (2 ^ 33)); omega) 24 le_rfl
  have b : 2 ^ 40 / (257 - k) ≤ 2 ^ 40 / 208 := Nat.div_le_div_left (by omega) (by decide)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 a.le) (Nat.add_le_add_right b 1)
  unfold factor; omega
theorem factor_made : Made 403 fun c => ∀ E (u k : ℕ) w w', sized 56 u w → upto 49 k w' → Ev E (pair w w') (factor u k) (sized 38) c 133000 :=
  ⟨_, fun E u k w w' p p' => by
    have : Has _ u w := ⟨p⟩; have : Has _ k w' := ⟨p'⟩
    have P := ((inferInstance : Ev E (pair w w') (min u (2 ^ 33)) (sized _) _ _).upto (min_le_right ..)).comp (psi_made.spec E _)
    have Q := (inferInstance : Ev E (pair w w') (2 ^ 40 / (257 - k) + 1) (sized _) _ _)
    have H := (Ev.beside' P Q).once (f := fun y => 2 * y.1 * y.2 / 2 ^ 40 + 1) (r' := sized _) fun _ => inferInstance
    exact (Ev.tight (e := factor u k) H (size_lt.2 (factor_lt u k p'.2))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev state (b : ℕ) : _root_.Cost.Rep ((Fin 128 → ℤ) × ℤ × Bool) := both (table (sized 62)) (both (sized b) (sized 2))
instance {x : ℤ} [h : Ev E v x (sized a) c m] [l : _root_.Cost.Le a 110] : Ev E v (x / 2 ^ 60) (sized 52) (.comp (shift_made 60).code c) (m + 640) :=
  (ev_shift 60 47 h l.out).le (by rw [show wd 60 = 7 by decide +kernel]; omega)
theorem turnOn_made : Made 1116 fun c => ∀ b E (z : _root_.Cost.Held (both (both (state b) (both (table (sized 32)) (table (sized 67)))) (both (sized 56) (both (sized 38) (upto 49))))),
    Ev E z.w (turnOn z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (state (max b 66 + 2)) c (660000 + 12 * b) :=
  ⟨_, fun b E z => Ev.mono (r := both (table (sized _)) (both (sized _) (sized _))) (by unfold turnOn; infer_instance)
    (fun _ t => ⟨fun i => sized_le (by decide +kernel) (t.1 i), sized_le (by simp only [wd_eq, show Nat.size 49 = 6 by decide +kernel]; omega) t.2.1, t.2.2⟩)
    (by simp only [wd_eq, sz, sz', show Nat.size 49 = 6 ∧ Nat.size 27 = 5 by decide +kernel, Nat.zero_mod]; omega), Sized.out.trans (by decide +kernel)⟩
theorem ev_turnOn {s v' g u f k} (p : both (both (state b) (both (table (sized 32)) (table (sized 67)))) (both (sized 56) (both (sized 38) (upto 49)))
    ((s, v', g), u, f, k) w) : Ev E w (turnOn s v' g u f k) (state (max b 66 + 2)) turnOn_made.code (660000 + 12 * b) := turnOn_made.spec b E ⟨_, w, p⟩
theorem parts_made : Made 2600 fun c => ∀ E (a : Fin 128 → ℤ) (k : ℕ × ℕ) u w, table (sized 62) a u → both (upto 49) (sized 11) k w →
    Ev E (pair u w) ((clamp a, square' a), spill (clamp a) (square' a 0) k.1 k.2) (both (both (table (sized 32)) (table (sized 67))) (sized 56)) c 19645000 :=
  ⟨_, fun E a k u w p p' => by
    have V := (ev_fst (E := E) (v := pair u w) p).comp fun s g => (clamp_made.spec E a s g).comp fun t g' => Ev.beside' (ev_id g') (square_made'.spec E a t g')
    have X := (Ev.beside' V (ev_snd p')).once (f := fun y => (y.1, (y.1.1, y.1.2 0), y.2))
      (r' := both (both (table (sized 32)) (table (sized 67))) (both (both (table (sized 32)) (sized 67)) (both (upto 49) (sized 11)))) fun _ => inferInstance
    have H := X.comp fun t g => Ev.beside' (ev_fst g.1) ((ev_snd' g.2).comp fun s g' => ev_spill (k := k.1) (t := k.2) g'
      ((abs_times (abs_mirrored _) (abs_mirrored _) _).trans (by norm_num)))
    exact H.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {u k : ℕ} [h : Ev E v u (sized 56) c m] [h' : Ev E v k (upto 49) c' m'] :
    Ev E v (factor u k) (sized 38) (.comp factor_made.code (.pair c c')) (m + m' + 1 + 133000 + 1) := h.via h' (factor_made.spec E u k)
theorem turn_made : Made 4200 fun c => ∀ b E (z : _root_.Cost.Held (both (state b) (both (upto 49) (sized 11)))),
    Ev E z.w (turn' z.a.1 z.a.2) (state (max b 66 + 2)) c (20445000 + 12 * b) :=
  ⟨_, fun b E z => by
    have B := Ev.beside' (ev_id (E := E) z.ok) ((inferInstance : Ev E z.w z.a.1.1 (table (sized 62)) _ _).via (ev_snd' z.ok.2) (parts_made.spec E _ _))
    have C := B.once (f := fun y => ((y.1.1, y.2.1), y.2.2, factor y.2.2 y.1.2.1, y.1.2.1))
      (r' := both (both (state b) (both (table (sized 32)) (table (sized 67)))) (both (sized 56) (both (sized 38) (upto 49)))) fun y => inferInstance
    dsimp only at C
    have D := C.comp fun w p => ev_turnOn p
    exact D.le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_turn {s k u} (p : state b s u) (p' : both (upto 49) (sized 11) k w) :
    Ev E (pair u w) (turn' s k) (state (max b 66 + 2)) turn_made.code (20445000 + 12 * b) := turn_made.spec b E ⟨(s, k), pair u w, p, p'⟩
def turns : List (ℕ × ℕ) := (List.range 48).map fun i => (49 - i, (Rime.cut (49 - i)).toNat)
theorem logMgf_eq (a : Fin 128 → ℤ) : logMgf (Vector.ofFn a) = (turns.foldl turn' (a, 0, true)).2 := by
  have (l : List ℕ) (h : ∀ i ∈ l, i < 48) : ∀ s, asFun ((l.map (49 - ·)).foldl mgfStep s) =
      (l.map fun i => (49 - i, (Rime.cut (49 - i)).toNat)).foldl turn' (asFun s) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons i l ih =>
      intro s; have := h i (by simp)
      rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons, ih fun j e => h j (by simp [e]), turn_eq s _ (by omega) (by omega)]
  have e := congrArg Prod.snd (this (List.range 48) (fun _ => List.mem_range.1) (Vector.ofFn a, 0, true))
  rwa [show asFun (Vector.ofFn a, 0, true) = (a, 0, true) from Prod.ext (funext fun m => by simp [asFun]) rfl] at e
theorem logMgf_made : Made 5260 fun c => ∀ E (a : Fin 128 → ℤ) w, table (sized 62) a w →
    Ev E w (logMgf (Vector.ofFn a)) (both (sized 164) (sized 2)) c 981500000 :=
  ⟨_, fun E a w p => by
    have : Has _ a w := ⟨p⟩
    have T : Ev E w turns (many (both (upto 49) (sized 11)) 48) _ _ := ((fixed_made 1000 turns).spec (by decide +kernel) E w).as fun _ g => g.1 ▸
      (many_code fun x e => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 e; have := cut_nonneg (49 - i)
        exact ⟨⟨rfl, Nat.sub_le ..⟩, rfl, size_lt.2 (by omega)⟩).le (by simp [turns])
    have H := T.walk (e := turns.foldl turn' (a, 0, true)) (s₁ := state 164) (m'' := 20447100)
      (c'' := .comp turn_made.code (.pair (.comp .snd .fst) .snd)) (fun d => state (66 + 2 * d.length) (d.foldl turn' (a, 0, true)))
      (inferInstance : Ev E w (a, (0 : ℤ), true) (both _ (both (sized _) (sized _))) _ _) (fun _ g => ⟨g.1, sized_le (by decide) g.2.1, g.2.2⟩)
      (fun d y t e u s q g => by
        have l := done_lt e (show turns.length ≤ 48 by simp [turns])
        have s := (Ev.soFar (E := E) (v := w) (u := u) g).via (ev_snd q) fun a b p p' => (ev_turn p p' : Ev E (pair a b) _ _ turn_made.code (20445000 + 12 * (66 + 2 * d.length)))
        refine (s.le (by omega)).as fun _ t => ?_
        rw [List.foldl_append, List.length_append]; exact ⟨t.1, sized_le (by simp; omega) t.2.1, t.2.2⟩)
      fun _ g => ⟨g.1, sized_le (by simp [turns]) g.2.1, g.2.2⟩
    rw [logMgf_eq]
    exact (H.comp fun _ g => ev_snd' g.2).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem row_check : ∀ ρ ∈ Rime.rows, ρ.tilt < 2 ^ 6 ∧ |ρ.off| < 2 ^ 36 ∧ 2 ^ 88 / ρ.nom < 2 ^ 65 := by decide +kernel
def tailSum (un : Fin 128 → ℤ) : ℕ := ∑ m, if m = 0 then 0 else (un m).natAbs ^ 2
def spreadOn (lam off : ℤ) (r : ℤ × Bool) (mean : ℤ) (s : ℕ) : Bool := r.2 && decide (off + lam * mean + r.1 ≤ 0) &&
  decide (225792 * s / 2 ^ 20 < (((2 ^ 32 : ℕ) : ℤ) - mean).natAbs ^ 2)
theorem spread_eq (lam : ℕ) (off : ℤ) (un : Fin 128 → ℤ) : spread lam off (Vector.ofFn un) =
    spreadOn lam off (logMgf (Vector.ofFn fun m => lam * un m / 2 ^ 10)) (49 * un 0 / 2 ^ 10 + 1) (tailSum un) := by
  have e : ∑ m ∈ univ.erase 0, un m ^ 2 = tailSum un := by
    rw [sum_erase', tailSum, Nat.cast_sum]; exact sum_congr rfl fun m _ => by split_ifs <;> simp
  simp only [spread, spreadOn, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Fin.zero_eta, Nat.cast_ofNat, e]
  congr 2; rw [eq_iff_iff, ← Int.ofNat_lt, Nat.cast_pow, Int.natAbs_sq, sq]; push_cast; rfl
theorem spreadOn_made : Made 656 fun c => ∀ E (z : _root_.Cost.Held (both (both (both (sized 10) (sized 40)) (both (sized 164) (sized 2))) (both (sized 63) (sized 120)) :
    _root_.Cost.Rep (((ℤ × ℤ) × ℤ × Bool) × ℤ × ℕ))), Ev E z.w (spreadOn z.a.1.1.1 z.a.1.1.2 z.a.1.2 z.a.2.1 z.a.2.2) (sized 2) c 16000 :=
  ⟨_, fun E z => Ev.le (by unfold spreadOn; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_spreadOn {l o r s t} (p : both (both (both (sized 10) (sized 40)) (both (sized 164) (sized 2))) (both (sized 63) (sized 120))
    (((l, o), r), s, t) w) : Ev E w (spreadOn l o r s t) (sized 2) spreadOn_made.code 16000 := spreadOn_made.spec E ⟨_, w, p⟩
theorem spread_made (ρ : Row) : Made 6520 fun c => ρ ∈ Rime.rows → ∀ E (un : Fin 128 → ℤ) w, table (sized 54) un w →
    Ev E w (spread ρ.tilt ρ.off (Vector.ofFn un)) (sized 2) c 982200000 :=
  ⟨_, fun h E un w p => by
    have : Has _ un w := ⟨p⟩
    have t := row_check ρ h
    have L (v) : Ev E v (ρ.tilt : ℤ) (sized 10) _ _ := (fixed_made 10 _).spec (size_abs (n := 6) (by rw [Nat.abs_cast]; exact_mod_cast t.1)) E v
    have O := (fixed_made 40 ρ.off).spec (size_abs t.2.1) E w
    have A := (Ev.tab (E := E) (v := w) (f := fun m => ρ.tilt * un m / 2 ^ 10) fun i => ev_shift 10 53
      (have := L (pair w i.w); (inferInstance : Ev E (pair w i.w) (ρ.tilt * un i.a) (sized _) _ _))).comp fun s g =>
        logMgf_made.spec E _ s fun i => sized_le (by decide) (g i)
    have M := ev_shift 10 56 (inferInstance : Ev E w (49 * un 0) (sized _) _ _)
    have M' : Ev E w (49 * un 0 / 2 ^ 10 + 1) (sized 63) _ _ := M.via (inferInstance : Ev E w (1 : ℤ) (sized 4) _ _) (add_made.spec 61 4 E _ _)
    have R : Ev E w (tailSum un) (sized 120) _ _ := Ev.as (r := sized _) (by unfold tailSum; infer_instance) fun _ => sized_le (by decide +kernel)
    have H := (Ev.beside' (Ev.beside' (Ev.beside' (L w) O) A) (Ev.beside' M' R)).comp fun _ => ev_spreadOn
    rw [spread_eq]
    exact H.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem self_made : Made 756 fun c => ∀ E (p : Fin 256 → ℤ) w, table (sized 21) p w → (∀ k, |p k| ≤ 2 ^ 9) →
    Ev E w (lowHalf p (conj p)) (table (sized 34)) c 10420000 :=
  ⟨_, fun E p w g b => ((ev_id g).via (Library.Programs.Box.conj_made.spec 21 E p w g) fun u u' q q' => (low_made 10).spec (by decide) E _ _ u u'
    (fun i => sized_le (by decide) (q i)) (fun i => sized_le (by decide) (q' i)) (fun k => by have := b k; rw [Int.abs_eq_natAbs] at this; omega)
    fun k => by have := b 0; have := b (-k); rw [Int.abs_eq_natAbs] at *; unfold conj; split_ifs <;> omega).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem abs_self {p : Fin 256 → ℤ} (b : ∀ k, |p k| ≤ 2 ^ 9) (k) : |Rime.times p (conj p) k| ≤ 2 ^ 26 :=
  (abs_times (Y := 2 ^ 9) b (fun k => by unfold conj; split_ifs <;> simp [b, -Int.reducePow]) k).trans (by norm_num)
theorem abs_gram {N : Pair} (b : (∀ k, |N.1 k| ≤ 2 ^ 9) ∧ ∀ k, |N.2 k| ≤ 2 ^ 9) (k) : |gram N k| < 2 ^ 31 := by
  have h₁ := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ _ fun l _ => abs_self (p := part N.1 l) (fun _ => b.1 _) k)
  have h₂ := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ _ fun l _ => abs_self (p := part N.2 l) (fun _ => b.2 _) k)
  rw [abs_le] at h₁ h₂; simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h₁ h₂
  rw [gram, abs_lt]; constructor <;> linarith
theorem grams_made : Made 2340 fun c => ∀ E (N : Pair) w, pairOf 21 N w → ((∀ k, |N.1 k| ≤ 2 ^ 9) ∧ ∀ k, |N.2 k| ≤ 2 ^ 9) →
    Ev E w (fun m : Fin 128 => gram N (m.castLE (by decide))) (table (sized 35)) c 117000000 :=
  ⟨_, fun E N w p b => by
    have : Has _ N w := ⟨p⟩
    have G₁ := Ev.tab (E := E) (v := w) (f := fun l => lowHalf (part N.1 l) (conj (part N.1 l))) fun i =>
      (inferInstance : Ev E (pair w i.w) (part N.1 i.a) (table (sized 21)) _ _).comp fun s g => self_made.spec E _ s g fun _ => b.1 _
    have G₂ := Ev.tab (E := E) (v := w) (f := fun l => lowHalf (part N.2 l) (conj (part N.2 l))) fun i =>
      (inferInstance : Ev E (pair w i.w) (part N.2 i.a) (table (sized 21)) _ _).comp fun s g => self_made.spec E _ s g fun _ => b.2 _
    have H := (Ev.beside' G₁ G₂).once (f := fun z (m : Fin 128) => ∑ l, z.1 l m + 2 * ∑ l, z.2 l m) (r' := table (sized _)) fun _ => inferInstance
    exact Ev.mono (r := table (sized _)) H (fun _ t i => ⟨(t i).1, (t i).1 ▸ size_abs (abs_gram b _)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem units_made (K : ℤ) : Made 298 fun c => |K| < 2 ^ 65 → ∀ E (g : Fin 128 → ℤ) w, table (sized 35) g w → (∀ m, |g m| < 2 ^ 31) →
    Ev E w (fun m => g m * K / 2 ^ 48) (table (sized 54)) c 420000 :=
  ⟨_, fun k E g w p b => by
    have : Has _ g w := ⟨p⟩
    have H := Ev.tab (E := E) (v := w) (f := fun m => g m * K / 2 ^ 48) fun i => (ev_shift 48 55 ((inferInstance : Ev E (pair w i.w) (g i.a) (sized 35) _ _).via
      ((fixed_made 69 K).spec (size_abs k) E _) (mul_made.spec 35 69 E _ _))).tight (b := 54) (size_abs (n := 50) ((abs_shift (k := 48) (b := 48) (by
        rw [abs_mul, show 48 + 48 = 31 + 65 from rfl, pow_add]; exact mul_lt_mul'' (b _) k (abs_nonneg _) (abs_nonneg _))).trans (by norm_num)))
    exact H.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def inRange (B : ℤ) (N : Pair) : Prop := (∀ i, -B ≤ N.1 i ∧ N.1 i < B) ∧ ∀ i, -B ≤ N.2 i ∧ N.2 i < B
theorem inRange_made : Made 558 fun c => ∀ E (B : ℤ) (N : Pair) u w, sized 14 B u → pairOf 21 N w → Ev E (pair u w) (inRange B N) (sized 2) c 1700000 :=
  ⟨_, fun E B N u w p p' => have : Has _ B u := ⟨p⟩; have : Has _ N w := ⟨p'⟩
    Ev.le (by unfold inRange; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem check_eq (nb nom lam : ℕ) (off : ℤ) (N : Pair) : keyCheck nb nom lam off N = (decide (inRange (2 ^ nb) N) &&
    spread lam off (Vector.ofFn fun m : Fin 128 => gram N (m.castLE (by decide)) * (2 ^ 88 / nom) / 2 ^ 48)) := by
  rw [keyCheck]; congr 1; exact decide_eq_decide.2 Iff.rfl
end Samplers
open Rime.Counted.Samplers
theorem check_made (ρ : Row) : Made 10000 fun c => ρ ∈ Rime.rows → ∀ E (N : Pair) w, pairs 17 N w →
    Ev E w (keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N) (sized 2) c 1102500000 :=
  ⟨_, fun h E N w p => by
    have t : (2 : ℤ) ^ ρ.nb ≤ 2 ^ 9 := pow_le_pow_right₀ one_le_two (row_facts ρ h).2.2.2.2.2.2.2.2
    have k : |(2 : ℤ) ^ 88 / ρ.nom| < 2 ^ 65 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (row_check ρ h).2.2
    have b (e : inRange (2 ^ ρ.nb) N) : (∀ k, |N.1 k| ≤ 2 ^ 9) ∧ ∀ k, |N.2 k| ≤ 2 ^ 9 :=
      ⟨fun k => abs_le.2 (by have := e.1 k; omega), fun k => abs_le.2 (by have := e.2 k; omega)⟩
    have H := (loadPair_made.spec 17 E N w p).comp fun s g =>
      (((fixed_made 14 ((2 : ℤ) ^ ρ.nb)).spec (size_abs (n := 10) (by rw [abs_of_pos (by positivity)]; omega)) E s).via (ev_id g)
        (inRange_made.spec E _ N)).branch (e := keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N) (r := sized 2) (fun _ => test_zero)
        (fun e => (((grams_made.spec E N s g (b e)).comp fun y q => (units_made _).spec k E _ y q fun _ => abs_gram (b e) _).comp
          ((spread_made ρ).spec h E _)).as fun _ t => by rw [check_eq, decide_eq_true e, Bool.true_and]; exact t)
        fun e => (inferInstance : Ev E s false (sized 2) _ _).as fun _ t => by rw [check_eq, decide_eq_false e, Bool.false_and]; exact t
    exact H.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
