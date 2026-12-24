import MoulinHelped.Counted.Proof.Coordinator.GateOps
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.BoxHash
import MoulinHelped.Counted.Proof.Programs.ByteLean
open Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Gate
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs Function
open Cost.Data (code)
open MoulinHelped.Approvals (Report Grant Trace)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' : Code} {a b k m m' B D : ℕ} {X : Type}

theorem evCell {x : X} {l : List X} {r : Cost.Rep X} (h : Ev E v x r c m) (h' : Ev E v l (many r k) c' m') :
    Ev E v (x :: l) (many r (k + 1)) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => e ▸ many.cons g g'
theorem evWide {_ : Data X} {x : X} (h : Ev E v x (sized a) c m) (e : a ≤ b) : Ev E v x (sized b) c m := h.as fun _ => sized_le e
theorem evEncode {l : List Bytes} (h : Ev E v l (many (sized b) k) c m) (e : (code l).size ≤ B) (hD : B + k * (wd B + 16) + 1 ≤ D) :
    Ev E v (encode l) (sized D) (.comp encode_made.code c) (m + (k * (16 * D + 128 * B + 2 ^ 12) + 32) + 1) :=
  h.comp fun w g => have s : strings B k l w := ⟨⟨(code_of_many g).1, (code_of_many g).1 ▸ e⟩, g.1⟩
    encode_made.spec E B k D l w s ((encode_bits s).trans hD)
theorem evShort {l : List Bytes} (h : Ev E v l (many (sized 35330) k) c m) (e : k ≤ 4 := by decide) :
    Ev E v (encode l) (sized (2 ^ 18)) (.comp encode_made.code c) (m + 2 ^ 27) :=
  have h := h.as fun _ g => g.le (g.1.trans e)
  (evEncode (B := 4 * 35331 + 1) h h.coded.bound (by rw [wd_eq]; decide +kernel)).le (by omega)
def packed (T : Vec 6 Fq) : Bytes := pack [(true, 1536)] (ofQ (nth T))
theorem packed_bits (T : Vec 6 Fq) : (code (packed T)).size ≤ 35330 :=
  (sized_pack.2 ⟨rfl, by simp [packed, pack, Byte.le_length, Form.size, MoulinHelped.width]⟩ : sized 35330 (packed T) _).2
theorem packed_made : Made 2000 fun g => ∀ E (z : Cost.Held (vec 6)), Ev E z.w (packed z.a) (sized 35330) g (2 ^ 30 + 2 ^ 28) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have C (i : Cost.Held (upto 1536)) (l : i.a < 1536) : Ev E (pair z.w i.w) (nth z.a i.a) fq (.op .get) 48 :=
      ⟨_, _, rfl, by rw [nth, dif_pos l, i.ok.1]; exact sized_le (by rw [wd_eq]; decide) (z.ok ⟨i.a, l⟩),
        Nat.mul_le_mul_left 2 ((upto_sized i.ok).2.trans (show wd 1536 ≤ 24 by decide +kernel))⟩
    have A : Ev E z.w (ofQ (nth z.a)) (short 1536) _ _ := ev_short (ev_upto (by decide)) (by decide)
      (fun i l => evBoth (evEmpty (x := (0 : Moulin.Fp)) ⟨by simp [code], by decide⟩) (C i l)) fun i l => by
        rw [ofQ, nth, dif_neg (by omega)]; rfl
    have F : Ev E z.w ([(true, 1536)] : Form) form (quote (code [(true, 1536)])) 20 := ⟨_, _, run_quote ..,
      form_of (a := 2) (b := 12) (k := 1) (many.cons ⟨⟨rfl, by decide⟩, rfl, by decide⟩ (many_nil.2 rfl)) Fact.out, by decide⟩
    exact (((F.two A).comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ Byte.packBy_made.spec E _ _ u w g g'.1.1).tight (packed_bits z.a)).le
      (by dsimp only; decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evPacked {T : Vec 6 Fq} (h : Ev E v T (vec 6) c m) :
    Ev E v (packed T) (sized 35330) (.comp packed_made.code c) (m + (2 ^ 30 + 2 ^ 28) + 1) := h.comp fun w g => packed_made.spec E ⟨T, w, g⟩
theorem loadT_made : Made 300 fun g => ∀ E (T : Vec 6 Fq) w, w = code T → Ev E w T (vec 6) g (2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E T w h => ?_, ?_⟩
  · exact (Box.loadVec (ev_id (r := sized (2 ^ 16)) ⟨h, h ▸ (vec_size T).trans (by decide)⟩)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evLoad {T : Vec 6 Fq} (h : Ev E v T (sized a) c m) : Ev E v T (vec 6) (.comp loadT_made.code c) (m + 2 ^ 20 + 1) :=
  h.comp fun w g => loadT_made.spec E T w g.1
def imaged (A : Mat) (T : Vec 6 Fq) : Vec 6 Fq := A.app fun n => (ofQ (nth T) n).2
theorem imaged_made : Made 2000 fun g => ∀ E (z : Cost.Held (Cost.both mat (vec 6))), Ev E z.w (imaged z.a.1 z.a.2) (vec 6) g (2 ^ 34) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have A : Ev E z.w (fun n : Fin (5 * 256) => (ofQ (nth z.a.2) n).2) (vec 5) _ _ := (ev_id (E := E) z.ok).second.as fun _ g n => by
      have l : n.val < 6 * 256 := by omega
      simp only [ofQ, nth, dif_pos l]; exact g ⟨n, l⟩
    have M := (ev_id (E := E) z.ok).first
    exact ((M.two A).comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ (have := Has.mk g; have := Has.mk g'; app_tables.spec E _ _ u w)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evImage {A : Mat} {T : Vec 6 Fq} (h : Ev E v A (sized a) c m) (h' : Ev E v T (vec 6) c' m') :
    Ev E v (imaged A T) (vec 6) (.comp imaged_made.code (.pair (.comp loadMat_made.code c) c')) (m + 2 ^ 24 + 1 + m' + 1 + 2 ^ 34 + 1) :=
  (evBoth (h.comp fun w g => loadMat_made.spec E A w g.1) h').comp fun w g => imaged_made.spec E ⟨(A, T), w, g⟩
theorem evLabel (s : String) [Named s] :
    Ev E v (label s) (sized 200) (.comp label_made.code (named_made s).code) (98 + 1200 + 1) :=
  ((named_made s).spec E v).comp (label_made.spec E s)
instance versionNamed : Named "moulin-h-1" := ⟨by decide +kernel⟩
instance : Named "holds" := ⟨by decide +kernel⟩
theorem wd_long (h : B < 2 ^ 258) : wd B ≤ 259 := by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 h)
section
variable {r : Report} (h : Ev E v r (sized b) c m)
include h
theorem evRho : Ev E v r.rho (sized 258) (.comp (placeCode 2) c) (m + 6) := inferInstance
theorem evT : Ev E v r.t (sized (2 ^ 16)) (.comp (placeCode 3) c) (m + 8) := inferInstance
theorem evRosterOf : Ev E v r.committee (sized b) (.comp (placeCode 0) c) (m + 2) := inferInstance
theorem evOld : Ev E v r.origin (sized b) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 8) := inferInstance
end
theorem written_made : Made 6000 fun g => ∀ E b (r : Report) w, 2 ^ 20 ≤ b → b < 2 ^ 257 → sized b r w →
    Ev E w (encode [label "holds", r.write]) (sized (b + 2 ^ 19)) g (2 ^ 31 + 1200 * b) := by
  apply Exists.intro; refine ⟨fun E b r w l l' h => ?_, ?_⟩
  · have R := ev_id (E := E) h
    have X : Ev E w (text "moulin-h-1") (sized 98) _ _ := ((named_made "moulin-h-1").spec E w).as fun _ => id
    have P := evPacked (evLoad (evT R))
    have K : Ev E w (List.ofFn r.rho) (sized 258) _ _ := (evRho R).as fun _ => id
    have s := h.1 ▸ h.2
    change (code r.committee).size + ((code r.name).size + ((code r.rho).size + ((code r.t).size + (code r.origin).size + 1) + 1) + 1) + 1 ≤ _ at s
    have W : Ev E w r.write (sized (b + 2 ^ 17)) _ _ := evEncode (B := b + 2 ^ 16) (evCell (evRosterOf R) (evCell (evNameAt (h := R))
      (evCell (evWide K (by omega)) (evCell (evWide P (by omega)) (evCell (evWide X (by omega)) (evCell (evOld R) (evNil (k := 0))))))))
      (by
        have := X.bound; have := P.bound; have := K.bound
        change (code r.committee).size + ((code r.name).size + ((code (List.ofFn r.rho)).size + ((code (packed r.t)).size +
          ((code (text "moulin-h-1")).size + ((code r.origin).size + 1 + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
        omega) (by have := wd_long (B := b + 2 ^ 16) (by omega); omega)
    have Y := evLabel (E := E) (v := w) "holds"
    refine (evEncode (B := b + 2 ^ 18) (evCell (evWide Y (by omega)) (evCell W (evNil (k := 0)))) ?_
      (by have := wd_long (B := b + 2 ^ 18) (by omega); omega)).le (by ring_nf; omega)
    have := Y.bound; have := W.bound
    change (code (label "holds")).size + ((code r.write).size + 1 + 1) + 1 ≤ _
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem reads_made : Made 400 fun g => ∀ E b (r : Report) w, b < 2 ^ 257 → sized b r w → Ev E w r.Reads (sized 2) g (2 ^ 13 + 8 * b) := by
  apply Exists.intro; refine ⟨fun E b r w l h => ?_, ?_⟩
  · have R := ev_id (E := E) h
    have len {y : Bytes} {c m} (h : Ev E w y (sized b) c m) : Ev E w (y.length = 64) (sized 2) _ _ :=
      evSame (inferInstance : Ev E w y.length (sized (wd b)) _ _) (ev_num 64 8)
    have A := len (evRosterOf R); have B := len (evNameAt (h := R)); have C := len (evOld R); have D := evSame (evOld R) evNone
    have := wd_long (B := b) (by omega)
    exact (Ev.wantCode (e := r.committee.length = 64 ∧ r.name.length = 64 ∧ (r.origin = [] ∨ r.origin.length = 64))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Gate
