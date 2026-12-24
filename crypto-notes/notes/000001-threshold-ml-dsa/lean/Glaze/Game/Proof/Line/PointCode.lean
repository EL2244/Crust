import Glaze.Game.Proof.Line.FreeCodeParts
/-! # Code for the point -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val Heavy
open Cost.Leak (held_lt ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
namespace Point
variable {ρ : Row}

/-- One of three constants. -/
theorem pick_made {f : Fin 3 → ℤ} {k : ℕ} (h : ∀ j, (f j).natAbs < 2 ^ k) : Cost.Made (3 * (k + 12) + 100) fun c => ∀ E (j : Fin 3),
    Ev E (num j) (f j) (int (k + 4)) c (3 * (k + 64) + 100) :=
  have M := consts_made (n := 3) (f := fun i => f (Fin.ofNat 3 i)) fun i _ => h _
  ⟨M.code, fun E j => ((M.spec E j j.isLt).as fun _ u => by rwa [Fin.ofNat_val_eq_self] at u).le (by
    have : Nat.size 3 = 2 := by decide
    omega), Sized.out⟩
theorem comb_lt (i : ℕ) (h : i < 128) : ((combIntegers.getD i 0 : ℕ) : ℤ).natAbs < 2 ^ 39 := by
  have := (Qty.Honest.comb_mem ⟨i, h⟩).2
  simp only at this
  omega
/-- The place on the chain, beside the point. -/
def placed : Cost.Rep (ℤ × Fin 128) := fun y w => both (int 12) (int 58) (y.1, point y) w
/-- On (the place on the chain, the place in the comb). -/
theorem point_made : Cost.Made 7400 fun c => ∀ E (K : ℤ) (J : Fin 128) u w, int 12 K u → sized 9 J w → Ev E (.pair u w) (K, J) placed c 18000 :=
  ⟨_, fun E K J u w p p' => by
    have : Has _ K u := ⟨p⟩
    have A := (const_made (z := 3 * 2 ^ 37) (k := 39) (by norm_num)).spec E (.pair u w)
    have B := (ev_snd (E := E) (v := u) p').comp fun z q => (show z = num J from q.1) ▸ (consts_made comb_lt).spec E J J.isLt
    exact ((inferInstance : Ev E (.pair u w) (K, K * (3 * 2 ^ 37) + ((combIntegers.getD J 0 : ℕ) : ℤ)) (both (sized _) (sized _)) _ _).as
      (r' := placed) (e' := (K, J)) fun _ q => ⟨sized_le (by decide +kernel) q.1, sized_le (by decide +kernel) q.2⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

def first (ρ : Row) (j : Fin 3) : ℤ := ![-32, (ρ.chain : ℤ), 0] j
def best (ρ : Row) (j : Fin 3) : ℤ × Fin 128 := ![((-1 : ℤ), (127 : Fin 128)), ((ρ.chain : ℤ), 0), (0, 0)] j
theorem figures : ∀ ρ ∈ rows, ρ.chain < 2 ^ 5 ∧ (∀ j, (first ρ j).natAbs < 2 ^ 7) ∧ (∀ j, (best ρ j).1.natAbs < 2 ^ 8) ∧
    (∀ j, (point (best ρ j)).natAbs < 2 ^ 54) ∧ (∀ j, (side j * lift ρ j).natAbs < 2 ^ 8) ∧ ∀ j, (level ρ j (best ρ j)).natAbs < 2 ^ 60 := by
  decide +kernel
theorem unit_lt : (fix 700 unit).natAbs < 2 ^ 701 := Free.fix_lt (j := 0) (by
  have := Qty.unit_mem
  rw [abs_le]; constructor <;> linarith [this.1, this.2])

theorem draw_made (h : ρ ∈ rows) : Cost.Made 8100 fun c => ∀ j : Fin 3,
    Plays (num j) ((evenBy (first ρ j) 5).bind fun K => (Common.unif (Fin 128)).map (K, ·)) placed c 19500 :=
  ⟨_, fun j Q R J => by
    have A := (Ex.from ((ev_num 5 4).two ((pick_made (figures ρ h).2.1).spec lib j)) fun _ ⟨a, a', e, q, q'⟩ =>
      e ▸ (sized_num.1 q).1 ▸ even_made.spec _ 5 11 a' (by decide) (by decide) q' Q R J).mono (r₁ := int 12) (fun _ _ h => h.1) le_rfl
    have B (K : Cost.Held (int 12)) : Ex lib 0 J (.pair (num j) K.w) (sample ((Common.unif (Fin 128)).map (K.a, ·))) placed _ _ :=
      Ex.alike (alike_map _ _) (ex_map (f := (K.a, ·)) (r' := placed)
        ((inferInstance : Ex lib 0 J (.pair (num j) K.w) (sample (Common.unif (Fin 128))) (sized _) _ _).mono (r₁ := sized 9)
          (fun _ _ => sized_le (by decide +kernel)) le_rfl)
        fun t => (Short.ev_sf K.ok).via (ev_snd t.ok) (point_made.spec lib K.a t.a))
    exact (Ex.alike (alike_bind _ _) (ex_bind' (k := fun K => sample ((Common.unif (Fin 128)).map (K, ·))) A B)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem test_made (h : ρ ∈ rows) : Cost.Made 4000 fun c => ∀ (j : Fin 3) y w, placed y w → Plays (.pair (num j) w)
    (if j = 2 ∧ ρ.chain ≤ y.1 then pure false else coin ((level ρ j (best ρ j) - level ρ j y) * fix 700 unit / 2 ^ 60)) (sized 2) c 35000000 :=
  ⟨_, fun j y w p Q R J => by
    have K : Ev lib (.pair (num j) w) y.1 (int 12) (.comp .fst .snd) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
    have X : Ev lib (.pair (num j) w) (point y) (int 58) (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2, le_rfl⟩
    have I : Ev lib (.pair (num j) w) j.val (sized 3) .fst 1 := ⟨_, _, rfl, held_lt (k := 2) (by omega), le_rfl⟩
    have C := (const_made (z := ρ.chain) (k := 5) (figures ρ h).1).spec lib (.pair (num j) w)
    have T := (inferInstance : Ev lib (.pair (num j) w) (j.val = 2 ∧ (ρ.chain : ℤ) ≤ y.1) (sized _) _ _).test (p' := j = 2 ∧ ρ.chain ≤ y.1)
      (and_congr_left' ⟨fun e => Fin.ext e, fun e => e ▸ rfl⟩)
    have no : Ex lib 0 J (.pair (num j) w) (sample (pure false)) (sized 2) _ _ := Ex.alike (.sure _ _) (Ex.pure (h := inferInstance))
    have A := (const_made (z := 3 * 2 ^ 37) (k := 39) (by norm_num)).spec lib (.pair (num j) w)
    have S := ((pick_made (figures ρ h).2.2.2.2.1).spec lib j).inRound (s := w)
    have L := ((pick_made (figures ρ h).2.2.2.2.2).spec lib j).inRound (s := w)
    have U := (const_made unit_lt).spec lib (.pair (num j) w)
    have D := (const_made (z := 2 ^ 60) (k := 61) (by norm_num)).spec lib (.pair (num j) w)
    have yes := Ex.from (inferInstance : Ev lib (.pair (num j) w) 
      ((level ρ j (best ρ j) - (side j * lift ρ j * point y - y.1 * (3 * 2 ^ 37))) * fix 700 unit / 2 ^ 60) (sized _) _ _)
      fun z q => coin_made.spec _ _ z q Q R J
    rw [apply_ite sample]
    exact (Ex.ite (h := T) (h' := no) (h'' := yes)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Point
open Point

theorem pointCode : PointCode := fun ρ h =>
  ⟨_, fun j Q R J => by
    have all : Ex lib 0 J (num j) (sample (pointBy ρ j)) placed _ _ := ex_retry (n := 2 ^ 20) ((draw_made h).spec j Q R J)
      (fun z => (test_made h).spec j z.a z.w z.ok Q R J)
      ((Short.ev_both ((pick_made (figures ρ h).2.2.1).spec lib j) ((pick_made (figures ρ h).2.2.2.1).spec lib j)).as (e' := best ρ j) fun _ => id)
    exact (Ex.alike (alike_map _ _) (ex_map (f := point) (r' := int 60) all fun z =>
      (⟨_, _, rfl, sized_le (by decide) z.ok.2, le_rfl⟩ : Ev lib (.pair (num j) z.w) (point z.a) (int 60) (.comp .snd .snd) 3))).mono
      (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line
