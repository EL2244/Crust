import Glaze.Game.Proof.Line.DitherCode
/-! # Code for the sum of the honest scores -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Tally
open Common hiding Vec
open Real Classical JointTest Heavy Cost Cost.Val Ops
open Cost.Leak (fits abs_lt_of abs_div_le held_lt ev_pair ex_map draw_pure)
open Cost.Nilas (lib)
open Cost.Short (ev_up ev_sf ev_ff ev_fst)
open Cheater (rd ex_keep ex_draw ex_via fix_lt abs_le_pow)
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Cost.Code} {a b m m' : ℕ} {r : Rep α} {r' : Rep β}

theorem total_made : Cost.Made 400 fun g => ∀ E (h : ℕ) (f : Fin h → ℤ) w, h ≤ 7 → table (int 90) f w →
    Ev E (.pair (num h) w) (∑ i, f i) (int 96) g 30000 :=
  ⟨_, fun E h f w l p => by
    have : Has _ f w := ⟨p⟩
    have : Up E (.pair (num h) w) h 7 .fst 1 := ⟨_, _, rfl, ⟨rfl, l⟩, le_rfl⟩
    exact (inferInstance : Ev E (.pair (num h) w) (∑ i, f i) (sized _) _ _).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- On (the number of scores, the tilt). -/
theorem added_made (hL : LeaningCode) {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made (2 ^ 22 + 2 ^ 15 + 2000) fun g => ∀ (h : ℕ) (s : ℤ) w, h ≤ 7 → |s| ≤ 100 →
    int 12 s w → Plays (.pair (num h) w) ((allBy h fun _ => leaningBy ρ s).map (Option.map (∑ i, · i))) (maybe (int 96)) g (2 ^ 43) :=
  have L := hL ρ hρ
  ⟨_, fun h s w l t p Q R J => by
    have A := ex_all (J := J) (N := 7) (v := .pair (num h) w) (p := fun _ : Fin h => leaningBy ρ s) (rd .fst 1 ⟨rfl, l⟩)
      fun i => Ex.from (ev_sf p) fun y q => L.spec s y t q Q R J
    exact (Ex.alike (alike_map _ _) (ex_map (r' := maybe (int 96)) A fun z => Ev.caseOption (Option.map (∑ i, · i)) (ev_snd z.ok) (rd (.num 0) 1 rfl) fun y =>
      (evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) .snd) (total_made.spec lib h y.a y.w l y.ok) rfl).tag 1 fun _ u => ⟨rfl, u⟩)).mono
      (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

theorem place_made : Cost.Made 300 fun g => ∀ h ≤ 7, Plays (num h) (interval 0 (h - 1)) (int 12) g 600 :=
  ⟨_, fun h l Q R J => by
    have : Has (upto 7) h (num h) := ⟨rfl, l⟩
    have D := (inferInstance : Ex lib 0 J (num h) (sample (Common.unif (Fin (h - 1 + 1)))) (sized _) _ _)
    exact (Ex.alike (alike_map _ _) (ex_map (f := fun x : Fin (h - 1 + 1) => (0 : ℤ) + x.val) (r' := sized _) D fun z => inferInstance)).mono
      (fun _ _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem here_made : Cost.Made 100 fun g => ∀ E (j : ℕ) (i : ℤ) v w u, int 12 i w → sized 4 j u →
    Ev E (.pair (.pair v w) u) (decide ((j : ℤ) = i)) (sized 2) g 100 :=
  ⟨_, fun E j i v w u p q => have : Has _ i w := ⟨p⟩; have : Has _ j u := ⟨q⟩
    Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The sum, if no earlier radius lies beyond the ends. -/
def first {h : ℕ} (i : ℤ) (n : Fin h → ℤ × Bool) : Option ℤ := if ∀ j : Fin h, (j : ℤ) < i → ¬ (n j).2 then some (∑ j, (n j).1) else none
theorem first_made : Cost.Made 900 fun g => ∀ E (h : ℕ) (i : ℤ) (n : Fin h → ℤ × Bool) w u, h ≤ 7 → int 12 i w → table (both (int 90) (sized 2)) n u →
    Ev E (.pair (.pair (num h) w) u) (first i n) (maybe (int 96)) g 40000 :=
  ⟨_, fun E h i n w u l p q => by
    have : Has _ i w := ⟨p⟩; have : Has _ n u := ⟨q⟩
    have : Up E (.pair (.pair (num h) w) u) h 7 (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, l⟩, le_rfl⟩
    have T := (inferInstance : Ev E (.pair (.pair (num h) w) u) (∀ j : Fin h, (j : ℤ) < i → ¬ (n j).2) (sized _) _ _)
    have S := (inferInstance : Ev E (.pair (.pair (num h) w) u) (∑ j, (n j).1) (sized _) _ _).mono (r' := int 96) (fun _ => sized_le (by decide +kernel)) le_rfl
    exact (T.branch (fun _ => test_zero) (fun e => S.tag 1 fun _ t => by rw [first, if_pos e]; exact ⟨rfl, t⟩)
      fun e => rd (.num 0) 1 (by rw [first, if_neg e]; rfl)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem outside_eq (ρ : Row) (h : ℕ) : outsideBy ρ h = interval 0 (h - 1) >>= fun i =>
    (each h fun j => freeBy ρ (decide ((j : ℤ) = i))) >>= fun n => pure (first i n) := by unfold outsideBy first; rfl
theorem outside_made (hF : FreeCode) {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made (2 ^ 16 + 2000) fun g => ∀ h ≤ 7,
    Plays (num h) (outsideBy ρ h) (maybe (int 96)) g (7 * 2 ^ 50 + 50000) :=
  have F := hF ρ hρ
  ⟨_, fun h l Q R J => by
    have all (i : Cost.Held (int 12)) := Ex.alike (alike_each _ fun j : Fin h => freeBy ρ (decide ((j : ℤ) = i.a)))
      (Ex.each (E := lib) (δ := 0) (J := J) (v := .pair (num h) i.w) (N := 7) (c' := .fst) (n' := 1) (f := fun j => sample (freeBy ρ (decide ((j : ℤ) = i.a))))
        (s := fun _ => both (int 90) (sized 2)) (hk := ⟨_, _, rfl, ⟨rfl, l⟩, le_rfl⟩)
        (h := fun j => Ex.from (here_made.spec lib j.a i.a _ i.w j.w i.ok ⟨j.ok.1, j.ok.2.trans (by decide +kernel)⟩) fun y q => q.1 ▸ F.spec _ Q R J))
    rw [outside_eq]
    exact (ex_draw (f := fun i => (each h fun j => freeBy ρ (decide ((j : ℤ) = i))) >>= fun n => pure (first i n)) (place_made.spec h l Q R J) fun i =>
      ex_draw (f := fun n => pure (first i.a n)) (all i) fun n => draw_pure (first_made.spec lib h i.a n.a i.w n.w l i.ok n.ok)).mono
      (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

theorem _root_.Glaze.Game.Line.scoresCode_of (hL : LeaningCode) (hF : FreeCode) : ScoresCode := fun ρ hρ =>
  have t : tilt ρ ≤ 100 := (by decide +kernel : ∀ ρ ∈ rows, tilt ρ ≤ 100) ρ hρ
  have A := const_made (z := tilt ρ) (k := 7) (by omega)
  have B := const_made (z := -tilt ρ) (k := 7) (by omega)
  ⟨_, fun h l j Q R J => by
    have : Has (sized 3) j (num j) := ⟨⟨rfl, (Small.out j).trans (by decide +kernel)⟩⟩
    have T := (inferInstance : Ev lib (.pair (num h) (num j)) (j = 2) (sized _) _ _)
    have a := A.spec lib (.pair (num h) (num j)); have b := B.spec lib (.pair (num h) (num j))
    have S := (inferInstance : Ev lib (.pair (num h) (num j)) (if j = 0 then (tilt ρ : ℤ) else -tilt ρ) (sized _) _ _)
    have yes := ((outside_made hF hρ).spec h l Q R J).after (v := .pair (num h) (num j)) (c' := .fst) (k := 1) rfl
    have no := ex_via (rd (r := fun (_ : Unit) u => u = num h) (y := ()) .fst 1 rfl) S fun u y e q => e ▸
      (added_made hL hρ).spec h _ y l (by rw [abs_le]; split_ifs <;> omega) (sized_le (by decide +kernel) q) Q R J
    rw [scoresBy, apply_ite sample]
    exact (Ex.ite (h := T) (h' := yes) (h'' := no)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.scoresCode (hN : NormalCode) (hF : FreeCode) : ScoresCode := scoresCode_of (leaningCode hN) hF

end Glaze.Game.Line.Tally
