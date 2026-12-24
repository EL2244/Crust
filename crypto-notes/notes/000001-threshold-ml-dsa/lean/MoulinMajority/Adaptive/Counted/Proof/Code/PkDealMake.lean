-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealMake`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealSize
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealView
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatPackSize
open Cost MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.PkDeal
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {t : Task G}

theorem pview_made : Made 143000 fun g => ∀ (G : Setup) E (t : Task G) u w, t.slots ≠ 0 → Has dims t u →
    Has (sides (many (seatOf t) 128)) (holders t) w → Ev E (pair u w) t pview g 1700000 := by
  apply Exists.intro; refine ⟨fun G E t u w e h h' => ?_, ?_⟩
  · have ok : Ok t := ⟨h.out.1.ok, h.out.2.1, e⟩
    have F := ok.facts
    have := fun v y => ev_bool (E := E) (v := v) y
    have g := fun (y : Bool) => (seek E (pair u w) (count t y)).as
      (r' := _root_.Cost.both (upto (2 ^ 21)) (upto (2 ^ 17))) fun _ q => ⟨⟨q.1.1, q.1.2.trans (by decide)⟩, q.2.1, by
        have := count_le F; cases y <;> omega⟩
    have p := fun (y : Bool) => ev_lower (E := E) (v := pair u w) (f := Packed.place t y) (n := 12) (N := 12)
      (ev_upto (by decide)) fun i _ => seekAs E _ (Packed.place t y i.a) (upto (2 ^ 22))
    have a0 : Ev E (pair u w) (deg t) (upto 63) _ _ := seek E _ (deg t)
    have a1 : Ev E (pair u w) (polysPerUnit t) (upto 128) _ _ := seek E _ (polysPerUnit t)
    have a2 : Ev E (pair u w) (attemptGroups t) (upto 16) _ _ := seek E _ (attemptGroups t)
    have a3 : Ev E (pair u w) (polysPerVector t) (upto 45056) _ _ := seek E _ (polysPerVector t)
    have a4 : Ev E (pair u w) (Packed.width t) (upto 128) _ _ := seekAs E _ (Packed.width t) (upto 128)
    have a5 : Ev E (pair u w) (mixing t) (upto 11264) _ _ := (Ev.wantCode (e := mixing t)).upto (mixing_le F)
    have a6 : Ev E (pair u w) (tied t) (upto 15048) _ _ := (Ev.wantCode (e := tied t)).upto (tied_le F)
    have a7 : Ev E (pair u w) (rest t) (sides (upto (2 ^ 18))) _ _ := ev_sides (f := rest t) (seekAs E _ (rest t false) (upto (2 ^ 18))) (seekAs E _ (rest t true) _)
    have a8 : Ev E (pair u w) (count t) (sides (_root_.Cost.both (upto (2 ^ 21)) (upto (2 ^ 17)))) _ _ := ev_sides (f := count t) (g false) (g true)
    have a9 : Ev E (pair u w) ((plan t).k1) (upto 2048) _ _ := seek E _ (plan t).k1
    have a10 : Ev E (pair u w) ((plan t).k2) (upto 2049) _ _ := seek E _ (plan t).k2
    have a11 : Ev E (pair u w) (Packed.place t) (sides (lower 12 (upto (2 ^ 22)))) _ _ := ev_sides (f := Packed.place t) (p false) (p true)
    have a12 : Ev E (pair u w) (start t) (lower 13 (upto (2 ^ 21))) _ _ := ev_lower (N := 13) (ev_upto (by decide)) fun i _ => seekAs E _ (start t i.a) (upto (2 ^ 21))
    have a13 : Ev E (pair u w) (zeroed t) (lower 12 (upto (2 ^ 20))) _ _ := ev_lower (N := 12) (ev_upto (by decide)) fun i _ => seekAs E _ (zeroed t i.a) (upto (2 ^ 20))
    have a14 : Ev E (pair u w) (coverDealings t) (upto (2 ^ 19)) _ _ := (Ev.wantCode (e := coverDealings t)).upto (N := 2 ^ 19) ((coverings_le F).trans (by decide))
    have a15 : Ev E (pair u w) (holders t) (sides (many (seatOf t) 128)) _ _ := ev_snd h'.out
    have a16 : Ev E (pair u w) (degree t) (sides (upto 63)) _ _ := ev_sides (f := degree t) (seek E _ (degree t false)) (seek E _ (degree t true))
    have a17 : Ev E (pair u w) (roots t) (upto (2 ^ 20)) _ _ := seekAs E _ (roots t) (upto (2 ^ 20))
    exact ((a0.two (a1.two (a2.two (a3.two (a4.two (a5.two (a6.two (a7.two (a8.two (a9.two (a10.two (a11.two (a12.two (a13.two (a14.two (a15.two (a16.two (a17.two evEnd)))))))))))))))))).as (r' := pview) (e' := t) (by
      rintro _ ⟨_, _, rfl, g0, _, _, rfl, g1, _, _, rfl, g2, _, _, rfl, g3, _, _, rfl, g4, _, _, rfl, g5, _, _, rfl, g6, _, _, rfl, g7, _, _, rfl, g8, _, _, rfl, g9, _, _, rfl, g10, _, _, rfl, g11, _, _, rfl, g12, _, _, rfl, g13, _, _, rfl, g14, _, _, rfl, g15, _, _, rfl, g16, _, _, rfl, g17, -⟩
      exact ⟨ok, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem pk0_made : Made 144000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctx0 x u → x.t.slots ≠ 0 → Ev E u x pk0 g 1710000 := by
  apply Exists.intro; refine ⟨fun G E x u h e => ?_, ?_⟩
  · have h0 := (Ev.wantCode (E := E) (v := u) (e := (x.t.f, x.t.slots, x.t.attempts, (x.t.parties.sort (· ≤ ·)).length))).as (r' := dims) (e' := x.t) fun _ q =>
      ⟨h.out.1.fair, h.out.1.ok, by rw [q.1, length_sort]⟩
    have h1 := ev_sides (f := holders x.t) (seek E u (x.t.parties.sort (· ≤ ·))) (seek E u (x.t.signers.sort (· ≤ ·)))
    have h2 := use2 h0 h1 fun _ _ p q => pview_made.spec G E x.t _ _ e ⟨p⟩ ⟨q⟩
    exact (((Ev.want (e := x.t) (r := view)).two ((seek E u x.i).two ((seek E u x.o).two (h2.two evEnd)))).as (r' := pk0) (by
      rintro _ ⟨_, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, -⟩; exact ⟨⟨p₁, p₂, p₃⟩, p₄⟩)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.PkDeal
