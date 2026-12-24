-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealStub`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealCover
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatTask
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
variable {x : Ctx G}

theorem entry_far {y : Bool} {j : Party G} (h : Ok x.t) (e : j ∉ holders x.t y) : entry x.t x.i x.o y j = 0 := by
  funext g
  have : j ∉ toldParties x.t y x.i g := fun l => e (List.mem_toFinset.1 (mem_of_mem_erase ((fixers h y x.i g).1 (List.mem_toFinset.2 l))))
  simp [entry, cut, this]
theorem entries_made : Made 23000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) N u₁ u₂, most y ≤ N → N ≤ 524287 → Has pk0 x u₁ →
    Has (_root_.Cost.sized 2) y u₂ → Ev E (pair u₁ u₂) (entry x.t x.i x.o y) entries g (128 * (42500001000 + N * 803200)) :=
  ⟨_, fun G E x y N u₁ u₂ e hN h _ => ((ev_bySeat ((seek E (pair u₁ u₂) (holders x.t y)).le (n := 100) (by decide +kernel)) fun z _ =>
    entry_made.spec G E x y z.a N u₁ u₂ z.w e hN h inferInstance ⟨z.ok⟩).mono (fun _ p => ⟨fun j => by
      have := p.2 j; split_ifs at this with e
      · exact this
      · rw [this, entry_far h.out.ok e]; exact Blank.out, p.1.trans (by norm_num)⟩) (by rw [show Nat.size 128 = 8 from rfl]; omega)),
    Sized.out.trans (by decide +kernel)⟩
theorem dealt_made : Made 47000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u →
    Ev E u (fun y => entry x.t x.i x.o y) (sides entries) g 48928267436032 :=
  ⟨_, fun G E x u h => (ev_sides (f := entry x.t x.i x.o)
    (use2 (ev_id h.out) (ev_bool false) fun _ _ p q => entries_made.spec G E x false 307706 _ _ le_rfl (by decide) ⟨p⟩ ⟨q⟩)
    (use2 (ev_id h.out) (ev_bool true) fun _ _ p q => entries_made.spec G E x true 60950 _ _ le_rfl (by decide) ⟨p⟩ ⟨q⟩)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem plain_made : Made 24100 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u →
    Ev E u (Packed.points x.t x.i x.o false) vals g 2273000000000 :=
  ⟨_, fun G E x u h => (use2 (ev_id h.out) (ev_bool false) fun _ _ p q => points_made.spec G E x false 307706 1230824 _ _ le_rfl (by decide)
    (count_le h.out.ok.facts).1 (by decide) ⟨p⟩ ⟨q⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem kept_made : Made 24100 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u →
    Ev E u (Packed.points x.t x.i x.o true) vals g 506806140928 :=
  ⟨_, fun G E x u h => (use2 (ev_id h.out) (ev_bool true) fun _ _ p q => points_made.spec G E x true 60950 243797 _ _ le_rfl (by decide)
    (count_le h.out.ok.facts).2.1 (by decide) ⟨p⟩ ⟨q⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem toldCovers_made : Made 65000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u →
    Ev E u (toldCovers x.t x.i x.o) vals g 7046000000000 :=
  ⟨_, fun G E x u h => ((tieParts_made.spec G E x u h).keep fun w p => (cover_made.spec G E x u w h ⟨p⟩).keep fun w' q =>
    toldOn_made.spec G E x u w w' h ⟨p⟩ ⟨q⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem covers_made : Made 55000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u →
    Ev E u (covers x.t x.i x.o) (lower (2 ^ 21) fp) g 7621000000000 :=
  ⟨_, fun G E x u h => (((tieParts_made.spec G E x u h).keep fun w p => cover_made.spec G E x u w h ⟨p⟩).keep fun w q =>
    coversOn_made.spec G E x u w h ⟨q⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem pk_made : Made 49000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u → Ev E u x pk g 2780000000000 :=
  ⟨_, fun G E x u h => (((Ev.want (e := x.t) (r := view)).two ((seek E u x.i).two ((seek E u x.o).two ((Ev.want (e := x.t) (r := pview)).two
    ((ev_sides (f := Packed.points x.t x.i x.o) (plain_made.spec G E x u h) (kept_made.spec G E x u h)).two evEnd))))).as (r' := pk) (by
      rintro _ ⟨_, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, _, _, rfl, p₅, -⟩
      exact ⟨⟨⟨p₁, p₂, p₃⟩, p₄⟩, p₅⟩)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem cx_made : Made 2100 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk x u →
    Ev E u (nonceMask x.t x.i x.o) (short (2 ^ 19)) g 1660000100 :=
  ⟨_, fun G E x u h => ((ev_part (.comp .snd (placeCode 4)) 11 h.out.2.2.1).keep fun w p =>
    cxOn_made.spec G E x u w ⟨h.out.1⟩ ⟨p⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.PkDeal
