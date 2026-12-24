-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.PkDealTie`.
import MoulinHelped.Adaptive.Counted.Proof.Code.PkDealPoly
import MoulinHelped.Adaptive.Counted.Proof.Code.PkDealSize
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgTies
open Cost Moulin MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.PkDeal
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {t : Task G} {x : Ctx G} {i : Party G}

scoped instance [h : Up E v s N c m] [l : Le N 63] [h' : Ev E v (if s = 0 then 0 else 128 + s) (_root_.Cost.sized b) c' m'] :
    Ev E v (slotAt s) (upto 191) c' m' := h'.upto (by have := h.ev.most; have := l.out; split_ifs <;> omega)
theorem ev_naught : Ev E v 0 (upto N) (.num 0) 1 := ⟨_, 1, rfl, ⟨rfl, Nat.zero_le _⟩, le_rfl⟩
def slots (x : Ctx G) (s : ℕ) : Vals := below (mixing x.t) (Packed.poly x.t x.i x.o false (slotAt s))
theorem slots_made : Made 15000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u →
    Ev E u (slots x) (lower 64 (table twin)) g 3280000000000 :=
  ⟨_, fun G E x u h => (ev_lower (n := 64) (N := 64) (ev_upto (by decide)) fun i l =>
    have : Has (upto 63) i.a i.w := ⟨i.ok.1, by omega⟩
    ev_polyCut (N := 11264) (by decide) (seek E (pair u i.w) x) (ev_bool false) Ev.want Ev.want).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def unitOn (a : ℕ) (S : ℕ → Vals) (e p : ℕ) : Fp := (S (p / a) (a * e + p % a)).1
theorem units_made : Made 500 fun g => ∀ E (a : ℕ) S u w, 5 ≤ a → Has (upto 128) a u → Has (lower 64 (table twin)) S w →
    Ev E (pair u w) (unitOn a S) (lower 88 (lower 320 fp)) g 13000000 :=
  ⟨_, fun E a S u w e _ _ => (ev_lower (n := 88) (N := 88) (ev_upto (by decide)) fun i _ => ev_lower (n := 320) (N := 320) (ev_upto (by decide)) fun p l =>
    have := ev_at (E := E) (v := pair (pair (pair u w) i.w) p.w) (seek _ _ S) (Ev.wantCode (e := p.a / a))
      (by have := Nat.div_le_div_left (a := p.a) e (by decide); omega)
    seekAs _ _ (S (p.a / a) (a * i.a + p.a % a)).1 fp).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def tieParts (x : Ctx G) : (ℕ → ℕ → Fp) × Vals :=
  (unitOn (polysPerUnit x.t) (slots x), below (x.t.slots * tied x.t) (Packed.poly x.t x.i x.o true 0))
abbrev tieRep : _root_.Cost.Rep ((ℕ → ℕ → Fp) × Vals) := _root_.Cost.both (lower 88 (lower 320 fp)) (table twin)
theorem tieParts_made : Made 31000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk0 x u → Ev E u (tieParts x) tieRep g 3360000000000 :=
  ⟨_, fun G E x u h => (ev_pair (use2 (seek E u (polysPerUnit x.t)) (slots_made.spec G E x u h) fun _ _ p q =>
      units_made.spec E _ _ _ _ h.out.ok.facts.c_pos ⟨p⟩ ⟨q⟩)
    (ev_polyCut (N := 42667) (by decide) (seek E u x) (ev_bool true) ev_naught
      ((Ev.wantCode (e := x.t.slots * tied x.t)).upto (slots_tied h.out.ok.facts)))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def tieOn (t : Task G) (z : (ℕ → ℕ → Fp) × Vals) (g s : ℕ) : Fp :=
  if g < mixing t then unmix (z.1 (g / polysPerUnit t)) (polysPerUnit t * s + g % polysPerUnit t)
  else if g < mixing t + tied t then (z.2 (t.slots * (g - mixing t) + s)).1 else 0
theorem unit_lt (F : Facts t) {g : ℕ} (l : g < mixing t) : g / polysPerUnit t < ceilDiv (11 * t.attempts) (Packed.width t) ∧ g / polysPerUnit t < 88 := by
  have := Nat.div_lt_of_lt_mul (show g < polysPerUnit t * ceilDiv _ _ from l)
  have := per_four (a := 11 * t.attempts) (width_four F); have := F.K32; omega
theorem tie_eq (h : Ok x.t) (g : ℕ) (l : s < x.t.slots) : tie x.t x.i x.o g s = tieOn x.t (tieParts x) g s := by
  have F := h.facts
  unfold tie tieOn; split_ifs with e e'
  · congr 1; funext p
    have h1 := Nat.div_add_mod g (polysPerUnit x.t)
    have h2 := Nat.mod_lt p (show 0 < polysPerUnit x.t by have := F.c_pos; omega)
    have h3 := Nat.mul_le_mul_left (polysPerUnit x.t) (Nat.succ_le_of_lt (unit_lt F e).1)
    rw [Nat.mul_succ] at h3
    simp only [tieParts, unitOn, slots, below]
    rw [if_pos (by unfold mixing; omega), show g - g % polysPerUnit x.t = polysPerUnit x.t * (g / polysPerUnit x.t) by omega]
  · have := Nat.mul_le_mul_left x.t.slots (show g - mixing x.t + 1 ≤ tied x.t by omega)
    simp only [tieParts, below]; rw [if_pos (by rw [Nat.mul_succ] at this; omega)]
  · rfl
theorem tieOn_made : Made 3500 fun g => ∀ (G : Setup) E (x : Ctx G) z (n s : ℕ) u₁ u₂ u₃ u₄, s < x.t.slots → Has pk0 x u₁ → Has tieRep z u₂ →
    Has dealing n u₃ → Has (upto 63) s u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (tieOn x.t z n s) fp g 2601000 := by
  apply Exists.intro; refine ⟨fun G E x z n s u₁ u₂ u₃ u₄ l h _ _ _ => ?_, ?_⟩
  · have F := h.out.ok.facts
    have h1 := Nat.mod_lt n (show 0 < polysPerUnit x.t by have := F.c_pos; omega)
    have h2 := Nat.mul_le_mul_left (polysPerUnit x.t) (Nat.succ_le_of_lt l)
    have h3 := F.c_k; have h4 := F.k63
    refine' Ev.le ((Ev.want (e := n < mixing x.t) (r := _root_.Cost.sized 2)).branch (fun _ => test_zero) (fun e => ?a) fun e => ?b) ?c
    case a =>
      rw [tieOn, if_pos e]
      exact call2 (f := unmix) (unmixP_made.spec E) (ev_at (seek _ _ z.1) (Ev.wantCode (e := n / polysPerUnit x.t)) (unit_lt F e).2)
        ((Ev.wantCode (e := polysPerUnit x.t * s + n % polysPerUnit x.t)).upto (N := 319) (by rw [Nat.mul_succ] at h2; omega))
    case b => rw [tieOn, if_neg e]; exact seekAs _ _ _ _
    case c => decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ties_made : Made 4000 fun g => ∀ (G : Setup) E (x : Ctx G) u w, Has pk0 x u → Has tieRep (tieParts x) w →
    Ev E (pair u w) (fun g => tie x.t x.i x.o g 0) (table fp) g 68500000000 :=
  ⟨_, fun G E x u w h h' =>
    have F := h.out.ok.facts
    have k0 : 0 < x.t.slots := by have := F.k2; omega
    (ev_table (N := 26312) ((Ev.wantCode (e := mixing x.t + tied x.t)).upto (Nat.add_le_add (mixing_le F) (tied_le F)))
      (fun i _ => (use4 (seek E (pair (pair u w) i.w) x) (ev_part (.comp .snd .fst) 3 h'.out) (seekAs _ _ i.a dealing)
        ev_naught fun _ _ _ _ p₁ p₂ p₃ p₄ =>
          tieOn_made.spec G E x _ i.a 0 _ _ _ _ k0 ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩).as fun _ q => by rw [tie_eq h.out.ok _ k0]; exact q)
      fun i l => by rw [tie, if_neg (by omega), if_neg (by omega)]; exact Blank.out).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.PkDeal
