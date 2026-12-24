-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SeatHands`.
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatPackSize
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatTab
import MoulinMajority.Counted.Proof.Programs.AlgShort
open Cost MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G}

def filled (e e' : ℕ) (x y : Vals) : Vals := fun i => if e ≤ i ∧ i < e' then y (i - e) else x i
theorem filled_made : Made 1024 fun c => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both (upto 3448760) (upto 3448760)) (_root_.Cost.both vals vals))),
    Ev E z.w (filled z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) vals c (370 * 2 ^ 22 + 64) :=
  ⟨_, fun E z => (ev_vals (N := long) (ev_upto (by decide)) le_rfl (fun i _ => by unfold filled; exact Ev.want) fun i e => by
    have := z.ok.1.2.2
    rw [filled, if_neg (by unfold long at e; omega)]; exact z.ok.2.1.2 i e).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev handedAt (t : Task G) : _root_.Cost.Rep (Bool → Party G → Vals) := sides (fits (2 ^ 39) (atSeats t vals))
theorem handed_of_cells {f : Party G → Vals} (h : cells (seats t) (2 ^ 30) vals f w) (e : (seats t).length ≤ 256) :
    fits (2 ^ 39) (atSeats t vals) f w := ⟨h.atSeats, by have := h.size e (by omega); omega⟩
theorem fillSide_made : Made 2048 fun c => ∀ (G : Setup) [Fair G] E (t : Task G) (e : ℕ × ℕ) x y ws we wx wy, many seat 128 (seats t) ws →
    _root_.Cost.both (upto 3448760) (upto 3448760) e we → atSeats t vals x wx → mostly vals y wy →
    Ev E (pair (pair ws we) (pair wx wy)) (fun j => filled e.1 e.2 (x j) (y j)) (fits (2 ^ 39) (atSeats t vals)) c (371 * 2 ^ 29) :=
  ⟨_, fun G _ E t e x y ws we wx wy h₀ h₁ h₂ h₃ => by
    have : Has _ (seats t) ws := ⟨h₀⟩; have : Has _ e we := ⟨h₁⟩
    have X u : Ev E (pair (pair (pair ws we) (pair wx wy)) u) x (atSeats t vals) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, h₂, le_rfl⟩
    have Y u : Ev E (pair (pair (pair ws we) (pair wx wy)) u) y (mostly vals) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, h₃, le_rfl⟩
    have S u : Source (pair (pair (pair ws we) (pair wx wy)) u) y := ⟨⟩
    refine ((evCells (s := 2 ^ 30) (r := vals) (f := fun j => filled e.1 e.2 (x j) (y j)) ((Ev.want (e := seats t) (r := many seat 128)).among (t := t) fun _ => id) fun j _ =>
      call1 (f := fun z : (ℕ × ℕ) × Vals × Vals => filled z.1.1 z.1.2 z.2.1 z.2.2) (filled_made.spec E)
        ((Ev.want (e := e) (r := _root_.Cost.both (upto 3448760) (upto 3448760))).two ((Ev.atParty (X _) (ev_snd j.ok.1) j.ok.2).two (inferInstance : Ev E _ (y j.a) vals _ _)) |>.as
          (e' := (e, x j.a, y j.a)) (r' := _root_.Cost.both _ (_root_.Cost.both vals vals)) (by rintro _ ⟨_, _, rfl, p, _, _, rfl, p', p''⟩; exact ⟨p, p', p''⟩))).as fun _ q => handed_of_cells q (h₀.1.trans (by decide))).le ?_
    decide +kernel, Sized.out.trans (by decide +kernel)⟩
theorem copySide_made : Made 1024 fun c => ∀ (G : Setup) [Fair G] E (t : Task G) y ws wy, many seat 256 (seats t) ws → mostly vals y wy →
    Ev E (pair ws wy) y (fits (2 ^ 39) (atSeats t vals)) c 300000 :=
  ⟨_, fun G _ E t y ws wy h₀ h₁ => by
    have : Has _ (seats t) ws := ⟨h₀⟩; have : Has _ y wy := ⟨h₁⟩
    refine ((evCells (s := 2 ^ 30) (r := vals) (f := y) ((Ev.want (e := seats t) (r := many seat 256)).among (t := t) fun _ => id) fun j _ =>
      (inferInstance : Ev E _ (y j.a) vals _ _)).as fun _ q => handed_of_cells q h₀.1).le ?_
    decide +kernel, Sized.out.trans (by decide +kernel)⟩
variable (G) in
theorem hands_made : Made (2 ^ 18) fun c => ∀ (k : Kit G) E β π [Lends E G k β π] (t : Task G) (n : ℕ) x y wt wn wx wy, task t wt →
    upto 128 n wn → handedAt t x wx → sides (mostly vals) y wy →
    Ev E (pair (pair wt wn) (pair wx wy)) (t.receives n x y) (handedAt t) c (371 * 2 ^ 30 + 2 ^ 20 + 4 * π) :=
  ⟨_, fun k E β π _ t n x y wt wn wx wy h₀ h₁ h₂ h₃ => by
    have : Has _ t wt := ⟨h₀⟩; have : Has _ n wn := ⟨h₁⟩
    refine' (((Ev.want (e := seats t) (r := many seat 256)).two (Dimmed.ev (t := t))).keep fun u ⟨u₁, u₂, q₀, q⟩ => ?a).le ?b
    case a =>
      subst q₀
      have A : Ev E (pair (pair (pair wt wn) (pair wx wy)) (pair u₁ u₂)) (seats t) (many seat 256) (.comp .fst .snd) 3 := ⟨_, _, rfl, q.1, le_rfl⟩
      have D : Ev E (pair (pair (pair wt wn) (pair wx wy)) (pair u₁ u₂)) t dims (.comp .snd .snd) 3 := ⟨_, _, rfl, q.2, le_rfl⟩
      have X : Ev E (pair (pair (pair wt wn) (pair wx wy)) (pair u₁ u₂)) x (handedAt t) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, h₂, le_rfl⟩
      have X₀ : Ev E _ (x false) (atSeats t vals) (.comp .fst _) (5 + 1 + 1) := X.comp fun _ u => ⟨_, _, rfl, u.1.1, le_rfl⟩
      have X₁ : Ev E _ (x true) (atSeats t vals) (.comp .snd _) (5 + 1 + 1) := X.comp fun _ u => ⟨_, _, rfl, u.2.1.1, le_rfl⟩
      have Y₀ : Ev E (pair (pair (pair wt wn) (pair wx wy)) (pair u₁ u₂)) (y false) (mostly vals) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 :=
        ⟨_, _, rfl, h₃.1, le_rfl⟩
      have Y₁ : Ev E (pair (pair (pair wt wn) (pair wx wy)) (pair u₁ u₂)) (y true) (mostly vals) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 :=
        ⟨_, _, rfl, h₃.2.1, le_rfl⟩
      refine' (Ev.want (e := t.slots = 0) (r := sized 2)).branch (fun _ => test_zero) (fun e => ?c) fun e => ?d
      case c =>
        rw [Task.receives, if_pos e]
        refine' (Ev.want (e := n = 1) (r := sized 2)).branch (fun _ => test_zero) (fun g => ?e) fun g => ?f
        case e =>
          rw [if_pos g]
          exact Ev.sides ((A.two Y₀).comp fun _ ⟨_, _, g, p, p'⟩ => g ▸ copySide_made.spec G E t _ _ _ p p')
            ((A.two Y₁).comp fun _ ⟨_, _, g, p, p'⟩ => g ▸ copySide_made.spec G E t _ _ _ p p')
        case f => rw [if_neg g]; exact X
      case d =>
        rw [Task.receives, if_neg e]
        have A' := A.fewer (b := 128) (by have := card_old h₀.2.1; simpa [seats, Task.partyList, Task.receiverList, new_of_packed e] using this)
        exact Ev.sides (((A'.two (Ev.want (e := (Packed.place t false (n + 1), Packed.place t false (n + 2))) (r := _root_.Cost.both (upto _) (upto _)))).two
            (X₀.two Y₀)).comp
            fun _ ⟨_, _, g, ⟨_, _, g', p₀, p₁⟩, _, _, g'', p₂, p₃⟩ => g ▸ g' ▸ g'' ▸ fillSide_made.spec G E t _ _ _ _ _ _ _ p₀ p₁ p₂ p₃)
          (((A'.two (Ev.want (e := (Packed.place t true (n + 1), Packed.place t true (n + 2))) (r := _root_.Cost.both (upto _) (upto _)))).two
            (X₁.two Y₁)).comp
            fun _ ⟨_, _, g, ⟨_, _, g', p₀, p₁⟩, _, _, g'', p₂, p₃⟩ => g ▸ g' ▸ g'' ▸ fillSide_made.spec G E t _ _ _ _ _ _ _ p₀ p₁ p₂ p₃)
    case b => exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
