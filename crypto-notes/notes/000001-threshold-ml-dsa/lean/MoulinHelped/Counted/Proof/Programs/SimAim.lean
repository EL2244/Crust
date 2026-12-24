import Moulin.Counted.PhiKept
import MoulinHelped.Counted.Proof.Programs.AlgKeep
import MoulinHelped.Counted.Proof.Programs.SeatTask
import MoulinHelped.Counted.Proof.Programs.SimCall
import MoulinHelped.Counted.Proof.Programs.SimDith
open Cost Moulin Moulin.Proof MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
open MoulinMajority.IdealSigner (Call)
variable {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}
abbrev Fresh := Fin 3 → Fin 5912 → Twin
abbrev fresh : _root_.Cost.Rep Fresh := table (table twin)
abbrev aims : _root_.Cost.Rep (OutputShares × Vals) := _root_.Cost.both keep vals

def onlyIn (l l' : List ℕ) (u : Vals) : Vals := only (fun e => (e ∈ l, e ∈ l')) u
abbrev marksOf : _root_.Cost.Rep (List ℕ) := many (sized 4) 4
theorem onlyIn_made : Made (2 ^ 9) fun g => ∀ E (z : Held (_root_.Cost.both marksOf (_root_.Cost.both marksOf cellsT))),
    Ev E z.w (onlyIn z.a.1 z.a.2.1 z.a.2.2) (short 128) g (5 * 2 ^ 15) :=
  ⟨_, fun E z => by
    have e : onlyIn z.a.1 z.a.2.1 z.a.2.2 = fun i => (if i < 64 ∧ i / 8 ∈ z.a.1 then (z.a.2.2 i).1 else 0,
        if i < 128 ∧ i / 16 ∈ z.a.2.1 then (z.a.2.2 i).2 else 0) := by
      funext i; simp only [onlyIn, only, cut, ite_and]; congr
    rw [e]
    exact (ev_short (ev_upto (N := 128) (by decide)) (by decide) (fun i _ => Programs.ev_twin inferInstance) fun i l => by
      rw [if_neg (by omega), if_neg (by omega)]; rfl).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_onlyIn {l l' : List ℕ} {u : Vals} {r c'' m''} (h : Ev E v l marksOf c m) (h' : Ev E v l' marksOf c' m') (h'' : Ev E v u r c'' m'')
    [p : _root_.Cost.Sub r cellsT] : Ev E v (onlyIn l l' u) (short 128) (.comp onlyIn_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 5 * 2 ^ 15 + 1) :=
  (ev_pair h (ev_pair h' (h''.as (p.out _)))).comp fun w p => onlyIn_made.spec E ⟨_, w, p⟩
theorem ev_marks (l : List ℕ) (e : l.length ≤ 4 ∧ (∀ x ∈ l, (code x).size ≤ 4) ∧ (code l).size ≤ 30) : Ev E v l marksOf (quote (code l)) 30 :=
  ⟨_, _, run_quote E v _, (many_code fun x g => ⟨rfl, e.2.1 x g⟩).le e.1, e.2.2⟩
def tested (u : Vals) : Vals := onlyIn [2, 5, 6, 7] [2, 5, 6, 7] u
theorem tested_made : Made (2 ^ 10) fun g => ∀ E (z : Held cellsT), Ev E z.w (tested z.a) (short 128) g (2 ^ 18) :=
  have : Sized (quote (code [2, 5, 6, 7])) 30 := ⟨(size_quote _).trans_le (by decide +kernel)⟩
  ⟨_, fun E z => (ev_onlyIn (ev_marks _ (by decide +kernel)) (ev_marks _ (by decide +kernel)) (ev_id z.ok)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {u : Vals} {r} [h : Ev E v u r c m] [_root_.Cost.Sub r cellsT] : Ev E v (tested u) (short 128) (.comp tested_made.code c) (m + 2 ^ 18 + 1) :=
  call1 (tested_made.spec E) h

def madeAim (u : Fresh) (ω : Omega) (y : (Bool × Bool) × Vec 6 Fp) : OutputShares := fun
  | .testBits => ofP (nth ![y.1.1.toNat, y.1.2.toNat]) | .seedCoin => ofP (nth ω) | .quotient => ofP ((q : Fp)⁻¹ • nth y.2)
  | .tieMask => cut (21, 1301) (nth (u 0)) | .macKeys => cat (16, 32) 0 (cut (2952, 1296) (nth (u 1)))
  | .tagTest => tested (nth (u 2)) | _ => 0
def madeOwn (D : Vec 5 ℤ) (Xi : Fin 21 → ℤ) : Vals := fun k => (if k < 1280 then -nth D k else nth Xi (k - 1280) : ℤ)
def makeAim (x : Proof.Class) (rid : Dig) (u : Fresh) : OverIdeal (OutputShares × Vals) := do
  let of := (← call (Call.key x)).getD 0
  let D := (← under of (.mask 0 rid)).getD 0; let ω := (← under of (.seed 0)).getD 0
  let Xi := (← under of (.sums 0)).getD 0; let y := (← under of .publish).getD ((false, false), 0)
  pure (madeAim u ω y, madeOwn D Xi)
def qInv : Fp := (q : Fp)⁻¹
instance : Ev E v qInv fp (.num qInv.val) 45 := ⟨_, _, rfl, ⟨rfl, size_fp _⟩, size_fp _⟩
instance (priority := 1100) : Sized (.num qInv.val) 45 := ⟨size_fp _⟩
theorem madeAim_eq (u ω y) : madeAim u ω y = Function.update (Function.update (Function.update (Function.update (Function.update
    (Pi.single .testBits (ofP fun i => if i = 0 then y.1.1.toNat else if i = 1 then y.1.2.toNat else 0)) .seedCoin (ofP (nth ω))) .quotient
    (ofP (qInv • nth y.2))) .tieMask (cut (21, 1301) (nth (u 0)))) .macKeys
    (cat (16, 32) 0 (cut (2952, 1296) (nth (u 1))))) .tagTest (tested (nth (u 2))) := by
  funext x; cases x <;> simp [madeAim, qInv]
  congr 1; funext i; rcases i with _ | _ | i <;> simp [nth]
theorem madeAim_made : Made (2 ^ 14 + 2 ^ 13) fun g => ∀ E (z : Held (_root_.Cost.both fresh (_root_.Cost.both (table fp) (_root_.Cost.both (_root_.Cost.both (sized 2) (sized 2)) (table fp))))),
    Ev E z.w (madeAim z.a.1 z.a.2.1 z.a.2.2) keep g (2 ^ 26) :=
  ⟨_, fun E z => by
    have B : Ev E z.w (ofP fun i => if i = 0 then z.a.2.2.1.1.toNat else if i = 1 then z.a.2.2.1.2.toNat else 0) vals _ _ :=
      ev_vals (ev_upto (N := 2) (by decide)) (by decide) (fun i _ => Programs.ev_twin inferInstance) fun i e => by
        simp [ofP, show i ≠ 0 by omega, show i ≠ 1 by omega]
    rw [madeAim_eq]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def casts (o : Option (Fin n → ℤ)) : Vals := fun k => ((nth (o.getD 0) k : ℤ) : Twin)
theorem ev_castsOr {o : Option (Fin n → ℤ)} (h : Ev E v o (maybe (table (sized 70))) c m) (e : n ≤ 2 ^ 12) : Ev E v (casts o) vals
    (onSome c (.num 0) (.comp (tabCode (.num n) (.comp cast_made.code (.op .get))) .snd)) (m + max 1 (2 ^ 27 + 1 + 1) + 11) :=
  Ev.caseOption casts h ⟨_, _, rfl, by rw [show casts none = 0 by funext k; simp [casts, nth]]; exact Blank.out, le_rfl⟩
    fun z => evAfter (ev_casts z.ok e) rfl
theorem madeOwn_made : Made (2 ^ 12) fun g => ∀ E
    (z : Held (_root_.Cost.both (maybe (table (sized 70) : _root_.Cost.Rep (Vec 5 ℤ))) (maybe (table (sized 70) : _root_.Cost.Rep (Fin 21 → ℤ))))),
    Ev E z.w (madeOwn (z.a.1.getD 0) (z.a.2.getD 0)) vals g (2 ^ 36) :=
  ⟨_, fun E z => by
    have e : madeOwn (z.a.1.getD 0) (z.a.2.getD 0) = cat (1280, 1280) (-casts z.a.1) (cut (21, 21) (casts z.a.2)) := by
      funext k; by_cases h : k < 1280 <;> by_cases h' : k - 1280 < 21 <;> simp [madeOwn, casts, cat, cut, nth, h, h'] <;> rfl
    have A := ev_castsOr (inferInstance : Ev E z.w z.a.1 _ _ _) (by decide)
    have B := ev_castsOr (inferInstance : Ev E z.w z.a.2 _ _ _) (by decide)
    rw [e]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_orZero {o : Option α} {x : α} {r : _root_.Cost.Rep α} (h : Ev E v o (maybe r) c m) (e : r x (num 0)) :
    Ev E v (o.getD x) r (onSome c (.num 0) .snd) (m + max 1 1 + 11) :=
  Ev.caseOption (·.getD x) h ⟨_, _, rfl, e, le_rfl⟩ fun z => ev_snd z.ok
theorem ev_madeAim {u ω y} (h : Ev E v (u, ω, y) (_root_.Cost.both fresh (_root_.Cost.both (table fp) (_root_.Cost.both (_root_.Cost.both (sized 2) (sized 2)) (table fp)))) c m) :
    Ev E v (madeAim u ω y) keep (.comp madeAim_made.code c) (m + 2 ^ 26 + 1) := h.comp fun w p => madeAim_made.spec E ⟨_, w, p⟩
theorem ev_madeOwn {D Xi} (h : Ev E v (D, Xi) (_root_.Cost.both (maybe (table (sized 70))) (maybe (table (sized 70)))) c m) :
    Ev E v (madeOwn (D.getD 0) (Xi.getD 0)) vals (.comp madeOwn_made.code c) (m + 2 ^ 36 + 1) :=
  h.comp fun w p => madeOwn_made.spec E ⟨_, w, p⟩
theorem makeAim_made : Made (2 ^ 15 + 2 ^ 13) fun g => ∀ E β φ δ (z : Held (_root_.Cost.both (sized 2 : _root_.Cost.Rep Proof.Class) (_root_.Cost.both (sized 514 : _root_.Cost.Rep Dig) fresh))),
    _root_.Cost.Ex E δ (boxPort β φ) z.w (makeAim z.a.1 z.a.2.1 z.a.2.2) aims g (2 ^ 37 + 5 * φ.move) := by
  apply Exists.intro; refine ⟨fun E β φ δ z => ?_, ?_⟩
  · have O {v c m} {o : Option ℕ} (h : Ev E v o (maybe cnt) c m) := (ev_orZero (x := 0) h ⟨rfl, by decide⟩).as
      (r' := sized (2 ^ 16)) fun _ => sized_le (by decide)
    simp only [makeAim]
    refine Ex.mono (Ex.next (ex_key (x := z.a.1) inferInstance) fun x => Ex.next (r := maybe (table (sized 70)))
      (ex_under (O inferInstance) (ev_move1 (rid := z.a.2.1) inferInstance)) fun D => Ex.next (r := maybe (table fp))
      (ex_under (O inferInstance) ev_omega) fun ω => Ex.next (r := maybe (table (sized 70))) (ex_under (O inferInstance) ev_move2) fun Xi =>
      Ex.next (r := maybe (_root_.Cost.both (_root_.Cost.both (sized 2) (sized 2)) (table fp))) (k := fun y => pure (madeAim z.a.2.2 (ω.a.getD 0)
        (y.getD ((false, false), 0)), madeOwn (D.a.getD 0) (Xi.a.getD 0))) (ex_under (O inferInstance) ev_opens) fun y => Ex.pure (h := ev_pair
        (ev_madeAim (ev_pair (x := z.a.2.2) inferInstance (ev_pair
          (ev_orZero (o := ω.a) (x := 0) inferInstance Blank.out) (ev_orZero (o := y.a) (x := ((false, false), 0)) inferInstance
            ⟨⟨⟨rfl, by decide⟩, rfl, by decide⟩, Blank.out (r := table fp) (x := (0 : Vec 6 Fp))⟩))))
        (ev_madeOwn (ev_pair (x := D.a) (y := Xi.a) inferInstance inferInstance))))
      (fun _ _ => id) ?_
    omega
  · exact Sized.out.trans (by decide +kernel)

def handKeep (x : Vals) : OutputShares := fun | .keyMask => cat (5912, 2608) x (tested (skip (5912, 2608) x)) | _ => 0
def handAim (D : Prop) (y : Vals) (u : Fresh) : OutputShares := handKeep (if D then y else cat (5912, 2608) (nth (u 0)) (nth (u 2)))
theorem handKeep_made : Made (2 ^ 12) fun g => ∀ E (z : Held vals), Ev E z.w (handKeep z.a) keep g (2 ^ 32) :=
  ⟨_, fun E z => by
    have e : handKeep z.a = Pi.single .keyMask (cat (5912, 2608) z.a (tested (skip (5912, 2608) z.a))) := by
      funext x; cases x <;> simp [handKeep]
    rw [e]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem handAim_made : Made (2 ^ 13) fun g => ∀ E (z : Held (_root_.Cost.both (sized 2 : _root_.Cost.Rep Prop) (_root_.Cost.both vals fresh))),
    Ev E z.w (handAim z.a.1 z.a.2.1 z.a.2.2) keep g (2 ^ 33) :=
  ⟨_, fun E z => (call1 (f := handKeep) (handKeep_made.spec E) (Ev.want (r := vals))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs.Simulator
