-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineCheck`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineParts
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineSent
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineStep
import MoulinMajority.Counted.Proof.Programs.AlgAll
open Cost MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal MoulinMajority.Run MoulinMajority.Adaptive.Run
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G}

section
variable (t : Task G) (i : Party G) (r₀ : Kp × Kq) (σ : Kp) (C C' : PartyState G → Pairing)
def Product (p w : ℕ → Vals) : Prop := ∑ s ∈ range t.slots, σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 *
  quad (curve (deg t) p (slotAt s)) 8) + quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16
def tested (l : Party G → Vals) (p : ℕ → Vals) : PreCommit G Unit :=
  (fitted t.signers t.f fun j => skip (24, 0) (l j)).bind fun w => require (Product t σ p w)
def sixth (e : PartyState G → Vals) : PreCommit G Unit := (listing i t.parties (echo t i) e).bind fun l =>
  (fitted t.parties (deg t) fun j => cut (24, 0) (l j)).bind (tested t σ l)
abbrev mask2 (o : PartyState G) (e : ℕ) : Kp := elt t i o true (32 + 8 * e)
abbrev mask4 (o : PartyState G) (e : ℕ) : Kp := elt t i o true (16 * (plan t).k1 + 32 + 8 * e)
def entered (τ : Sums) (r : Kp) (o : PartyState G) : Vals :=
  gate t i o r₀ ((plan t).fourth.folded (C o) 0 0 r) ((plan t).fourth.folded (C' o) (mask4 t i o) τ r)
def fifth (τ : Sums) : PreCommit G Unit := (openCoin t i fun o => narrow (elt t i o true 24, 0)).bind fun y =>
  (require (∀ e ∈ Icc 1 (plan t).k2, y.1 ≠ (e : Kp))).bind fun _ => sixth t i σ (entered t i r₀ C C' τ y.1)
def fourth : PreCommit G Unit := (Packed.foldRound t i 15 (plan t).fourth σ C C' (mask4 t i)).bind (fifth t i r₀ σ C C')
def plainThird (r : Kp) (o : PartyState G) : Pairing := ((plan t).second.folded (C o) 0 0 r).cons (elt t i o false 0) (elt t i o false 8)
def keptThird (τ : Sums) (r : Kp) (o : PartyState G) : Pairing := ((plan t).second.folded (C' o) (mask2 t i o) τ r).cons
  (elt t i o true (16 * (plan t).k1 + 16)) (elt t i o true (16 * (plan t).k1 + 24))
def third (τ : Sums) : PreCommit G Unit := (openCoin t i fun o => narrow (elt t i o true 16, 0)).bind fun y =>
  fourth t i r₀ σ (plainThird t i C y.1) (keptThird t i C' τ y.1)
def second : PreCommit G Unit := (Packed.foldRound t i 13 (plan t).second σ C C' (mask2 t i)).bind (third t i r₀ σ C C')
def firstEntry (o : PartyState G) : Vals := cat (8, 0) (narrow (elt t i o true 0, 0))
  (narrow (elt t i o true 8, (wide (skip (0, 2816 * t.candidates + 16) (Packed.points t i o true))).2))
def weighing (l : List SlotRelation) (l' : List OpenedRelation) (c : ℕ → Vals) : PreCommit G Unit :=
  (require (quad (c 0) 8 ≠ 0)).bind fun _ => second t i (wide (c 0)) (quad (c 0) 8)
    (fun o => packedPart t (eval t i o) (G.point i) (wide (c 0)).1 (quad (c 0) 8) l)
    fun o => plainPart t (eval t i o) (wide (c 0)).1 (quad (c 0) 8) l l'
theorem check_eq (l : List SlotRelation) (l' : List OpenedRelation) : check t i l l' = (listing i t.dealers.toFinset ∅ (firstEntry t i)).bind fun z =>
    (fitted t.dealers.toFinset t.f z).bind (weighing t i l l') := rfl
end
theorem product_made : Made 14000 fun g => ∀ (G : Setup) E (x : Ctx G) (σ : Kp) (p w : ℕ → Vals) u₁ u₂ u₃ u₄, Has pk x u₁ → Has four σ u₂ →
    lower (deg x.t + 1) (short 24) p u₃ → Has (lower 1 vals) w u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (Product x.t σ p w) (_root_.Cost.sized 2) g (2 ^ 32) := by
  apply Exists.intro; refine ⟨fun G E x σ p w u₁ u₂ u₃ u₄ _ _ h _ => ?_, ?_⟩
  · let V := pair (pair (pair u₁ u₂) u₃) u₄
    have h1 := fun s : Held (upto 63) => use4 (ev_upto (E := E) (v := pair V s.w) (N := 24) (by decide)) (seek E _ (deg x.t))
      (ev_at' (p := lower (deg x.t + 1) (short 24)) (.comp .snd (.comp .fst .fst)) 5 h) (seekAs E _ (slotAt s.a) (_root_.Cost.sized 32))
      fun _ _ _ _ p₁ p₂ p₃ p₄ => curveAt_made.spec E 24 _ p _ _ _ _ _ (by decide) p₁ p₂ p₃ p₄
    have : Ev E V (∑ s ∈ range x.t.slots, σ ^ (s + 1) * (quad (curve (deg x.t) p (slotAt s)) 0 *
        quad (curve (deg x.t) p (slotAt s)) 8)) four _ _ := ev_sum (r := four) (seek E V x.t.slots) fun s _ =>
      hold (fun z : Vals => σ ^ (s.a + 1) * (quad z 0 * quad z 8)) (h1 s) fun _ => Ev.want
    unfold Product
    exact (seekAs E V _ (_root_.Cost.sized 2)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem sixth_made : Made 45000 fun g => ∀ (G : Setup) E β (x : Ctx G) (σ : Kp) (e : PartyState G → Vals) u₁ u₂ u₃, Has pk x u₁ → Has four σ u₂ →
    Has vals (e x.o) u₃ → PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) (sixth x.t x.i σ e) any g (51 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β x σ e u₁ u₂ u₃ p _ _ => ?_, ?_⟩
  · have := p.out.1.1.1.fair
    have F := p.out.ok.facts
    have ok := p.out.ok.task
    let V := pair (pair u₁ u₂) u₃
    have g := ev_echo ((seekAs E V x ctx0).comp fun u p => echo_made.spec G E x u ⟨p⟩)
    have h1 := Plays.listing (β := β) (get := fun (x : Empty) (_ : Empty) => (x.elim : Unit)) (t := x.t) (o := x.o) (rQ := never) (rA := never)
      (x := e) (seekAs E V (x.i ∈ x.t.parties) (_root_.Cost.sized 2)) (fun _ => seek E _ (e x.o)) g.1 g.2 ev_other
    have h2 := fun z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals)) =>
      (Plays.fitted (ev_fitShort (N := 24) (.sort x.t.parties) (((Fair.ok (G := G)).2 _).1.injOn.mono (coe_subset.2 ok.1)) (fun a _ => point_le a)
        (by have := F.old; omega) (by decide) (ev_pair (seekAs E (pair V z.w) ((x.t.parties.sort (· ≤ ·)).map fun a =>
          ((a, G.point a), cut (24, 0) (z.a a))) (many (_root_.Cost.both node (short 24)) 128)) (seek E _ (deg x.t)))) :
        PlaysEarly β E x.t x.o _ (fitted x.t.parties (deg x.t) fun j => cut (24, 0) (z.a j)) _ _ _)
    have h3 := fun (z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals))) w => plays_fit (x := x) (β := β) (2 ^ 22) (F.keepOld.trans ok.1) (by have := F.keep; omega)
      (seekAs E (pair (pair V z.w) w) ((x.t.signers.sort (· ≤ ·)).map fun a => ((a, G.point a), skip (24, 0) (z.a a))) _) (seek E _ x.t.f)
    have h4 := fun (z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals))) (c : Held (lower (deg x.t + 1) (short 24))) (w : Held (lower 1 vals)) =>
      (Plays.require (use4 (seek E (pair (pair (pair V z.w) c.w) w.w) x) (seek E _ σ) (ev_at' (.comp .snd .fst) 3 c.ok) (ev_snd w.ok)
        fun _ _ _ _ p₁ p₂ p₃ p₄ => product_made.spec G E x σ c.a w.a _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ p₃ ⟨p₄⟩) :
        PlaysEarly β E x.t x.o _ (require (Product x.t σ c.a w.a)) _ _ _).mono (s := any) (fun _ _ _ => trivial) le_rfl
    have h5 := fun z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals)) => (h2 z).bind (f := tested x.t σ z.a) fun c =>
      (h3 z c.w).bind (f := fun w => require (Product x.t σ c.a w)) (h4 z c)
    have h6 := h1.bind (f := fun l => (fitted x.t.parties (deg x.t) fun j => cut (24, 0) (l j)).bind (tested x.t σ l)) h5
    exact (h6).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev course : _root_.Cost.Rep (((Kp × Kq) × Kp) × Pairing × Pairing) := _root_.Cost.both (_root_.Cost.both broad four) (_root_.Cost.both pairing pairing)
theorem stops_fourth (P : Plan) (C : Pairing) (h : P.k2 ≤ 2048) : Stops P.fourth C 2049 :=
  fun _ l l' => absurd (l'.trans_eq (Nat.mul_one _)) (by show ¬ _ < P.k2 + 1; omega)
theorem fifth_made : Made 200000 fun g => ∀ (G : Setup) E β (x : Ctx G) r σ (C C' : PartyState G → Pairing) (τ : Sums) u₁ u₂ u₃,
    Has pk x u₁ → course ((r, σ), C x.o, C' x.o) u₂ → Has sums τ u₃ →
    PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) (fifth x.t x.i r σ C C' τ) any g (111 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β x r σ C C' τ u₁ u₂ u₃ p q _ => ?_, ?_⟩
  · have hk := k2_le p.out.ok.facts
    let V := pair (pair u₁ u₂) u₃
    have h1 := plays_coin (β := β) (y := fun o => narrow (elt x.t x.i o true 24, 0)) (seekAs E V x ctx0) (seekAs E _ (narrow (elt x.t x.i x.o true 24, 0)) vals)
    have h2 := fun z : Held broad => seekAs E (pair V z.w) (∀ e ∈ Icc 1 (plan x.t).k2, z.a.1 ≠ (e : Kp)) (_root_.Cost.sized 2)
    have h3 := fun z : Held broad => use6 (seek E (pair V z.w) (plan x.t).fourth) (ev_at' (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 q.2.1)
      ev_none (Ev.blank (x := (0 : Sums)) (r := sums)) (seek E _ z.a.1) (seekUp E _ 2049 _) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        folded_made.spec E 2049 _ (C x.o) _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ le_rfl (stops_fourth _ _ hk)
    have h4 := fun z : Held broad => use6 (seek E (pair V z.w) (plan x.t).fourth) (ev_at' (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 q.2.2)
      (ev_kept (seek E _ x) (seekUp E _ (16 * (plan x.t).k1 + 32) _)) (seek E _ τ) (seek E _ z.a.1) (seekUp E _ 2049 _) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        folded_made.spec E 2049 _ (C' x.o) _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ le_rfl (stops_fourth _ _ hk)
    have h5 := fun z : Held broad => use4 (seek E _ x) (ev_at' (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 q.1.1) (h3 z) (h4 z)
      fun _ _ _ _ p₁ p₂ p₃ p₄ => gate_made.spec G E x r _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have h6 := fun z : Held broad => Plays.on (((seek E _ x).two (ev_at' (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 q.1.2)).two (h5 z))
      fun _ ⟨_, _, e, ⟨_, _, e', p₁, p₂⟩, p₃⟩ => e ▸ e' ▸ sixth_made.spec G E β x σ (entered x.t x.i r C C' τ z.a.1) _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    exact (h1.bind (f := fun y : Kp × Kq => (require (∀ e ∈ Icc 1 (plan x.t).k2, y.1 ≠ (e : Kp))).bind fun _ =>
      sixth x.t x.i σ (entered x.t x.i r C C' τ y.1)) fun z =>
        Plays.guard (f := fun _ => sixth x.t x.i σ (entered x.t x.i r C C' τ z.a.1)) (h2 z) fun _ => h6 z).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem on3 {δ ε : Type} {y₁ : α} {y₂ : δ} {y₃ : ε} {r₁ r₂ r₃} {p : PreCommit G γ} {r : _root_.Cost.Rep γ} (h₁ : Ev E v y₁ r₁ c₁ m₁)
    (h₂ : Ev E v y₂ r₂ c₂ m₂) (h₃ : Ev E v y₃ r₃ c₃ m₃) (H : ∀ u₁ u₂ u₃, r₁ y₁ u₁ → r₂ y₂ u₂ → r₃ y₃ u₃ →
      PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) p r g k) : PlaysEarly β E x.t x.o v p r
      (.comp g (.pair (.comp (.pair (.pair c₁ c₂) c₃) .fst) .snd)) (m₁ + m₂ + 1 + m₃ + 1 + k + 5) :=
  Plays.on ((h₁.two h₂).two h₃) fun _ ⟨_, _, e, ⟨_, _, e', p₁, p₂⟩, p₃⟩ => e ▸ e' ▸ H _ _ _ p₁ p₂ p₃
theorem ev_bounds (n N N' : ℕ) (h : n ≤ 63 := by decide) (e : N ≤ 2 ^ 22 := by decide) (e' : N' ≤ 2 ^ 22 := by decide) :
    Ev E v (n, N, N') (_root_.Cost.both (upto 63) (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)))) (.pair (.num n) (.pair (.num N) (.num N'))) 74 :=
  (ev_pair (ev_upto (by unfold longer; omega)) (ev_pair (ev_upto (by unfold longer; omega)) (ev_upto (by unfold longer; omega)))).as
    fun _ p => ⟨⟨p.1.1, h⟩, ⟨p.2.1.1, e⟩, p.2.2.1, e'⟩
theorem fourth_made : Made 270000 fun g => ∀ (G : Setup) E β (x : Ctx G) r σ (C C' : PartyState G → Pairing) u₁ u₂,
    Has pk x u₁ → course ((r, σ), C x.o, C' x.o) u₂ → PlaysEarly β E x.t x.o (pair u₁ u₂) (fourth x.t x.i r σ C C') any g (112 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β x r σ C C' u₁ u₂ p q => ?_, ?_⟩
  · have hk := k2_le p.out.ok.facts
    have h1 := use6 (seek E (pair u₁ u₂) x) (seek E _ (plan x.t).fourth) (ev_at' (.comp .snd .snd) 3 q.2)
      (ev_kept (seek E _ x) (seekUp E _ (16 * (plan x.t).k1 + 32) _)) (ev_at' (.comp .snd (.comp .fst .snd)) 5 q.1.2) (ev_bounds 15 2049 2049)
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => Ev.le (n := 75 * 2 ^ 34) (field_made.spec G E 2049 2049 1 x _ (C x.o) (C' x.o) _ σ 15 _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ p₂ ⟨p₃⟩ ⟨p₄⟩ p₅
        le_rfl (stops_fourth _ _ hk) (stops_fourth _ _ hk)) (by norm_num)
    exact (plays_sum (R := (plan x.t).fourth) (C := C) (C' := C') (ρ := mask4 x.t x.i) (f := fifth x.t x.i r σ C C') h1 fun w z => on3 (seek E _ x) (ev_at' (.comp .snd (.comp .fst .fst)) 5 q) (ev_snd z.ok)
      fun _ _ _ p₁ p₂ p₃ => fifth_made.spec G E β x r σ C C' z.a _ _ _ ⟨p₁⟩ p₂ ⟨p₃⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem second_step : Made 480000 fun g => ∀ (G : Setup) E β (x : Ctx G) r σ (C C' : PartyState G → Pairing) u₁ u₂,
    Has pk x u₁ → course ((r, σ), C x.o, C' x.o) u₂ → Stops (plan x.t).second (C x.o) 3750033 → Stops (plan x.t).second (C' x.o) 90112 →
    PlaysEarly β E x.t x.o (pair u₁ u₂) (second x.t x.i r σ C C') any g (82 * 2 ^ 42) := by
  apply Exists.intro; refine ⟨fun G E β x r σ C C' u₁ u₂ p q st st' => ?_, ?_⟩
  · have hk := k2_le p.out.ok.facts
    have h1 := use6 (seek E (pair u₁ u₂) x) (seek E _ (plan x.t).second) (ev_at' (.comp .snd .snd) 3 q.2)
      (ev_kept (seek E _ x) (seekUp E _ 32 _)) (ev_at' (.comp .snd (.comp .fst .snd)) 5 q.1.2) (ev_bounds 13 3750033 90112)
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => Ev.le (n := 81 * 2 ^ 42) (field_made.spec G E 3750033 90112 2048 x _ (C x.o) (C' x.o) _ σ 13 _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ p₂ ⟨p₃⟩ ⟨p₄⟩ p₅
        hk st st') (by decide +kernel)
    have far (C ρ τ r n) (l : 2048 ≤ n) : xy ((plan x.t).second.folded C ρ τ r) n = 0 := by
      rw [folded_xy]; exact if_neg (not_lt.2 (hk.trans l))
    have h2 := fun w (τ : Held sums) => plays_coin (β := β) (y := fun o => narrow (elt x.t x.i o true 16, 0))
      (seekAs E (pair (pair (pair u₁ u₂) w) τ.w) x ctx0) (seekAs E _ (narrow (elt x.t x.i x.o true 16, 0)) vals)
    have h3 := fun w (τ : Held sums) (z : Held broad) => use2 (use6 (seek E (pair (pair (pair (pair u₁ u₂) w) τ.w) z.w) (plan x.t).second)
      (ev_at' (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 q.2.1) ev_none (Ev.blank (x := (0 : Sums)) (r := sums))
      (seek E _ z.a.1) (seekUp E _ 3750033 _) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        folded_made.spec E 3750033 _ (C x.o) _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ le_rfl st)
      (seek E _ (elt x.t x.i x.o false 0, elt x.t x.i x.o false 8)) fun _ _ p₁ p₂ => cons_made.spec E _ (_, _) _ _ ⟨p₁⟩ ⟨p₂⟩ (far _ _ _ _)
    have h4 := fun w (τ : Held sums) (z : Held broad) => use2 (use6 (seek E (pair (pair (pair (pair u₁ u₂) w) τ.w) z.w) (plan x.t).second)
      (ev_at' (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 q.2.2) (ev_kept (seek E _ x) (seekUp E _ 32 _)) (seek E _ τ.a)
      (seek E _ z.a.1) (seekUp E _ 90112 _) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        folded_made.spec E 90112 _ (C' x.o) _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ le_rfl st')
      (seek E _ (elt x.t x.i x.o true (16 * (plan x.t).k1 + 16), elt x.t x.i x.o true (16 * (plan x.t).k1 + 24)))
      fun _ _ p₁ p₂ => cons_made.spec E _ (_, _) _ _ ⟨p₁⟩ ⟨p₂⟩ (far _ _ _ _)
    have h5 := fun w (τ : Held sums) (z : Held broad) => Plays.on ((seek E _ x).two (ev_pair
      (ev_at' (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 q.1) (ev_pair (h3 w τ z) (h4 w τ z)))) fun _ ⟨_, _, e, p₁, p₂⟩ => e ▸
        fourth_made.spec G E β x r σ (plainThird x.t x.i C z.a.1) (keptThird x.t x.i C' τ.a z.a.1) _ _ ⟨p₁⟩ p₂
    exact (plays_sum (R := (plan x.t).second) (C := C) (C' := C') (ρ := mask2 x.t x.i) (f := third x.t x.i r σ C C') h1 fun w τ => (h2 w τ).bind
      (f := fun y : Kp × Kq => fourth x.t x.i r σ (plainThird x.t x.i C y.1) (keptThird x.t x.i C' τ.a y.1)) (h5 w τ)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem check_made : Made (2 ^ 20 + 2 ^ 18) fun g => ∀ (G : Setup) E β (x : Ctx G) (y : ℕ → Broadcast G) u₁ u₂ u₃ u₄, pk x u₁ → ready x u₂ →
    lives (candidateOf x.t (y 3)) u₃ → _root_.Cost.both vals vals ((y 7).sum, (y 11).word) u₄ → PlaysEarly β E x.t x.o (pair (pair (pair u₁ u₂) u₃) u₄)
      (check x.t x.i (Packed.checked x.t y) (spent x.t y)) any g (97 * 2 ^ 42) := by
  apply Exists.intro; refine ⟨fun G E β x y u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have := h₁.1.1.1.fair
    have F := h₁.ok.facts
    have ok := h₁.ok.task
    have : Has pk x u₁ := ⟨h₁⟩
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have h1 := Plays.listing (β := β) (get := fun (x : Empty) (_ : Empty) => (x.elim : Unit)) (t := x.t) (o := x.o) (rQ := never) (rA := never)
      (x := firstEntry x.t x.i) (seekAs E V (x.i ∈ x.t.dealers.toFinset) (_root_.Cost.sized 2))
      (fun _ => by unfold firstEntry; exact seekAs E V _ vals) ev_echo0 (by simp) ev_other
    have h2 := fun z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals)) => plays_fit (x := x) (β := β) (2 ^ 22) (deal_on x ok) (deal_many ok)
      (seekAs E (pair V z.w) ((x.t.dealers.toFinset.sort (· ≤ ·)).map fun a => ((a, G.point a), z.a a)) _) (seek E _ x.t.f)
    have h3 := fun w (c : Held (lower 1 vals)) (z : Held (_root_.Cost.both broad four)) =>
      have a := seekAs E (pair (pair (pair V w) c.w) z.w) (z.a.1.1, z.a.2) (_root_.Cost.both four four)
      ev_pair (ev_snd z.ok) (ev_pair (use4 (seek E _ x) (ev_at' (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 h₂)
        (seek E _ z.a.1.1) (seek E _ z.a.2) fun _ _ _ _ p₁ p₂ p₃ p₄ => first_made.spec G E x y _ _ _ _ _ _ p₁ p₂ p₃ p₄)
        (use4 (seek E _ x) (ev_at' (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 h₃) (ev_at' (.comp .snd (.comp .fst (.comp .fst .fst))) 7 h₄) a
          fun _ _ _ _ p₁ p₂ p₃ p₄ => Engine.second_made.spec G E x y _ _ _ _ _ _ p₁ p₂ p₃ p₄))
    have h4 := fun w (c : Held (lower 1 vals)) => Plays.on ((seek E (pair (pair V w) c.w) x).two
      ((seekAs E _ (wide (c.a 0), quad (c.a 0) 8) (_root_.Cost.both broad four)).keep (r' := course) (y := ((wide (c.a 0), quad (c.a 0) 8),
        packedPart x.t (hv x) (G.point x.i) (wide (c.a 0)).1 (quad (c.a 0) 8) (Packed.checked x.t y),
        plainPart x.t (hv x) (wide (c.a 0)).1 (quad (c.a 0) 8) (Packed.checked x.t y) (spent x.t y)))
        fun u p => h3 w c ⟨_, u, p⟩)) fun _ ⟨_, _, e, p₁, p₂⟩ => e ▸
        second_step.spec G E β x _ _ (fun o => packedPart x.t (eval x.t x.i o) (G.point x.i) (wide (c.a 0)).1 (quad (c.a 0) 8) (Packed.checked x.t y))
          (fun o => plainPart x.t (eval x.t x.i o) (wide (c.a 0)).1 (quad (c.a 0) 8) (Packed.checked x.t y) (spent x.t y)) _ _ ⟨p₁⟩ p₂
          (first_stops F _) (second_stops F.K32 _ _)
    rw [check_eq]
    exact (h1.bind (f := fun z => (fitted x.t.dealers.toFinset x.t.f z).bind (weighing x.t x.i _ _)) fun z => (h2 z).bind (f := weighing x.t x.i _ _) fun c =>
      Plays.guard (seekAs E _ (quad (c.a 0) 8 ≠ 0) (_root_.Cost.sized 2)) fun _ => h4 z.w c).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Engine
