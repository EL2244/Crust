-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyCheckLast`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckStep
open Common Cost MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ}
variable {x : Ctx G} {β : ℕ}

theorem ends {y : γ} {r : _root_.Cost.Rep γ} (h : Ev E v y r c m) : PlaysEarly β E x.t x.o v (.done y) r (Plays.stay 0 c) (m + 8) := Plays.done h
theorem coin_eq (t : Task G) (i : Party G) (y : PartyState G → Vals) : openCoin t i y = (listing i t.dealers.toFinset ∅ y).bind fun l =>
    (fitted t.dealers.toFinset t.f l).bind fun c => .done (wide (c 0)) := rfl
theorem coin_made : Made 18000 fun g => ∀ (G : Setup) E β (x : Ctx G) (y : PartyState G → Vals) u₁ u₂, Has ctx0 x u₁ → Has vals (y x.o) u₂ →
    PlaysEarly β E x.t x.o (pair u₁ u₂) (openCoin x.t x.i y) broad g (50 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β x y u₁ u₂ p _ => ?_, ?_⟩
  · have := p.out.1.fair
    have h1 := Plays.listing (β := β) (get := fun (x : Empty) (_ : Empty) => (x.elim : Unit)) (t := x.t) (o := x.o) (rQ := never) (rA := never)
      (x := y) (seekAs E (pair u₁ u₂) (x.i ∈ x.t.dealers.toFinset) (sized 2)) (fun _ => seek E _ (y x.o)) ev_echo0 (by simp) ev_other
    have h2 := fun z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals)) => plays_fit (x := x) (β := β) (2 ^ 22) (deal_on x p.out.1.ok) (deal_many p.out.1.ok)
      (seekAs E (pair (pair u₁ u₂) z.w) ((x.t.dealers.toFinset.sort (· ≤ ·)).map fun a => ((a, G.point a), z.a a)) _) (seek E _ x.t.f)
    have h3 := fun (z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals))) (c : Held (lower 1 vals)) =>
      ends (x := x) (β := β) (seek E (pair (pair (pair u₁ u₂) z.w) c.w) (wide (c.a 0)))
    have h4 := fun z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals)) =>
      (h2 z).bind (f := fun c : ℕ → Vals => .done (wide (c (0 : ℕ)))) (h3 z)
    have h5 := h1.bind (f := fun l => (fitted x.t.dealers.toFinset x.t.f l).bind fun c : ℕ → Vals => .done (wide (c (0 : ℕ)))) h4
    rw [coin_eq]; exact h5.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem plays_coin {y : PartyState G → Vals} (h₁ : Ev E v x ctx0 c₁ m₁) (h₂ : Ev E v (y x.o) vals c₂ m₂) :
    PlaysEarly β E x.t x.o v (openCoin x.t x.i y) broad (.comp coin_made.code (.pair (.comp (.pair c₁ c₂) .fst) .snd))
      (m₁ + m₂ + 1 + 50 * 2 ^ 40 + 5) :=
  Plays.on (h₁.two h₂) fun _ ⟨_, _, e, p, p'⟩ => e ▸ coin_made.spec G E β x y _ _ ⟨p⟩ ⟨p'⟩

def lastFit (t : Task G) (l : Party G → Vals) : PreCommit G Unit := (fitted t.parties t.f fun j => cut (8, 16) (l j)).bind fun _ => .done ()
def product (t : Task G) (l : Party G → Vals) (v : ℕ → Vals) : PreCommit G Unit :=
  (require ((wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1)).bind fun _ => lastFit t l
def closing (t : Task G) (i : Party G) (y : PartyState G → Vals) : PreCommit G Unit := (listing i t.parties t.parties y).bind fun l =>
  (fitted t.dealers.toFinset t.f fun j => skip (8, 16) (l j)).bind (product t l)
theorem closing_made : Made 36000 fun g => ∀ (G : Setup) E β (x : Ctx G) (y : PartyState G → Vals) u₁ u₂, Has ctx0 x u₁ → Has vals (y x.o) u₂ →
    PlaysEarly β E x.t x.o (pair u₁ u₂) (closing x.t x.i y) any g (51 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β x y u₁ u₂ p _ => ?_, ?_⟩
  · have := p.out.1.fair
    have h1 := Plays.listing (β := β) (get := fun (x : Empty) (_ : Empty) => (x.elim : Unit)) (t := x.t) (o := x.o) (rQ := never) (rA := never)
      (x := y) (seekAs E (pair u₁ u₂) (x.i ∈ x.t.parties) (sized 2)) (fun _ => seek E _ (y x.o))
      ((Ev.want (r := crew x.t 128)).as fun _ q => crew_set q (by decide)) (crew_seats p.out.1.old) ev_other
    have h2 := fun z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals)) => plays_fit (x := x) (β := β) (2 ^ 22) (deal_on x p.out.1.ok) (deal_many p.out.1.ok)
      (seekAs E (pair (pair u₁ u₂) z.w) ((x.t.dealers.toFinset.sort (· ≤ ·)).map fun a => ((a, G.point a), skip (8, 16) (z.a a))) _) (seek E _ x.t.f)
    have h3 := fun (z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals))) (c : Held (lower 1 vals)) => seekAs E (pair (pair (pair u₁ u₂) z.w) c.w)
      ((wide (c.a 0)).1 * (wide (skip (8, 0) (c.a 0))).1 = (wide (skip (16, 0) (c.a 0))).1) (sized 2)
    have h4 := fun (z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals))) w => plays_fit (x := x) (β := β) 16 p.out.1.ok.1 (old_many p.out.1.ok)
      (seekAs E (pair (pair (pair u₁ u₂) z.w) w) ((x.t.parties.sort (· ≤ ·)).map fun a => ((a, G.point a), cut (8, 16) (z.a a))) _) (seek E _ x.t.f)
    have h5 := fun (z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals))) w => (h4 z w).bind (f := fun _ => .done ()) (r' := any) fun c =>
      ends (c := .id) (m := 1) ⟨_, _, rfl, trivial, le_rfl⟩
    have h6 := fun (z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals))) (c : Held (lower 1 vals)) =>
      Plays.guard (f := fun _ => lastFit x.t z.a) (h3 z c) fun _ => h5 z c.w
    have h7 := fun z : Held (sparse 0 vals : _root_.Cost.Rep (Party G → Vals)) => (h2 z).bind (f := product x.t z.a) (h6 z)
    have h8 := h1.bind (f := fun l => (fitted x.t.dealers.toFinset x.t.f fun j => skip (8, 16) (l j)).bind (product x.t l)) h7
    exact h8.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def lastEntry (t : Task G) (i : Party G) (o : PartyState G) (r : Kp × Kq) (C : Pairing) : Vals :=
  cat (8, 16) (fitSum (t.plan.kept, t.plan.keptModQ) r (t.plan.points t i o true))
    (if i ∈ t.dealers.toFinset then cut (32, 0) (ofP (flatten (nth ![C.x 0, C.y 0, C.z,
      (wide (fitSum ((t.plan.count t false).1 - 8, 0) r (t.plan.points t i o false))).1]))) else 0)
theorem quads_four (a b c d : Kp) (k : ℕ) (h : k < 32) : flatten (nth ![a, b, c, d]) k =
    coords (if k / 8 = 0 then a else if k / 8 = 1 then b else if k / 8 = 2 then c else d) (.ofNat 8 k) := by
  interval_cases k <;> rfl
theorem four_made : Made 600 fun g => ∀ E (z : Held (_root_.Cost.both four (_root_.Cost.both four (_root_.Cost.both four four)))),
    Ev E z.w (cut (32, 0) (ofP (flatten (nth ![z.a.1, z.a.2.1, z.a.2.2.1, z.a.2.2.2])))) (short 32) g (2 ^ 14) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have h1 := fun i : Held (upto 32) =>
      have : Ev E (pair z.w i.w) (Fin.ofNat 8 i.a) _ _ _ := (Ev.wantCode (e := i.a % lit 8)).fin rfl
      seekAs E (pair z.w i.w) (coords (if i.a / 8 = 0 then z.a.1 else if i.a / 8 = 1 then z.a.2.1 else if i.a / 8 = 2 then z.a.2.2.1
        else z.a.2.2.2) (.ofNat 8 i.a), (0 : Fq)) twin
    exact (ev_short (N := 32) (ev_upto (by decide)) (by decide) (fun i l => (h1 i).as fun _ q => by
      rw [← quads_four _ _ _ _ _ l] at q; simpa [cut, l, ofP] using q) fun i l => cut_zero l (Nat.zero_le _)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem lastEntry_made : Made 17000 fun g => ∀ (G : Setup) E (x : Ctx G) (r : Kp × Kq) (C : Pairing) u₁ u₂ u₃, Has ctx x u₁ → Has broad r u₂ →
    Has pairing C u₃ → Ev E (pair (pair u₁ u₂) u₃) (lastEntry x.t x.i x.o r C) vals g (37 * 2 ^ 37) := by
  apply Exists.intro; refine ⟨fun G E x r C u₁ u₂ u₃ _ _ _ => ?_, ?_⟩
  · have h1 := seekAs E (pair (pair u₁ u₂) u₃) (C.x 0, C.y 0, C.z, (wide (fitSum ((x.t.plan.count x.t false).1 - 8, 0) r
      (x.t.plan.points x.t x.i x.o false))).1) (_root_.Cost.both four (_root_.Cost.both four (_root_.Cost.both four four)))
    have : Ev E (pair (pair u₁ u₂) u₃) (cut (32, 0) (ofP (flatten (nth ![C.x 0, C.y 0, C.z, (wide (fitSum
      ((x.t.plan.count x.t false).1 - 8, 0) r (x.t.plan.points x.t x.i x.o false))).1])))) (short 32) _ _ :=
      h1.comp fun u p => four_made.spec E ⟨_, u, p⟩
    exact (seekAs E _ (cat (8, 16) (fitSum (x.t.plan.kept, x.t.plan.keptModQ) r (x.t.plan.points x.t x.i x.o true))
      (if x.i ∈ x.t.dealers.toFinset then cut (32, 0) (ofP (flatten (nth ![C.x 0, C.y 0, C.z,
      (wide (fitSum ((x.t.plan.count x.t false).1 - 8, 0) r (x.t.plan.points x.t x.i x.o false))).1]))) else 0)) vals).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Early
