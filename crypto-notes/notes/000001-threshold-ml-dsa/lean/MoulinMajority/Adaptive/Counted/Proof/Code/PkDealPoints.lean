-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealPoints`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealEntry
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
variable {t : Task G} {x : Ctx G} {y : Bool} {i : Party G}

def powersOf (p : ℕ) : Vals := fun e => (p : Twin) ^ e
theorem powersOf_made : Made 1500 fun g => ∀ E (z : Held (upto 128)), Ev E z.w (powersOf z.a) (lower 128 twin) g 33600000 :=
  ⟨_, fun E z => (ev_lower (n := 128) (N := 128) (ev_upto (by decide)) fun i l => call2 (f := fun a b : ℕ => (a : Twin) ^ b) (powT.spec E)
    (seek E (pair z.w i.w) z.a) (ev_snd (r := _root_.Cost.sized 8) ⟨i.ok.1, i.ok.1 ▸ size_le_of_lt (d := 7) l⟩)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {p : ℕ} [h : Ev E v p (upto 128) c m] : Ev E v (powersOf p) (lower 128 twin) (.comp powersOf_made.code c) (m + 33600000 + 1) :=
  call1 (powersOf_made.spec E) h
abbrev spread : _root_.Cost.Rep (List (Vals × Vals)) := many (_root_.Cost.both (lower 128 twin) deals) 128
def spreadOf (t : Task G) (got : Party G → Vals) : List (Vals × Vals) := (t.parties.sort (· ≤ ·)).map fun j => (powersOf (G.point j), got j)
theorem outputs_eq (got : Party G → Vals) (n : ℕ) : outputs t got n = dotAt (spreadOf t got) (n % Packed.width t) (n / Packed.width t) := by
  rw [outputs, ← (Lists.sort t.parties).sum, dotAt, spreadOf, List.map_map]; rfl
theorem output_made : Made 900 fun g => ∀ E l (a n : ℕ) u₁ u₂ u₃, 4 ≤ a → n < 2 ^ 21 → Has spread l u₁ → Has (upto 128) a u₂ →
    Has (upto (2 ^ 21)) n u₃ → Ev E (pair (pair u₁ u₂) u₃) (dotAt l (n % a) (n / a)) twin g 1592500 :=
  ⟨_, fun E l a n u₁ u₂ u₃ e e' _ h _ => (use3 (seek E (pair (pair u₁ u₂) u₃) l)
    ((Ev.wantCode (e := n % a)).upto (N := 127) (by have := Nat.mod_lt n (show 0 < a by omega); have := h.out.2; omega))
    ((Ev.wantCode (e := n / a)).upto (N := 524287) (by have := Nat.div_le_div_left (a := n) e (by decide); omega))
    fun _ _ _ p₁ p₂ p₃ => dotAt_made.spec E l _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance : _root_.Cost.Sub (table twin) deals := ⟨fun _ _ u i _ => u i⟩

def dealtOn (t : Task G) (y : Bool) (l : List (Vals × Vals)) : Vals :=
  cut (count t y) fun n => dotAt l (n % Packed.width t) (n / Packed.width t)
theorem dealtOn_made : Made 2000 fun g => ∀ (G : Setup) E (t : Task G) (y : Bool) l M u₁ u₂ u₃, (count t y).1 ≤ M → M < 2 ^ 21 →
    Has pview t u₁ → Has (_root_.Cost.sized 2) y u₂ → Has spread l u₃ → Ev E (pair (pair u₁ u₂) u₃) (dealtOn t y l) vals g (M * 1592900 + 100) := by
  apply Exists.intro; refine ⟨fun G E t y l M u₁ u₂ u₃ e hM h _ _ => ?_, ?_⟩
  · have F := h.out.ok.facts
    have h0 := (Ev.wantCode (E := E) (v := pair (pair u₁ u₂) u₃) (e := (count t y).1)).upto e
    have h1 := fun (i : Held (upto (2 ^ 21))) (l' : i.a < 2 ^ 21) => (hold (E := E) (v := pair (pair (pair u₁ u₂) u₃) i.w) (p := twin)
      (fun b : Twin => (b.1, if i.a < (count t y).2 then b.2 else 0))
      (use3 (seek _ _ l) (seek _ _ (Packed.width t)) (ev_snd i.ok) fun _ _ _ p₁ p₂ p₃ =>
        output_made.spec E l _ i.a _ _ _ (width_four F) l' ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩) fun b => seekAs _ _ _ twin).le (n := 1592700) (by decide +kernel)
    exact (ev_vals (x := dealtOn t y l) h0 (hM.le.trans (by decide)) (fun i l' => (h1 ⟨i.a, i.w, i.ok.1, i.ok.2.trans hM.le⟩ (by
      dsimp only; omega)).as fun _ u => by rw [dealtOn, cut, if_pos l']; exact u)
      fun i l' => cut_zero l' ((second_le F y).trans l')).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def gotOn (x : Ctx G) (u : Use) (z : Vals) : Party G → Vals := fun j => if j = x.i then z else nth ((x.o.streams j).2 u)
theorem gotOn_made : Made 3000 fun g => ∀ (G : Setup) E (x : Ctx G) (u : Use) z u₁ u₂ u₃, Has ctx0 x u₁ → Has (_root_.Cost.sized 11) u u₂ →
    Has deals z u₃ → Ev E (pair (pair u₁ u₂) u₃) (spreadOf x.t (gotOn x u z)) spread g 4310000000 :=
  ⟨_, fun _ E x u z u₁ u₂ u₃ _ _ _ => by unfold spreadOf gotOn; exact Ev.le (seekAs _ _ _ _) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_use {u : Use} (h : Ev E v u (_root_.Cost.sized b) c m) : Ev E v u (_root_.Cost.sized 11) c m := h.as fun _ q => ⟨q.1, q.1 ▸ Small.out u⟩
theorem points_eq (h : Ok x.t) : Packed.points x.t x.i x.o y = if x.i ∈ holders x.t y then
    cut (Packed.place x.t y 11, (count x.t y).2) (x.o.received y x.i + dealtOn x.t y (spreadOf x.t (gotOn x (.point y)
      (below (dealings x.t y) (Packed.poly x.t x.i x.o y (G.point x.i)))))) else 0 := by
  have key (n : ℕ) (l : n < (count x.t y).1) : outputs x.t (fun j => if j = x.i then Packed.poly x.t x.i x.o y (G.point x.i)
      else nth ((x.o.streams j).2 (.point y))) n = outputs x.t (gotOn x (.point y) (below (dealings x.t y) (Packed.poly x.t x.i x.o y (G.point x.i)))) n := by
    refine sum_congr rfl fun j _ => ?_
    dsimp only [gotOn]; split_ifs
    · rw [below, if_pos ((Nat.div_lt_iff_lt_mul h.facts.width_le.1).2 (l.trans_le (by
        rw [Nat.mul_comm]; exact Check.le_per_mul _ _ h.facts.width_le.1)))]
    · rfl
  unfold Packed.points dealtOn; congr 3; funext n
  simp only [cut, ← outputs_eq]
  have := second_le h.facts y
  congr 1 <;> split_ifs with l <;> first | rfl | rw [key n (by omega)]
theorem points_made : Made 24000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) N M u₁ u₂, most y ≤ N → N ≤ 524287 →
    (count x.t y).1 ≤ M → M < 2 ^ 21 → Has pk0 x u₁ → Has (_root_.Cost.sized 2) y u₂ →
    Ev E (pair u₁ u₂) (Packed.points x.t x.i x.o y) vals g (67500000000 + N * 794000 + M * 1592900) := by
  apply Exists.intro; refine ⟨fun G E x y N M u₁ u₂ e hN e' hM h h₂ => ?_, ?_⟩
  · have h0 := use2 (Ev.want (E := E) (v := pair u₁ u₂) (e := x.t) (r := pview)) (seek _ _ y) fun _ _ p q => dealings_made.spec G E x.t y N _ _ e ⟨p⟩ ⟨q⟩
    have h1 := ev_polyCut hN (seek E (pair u₁ u₂) x) (seek _ _ y) (seekAs _ _ (G.point x.i) _) h0
    have h2 := use3 (Ev.want (e := x) (r := ctx0)) (ev_use (seek _ _ (Use.point y))) h1 fun _ _ _ p₁ p₂ p₃ =>
      gotOn_made.spec G E x _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨Sub.out _ _ p₃⟩
    have h3 := use3 (Ev.want (e := x.t) (r := pview)) (seek _ _ y) h2 fun _ _ _ p₁ p₂ p₃ =>
      dealtOn_made.spec G E x.t y _ M _ _ _ e' hM ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    have h4 := fun z : Held vals => (seekAs E (pair (pair u₁ u₂) z.w) (if x.i ∈ holders x.t y then
      cut (Packed.place x.t y 11, (count x.t y).2) (x.o.received y x.i + z.a) else 0) vals).le (n := 20800000000) (by decide +kernel)
    rw [points_eq h.out.ok]
    exact (hold (fun z => if x.i ∈ holders x.t y then cut (Packed.place x.t y 11, (count x.t y).2) (x.o.received y x.i + z) else 0) h3 h4).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.PkDeal
