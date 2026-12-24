-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealPoly`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealDot
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealView
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatSet
import MoulinMajority.Adaptive.Static.Proof.Packed.AlgSeats
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstBatchTry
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
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ} {t : Task G} {x : Ctx G} {y : Bool} {i : Party G}

theorem ev_part {y : α} {p : _root_.Cost.Rep α} (c : Code) (k : ℕ) {u : Val} (h : p y u) (e : run E c v = pure (u, k) := by rfl) : Ev E v y p c k :=
  ⟨u, k, e, h, le_rfl⟩

theorem ev_last {y : α} {p : _root_.Cost.Rep α} {u u' : Val} (h : Ev E (pair u u') y p c m) :
    Ev E (pair (pair v u) u') y p (.comp c (.pair (.comp .snd .fst) .snd)) (5 + m + 1) :=
  (ev_part (y := ()) (p := fun _ w => w = pair u u') (.pair (.comp .snd .fst) .snd) 5 rfl).comp fun _ e => e ▸ h

theorem opened_nodup (t : Task G) (y : Bool) (g : ℕ) : (openParties t y g).Nodup :=
  (List.nodup_rotate.2 (Packed.seats_nodup y)).sublist (List.take_sublist ..)
def toldOn (t : Task G) (y : Bool) (i : Party G) (O : List (Party G)) : List (Party G) :=
  if i ∈ holders t y then (if i ∈ O then O.filter fun j => decide (¬ j = i) else O.drop 1) else O
theorem told_eq (g : ℕ) : toldParties t y i g = toldOn t y i (openParties t y g) := by
  unfold toldParties toldOn; dsimp only
  by_cases e : i ∈ holders t y
  · rw [if_neg (not_not.2 e), if_pos e, List.drop_one, (opened_nodup t y g).erase_eq_filter]; congr 2; funext j; exact Bool.eq_iff_iff.2 (by simp)
  · rw [if_pos e, if_neg e]
theorem told_mod (g : ℕ) : toldParties t y i (g % (holders t y).length) = toldParties t y i g := by
  unfold toldParties openParties; rw [List.rotate_mod]
theorem opened_eq (g : ℕ) : openParties t y g = (fun l : List (Party G) => (l.drop (g % l.length) ++ l.take (g % l.length)).take
    (l.length - degree t y - 1)) (holders t y) := by simp only [openParties, List.rotate_eq_drop_append_take_mod]
theorem seats_le (h : Ok t) (y : Bool) : 0 < (holders t y).length ∧ (holders t y).length ≤ 128 := by
  have := seat_counts h; rw [seats_length]; split_ifs <;> omega
theorem told_made : Made 3000 fun g => ∀ (G : Setup) E (t : Task G) (y : Bool) (i : Party G) (n : ℕ) u₁ u₂ u₃ u₄, Has pview t u₁ →
    Has (sized 2) y u₂ → Has (sized 257) i u₃ → Has (upto 128) n u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (toldParties t y i n) (many (seatOf t) 128) g 750000 := by
  apply Exists.intro; refine ⟨fun G E t y i n u₁ u₂ u₃ u₄ h _ _ _ => ?_, ?_⟩
  · have h0 := (hold (E := E) (v := pair (pair (pair u₁ u₂) u₃) u₄) (x := holders t y) (p := many (seatOf t) 128)
      (fun l : List (Party G) => (l.drop (n % l.length) ++ l.take (n % l.length)).take (l.length - degree t y - 1)) Ev.want fun z =>
        (seekAs _ _ _ (many (seatOf t) 256)).as (r' := many (seatOf t) 128) fun _ u => u.le (by
          have := z.ok.1; rw [List.length_take]; omega)).as (e' := openParties t y n) fun _ u => by rw [opened_eq]; exact u
    rw [told_eq]
    exact Ev.le (hold (toldOn t y i) h0 fun z => by unfold toldOn; exact seekAs _ _ _ _) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance [h₁ : Ev E v t pview c₁ m₁] [h₂ : Ev E v y (sized 2) c₂ m₂] [h₃ : Ev E v i (sized 257) c₃ m₃] [h₄ : Ev E v n (upto 128) c₄ m₄] :
    Ev E v (toldParties t y i n) (many (seatOf t) 128) (.comp told_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + 750000 + 4) :=
  use4 h₁ h₂ h₃ h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => told_made.spec G E t y i n _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
def apartFrom (t : Task G) (y : Bool) (i : Party G) (T : List (Party G)) : List (Party G) :=
  (holders t y).filter fun j => decide (¬ j = i ∧ ¬ j ∈ T)
theorem lists_apart (T : List (Party G)) : Lists (apartFrom t y i T) ((holders t y).toFinset.erase i \ T.toFinset) :=
  ⟨(Packed.seats_nodup y).filter _, fun a => by simp [apartFrom]; tauto⟩
theorem length_apart (h : Ok t) (g : ℕ) : (apartFrom t y i (toldParties t y i g)).length ≤ 64 := by
  rw [(lists_apart _).length, (fixers h y i g).2]
  have := seat_counts h; unfold degree; unfold deg at *; split_ifs <;> omega
def rowOf (x : Ctx G) (y : Bool) (e : ℕ) (l : List (Party G)) : List (Twin × Vals) :=
  weighted (l.map fun a => ((a, G.point a), nth ((x.o.streams a).1 (.point y)))) e
def row (x : Ctx G) (y : Bool) (e g : ℕ) : List (Twin × Vals) := rowOf x y e (apartFrom x.t y x.i (toldParties x.t y x.i g))
theorem poly_cell (e g : ℕ) : Packed.poly x.t x.i x.o y e g = dot (row x y e (g % (holders x.t y).length)) g := by
  rw [row, told_mod]; exact through_dot (lists_apart _) _ e g
theorem row_made : Made 12000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) (e n : ℕ) u₁ u₂ u₃ u₄, Has pk0 x u₁ →
    Has (sized 2) y u₂ → Has (upto 191) e u₃ → Has (upto 128) n u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (row x y e n) (many (_root_.Cost.both twin deals) 64) g 330000000 := by
  apply Exists.intro; refine ⟨fun G E x y e n u₁ u₂ u₃ u₄ h _ _ _ => ?_, ?_⟩
  · have h0 : Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (apartFrom x.t y x.i (toldParties x.t y x.i n)) (many (seatOf x.t) 64) _ _ :=
      (hold (p := many (seatOf x.t) 128) (r := many (seatOf x.t) 128) (apartFrom x.t y x.i) Ev.want fun z => by
        unfold apartFrom; exact seekAs _ _ _ _).as fun _ u => u.le (length_apart h.out.ok n)
    exact Ev.le (hold (rowOf x y e) h0 fun z => call2 (f := weighted) (weighted64_made.spec G E)
      (seekAs _ _ _ (many (_root_.Cost.both spot deals) 64)) (seek _ _ e)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem loop_le (hN : N ≤ 524287) (h : a + 104 ≤ b) : N * (a + 4 * N.size + 28) ≤ N * b :=
  Nat.mul_le_mul_left N (by have : N.size ≤ 19 := Nat.size_le.2 (by omega); omega)
theorem keep_le (hN : N ≤ 524287) (h : a + 104 ≤ b) (h' : m + j + 13 ≤ k) : 1 + m + 1 + (N * (a + 4 * N.size + 28) + j + 10) + 1 ≤ k + N * b := by
  have := loop_le hN h; omega
theorem poly_made : Made 14000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) (e n N : ℕ) u₁ u₂ u₃ u₄, N ≤ 524287 → Has pk0 x u₁ →
    Has (sized 2) y u₂ → Has (upto 191) e u₃ → Has (upto N) n u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (below n (Packed.poly x.t x.i x.o y e)) (table twin) g (42300000000 + N * 794000) := by
  apply Exists.intro; refine ⟨fun G E x y e n N u₁ u₂ u₃ u₄ hN h h₂ h₃ h₄ => ?_, ?_⟩
  · have ⟨l0, l1⟩ := seats_le h.out.ok y
    have h0 := ev_lower (E := E) (v := pair (pair (pair u₁ u₂) u₃) u₄) (f := row x y e) (n := 128) (N := 128) (ev_upto (by decide)) fun i _ =>
      use2 (ev_part (y := ()) (p := fun _ w => w = pair (pair u₁ u₂) u₃) (.comp .fst .fst) 3 rfl) (ev_snd i.ok) fun _ _ p q =>
        p ▸ row_made.spec G E x y e i.a u₁ u₂ u₃ _ h h₂ h₃ ⟨q⟩
    have h1 : Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (holders x.t y).length (upto 128) _ _ := Ev.want
    have h2 := fun (z : Held (_root_.Cost.both (lower 128 (many (_root_.Cost.both twin deals) 64)) (upto 128))) (i : Held dealing) (l : i.a % z.a.2 < 128) =>
      use2 (ev_at (E := E) (v := pair z.w i.w) (seek _ _ z.a.1) (Ev.wantCode (e := i.a % z.a.2)) l) (ev_snd i.ok) fun _ _ p q =>
        dot_made.spec E 64 _ i.a _ _ (by decide) ⟨p⟩ ⟨q⟩
    have h3 := (h0.two h1).keep fun w p => ev_table (E := E) (f := below n (Packed.poly x.t x.i x.o y e)) (n := n) (N := N)
      (ev_part (.comp .snd .fst) 3 h₄.out) (fun i l => (ev_last (h2 ⟨(row x y e, _), w, by obtain ⟨_, _, rfl, p⟩ := p; exact p⟩
        ⟨i.a, i.w, i.ok.1, i.ok.2.trans hN⟩ ((Nat.mod_lt _ l0).trans_le l1))).as fun _ u => by rw [below, if_pos l, poly_cell]; exact u)
      fun i l => by rw [below, if_neg (not_lt.2 l)]; exact Blank.out
    exact h3.le (keep_le hN (by decide +kernel) (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem ev_polyCut {e : ℕ} (hN : N ≤ 524287) (h₁ : Ev E v x pk0 c₁ m₁) (h₂ : Ev E v y (sized 2) c₂ m₂) (h₃ : Ev E v e (upto 191) c₃ m₃)
    (h₄ : Ev E v n (upto N) c₄ m₄) : Ev E v (below n (Packed.poly x.t x.i x.o y e)) (table twin)
      (.comp poly_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + (42300000000 + N * 794000) + 4) :=
  use4 h₁ h₂ h₃ h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => poly_made.spec G E x y e n N _ _ _ _ hN ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
theorem ev_poly {e : ℕ} (hN : N ≤ 524287) (h₁ : Ev E v x pk0 c₁ m₁) (h₂ : Ev E v y (sized 2) c₂ m₂) (h₃ : Ev E v e (upto 191) c₃ m₃)
    (h₄ : Ev E v n (upto N) c₄ m₄) : Ev E v (Packed.poly x.t x.i x.o y e) (lower n twin)
      (.comp poly_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + (42300000000 + N * 794000) + 4) :=
  (ev_polyCut hN h₁ h₂ h₃ h₄).as fun _ u i l => by have := u i; rwa [below, if_pos l] at this
end MoulinMajority.Adaptive.Code.PkDeal
