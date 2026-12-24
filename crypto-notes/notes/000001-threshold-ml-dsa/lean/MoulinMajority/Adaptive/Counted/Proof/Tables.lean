import MoulinMajority.Adaptive.Counted.Proof.Code.SafeBase
import MoulinMajority.Adaptive.Counted.Proof.TablesGrid
/-! # The sum of two tables and the moves of pads -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {m m' n : ℕ} {t : Task G}
namespace Star

/-! ## The sum -/
theorem addColumn_made : Made 400 fun g => ∀ E (z : Held (Cost.both (table twin) (table twin) : Cost.Rep ((Fin (2 ^ 21) → Twin) × _))),
    Ev E z.w (z.a.1 + z.a.2) column g (851 * 2 ^ 21) :=
  ⟨_, fun _ z => (ev_column fun i => Ev.want (e := z.a.1 i.a + z.a.2 i.a)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem uses_made : Made 500 fun g => ∀ E v, Ev E v Simulator.uses (many (sized 11) 38) g 500 :=
  have e : (code Simulator.uses).size ≤ 500 := by decide +kernel
  ⟨quote (code Simulator.uses), fun E v => ⟨_, _, run_quote E v _, many_code fun x _ => ⟨rfl, Small.out x⟩, e⟩, (size_quote _).trans_le e⟩
theorem addArc_made : Made 1200 fun g => ∀ E (z : Held (Cost.both arc arc)), Ev E z.w (z.a.1 + z.a.2) arc g (2 ^ 36) :=
  ⟨_, fun E z => (ev_arc (uses_made.spec E _) le_rfl (fun u _ =>
    have : Has (sized 11) u (code u) := ⟨rfl, Small.out u⟩
    call2 (f := (· + ·)) (addColumn_made.spec E) (Ev.want (e := z.a.1 u) (r := table twin)) (Ev.want (e := z.a.2 u) (r := table twin)))
    fun u e => absurd (Simulator.mem_uses u) e).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem sum_made (G : Setup) : Made (2 ^ 14) fun c => ∀ E [Fair G] (t : Task G) T T' ws u u', many seat 128 (seats t) ws → streams t T u →
    streams t T' u' → Ev E (tuple [ws, u, u']) (T + T') (streams t) c (2 ^ 51) :=
  ⟨_, fun E _ t T T' ws u u' h₀ h₁ h₂ => by
    have : Has _ (seats t) ws := ⟨h₀⟩; have : Has (atSeats t (atSeats t arc)) T u := ⟨h₁⟩; have : Has (atSeats t (atSeats t arc)) T' u' := ⟨h₂⟩
    rw [tuple3]
    exact (ev_streams (n := 128) Ev.want (by decide) fun a b => call2 (f := (· + ·)) (addArc_made.spec E) (Ev.want (e := T a.a b.a) (r := arc))
      (Ev.want (e := T' a.a b.a) (r := arc))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## The moves of pads -/
/-- The table that holds e a on the stream between a and h that gives their pad. -/
def star (h : Party G) (e : Party G → PairStreams) : Table G := fun a b => if b = h ∧ a < h then e a else if a = h ∧ h < b then e b else 0
theorem star_made (G : Setup) : Made (2 ^ 9) fun c => ∀ E [Fair G] (t : Task G) (h : Party G) e l wl we, many seat 256 l wl → table arc e we →
    (∀ a ∉ l, e a = 0) → Ev E (tuple [wl, code h, we]) (star h e) (streams t) c (2 ^ 29) :=
  ⟨_, fun E _ t h e l wl we h₀ h₁ h₂ => by
    have : Has _ l wl := ⟨h₀⟩; have : Has seat h (code h) := ⟨rfl, seat_size h⟩; have : Has _ e we := ⟨h₁⟩
    rw [tuple3]
    refine ((ev_grid (l := h :: l) (ρ := seat) Ev.want le_rfl fun a b => Safe.evIte Ev.wantCode (fun _ => Ev.want (e := e a.a))
      fun _ => Safe.evIte Ev.wantCode (fun _ => Ev.want (e := e b.a)) fun _ => Ev.blank).as fun _ u => u.streams fun a b p => ?_).le (by decide +kernel)
    simp only [List.mem_cons, not_or] at p
    rcases p with p | p <;> simp [star, p.1, h₂ _ p.2], Sized.out.trans (by decide +kernel)⟩
/-- The move of the stream between a and h. -/
def piece (F s : Finset (Party G)) (h : Party G) (y : Party G → Vals) (a : Party G) : Fin (2 ^ 21) → Twin :=
  if a ∈ s then (if ¬ a = h ∧ ¬ a ∈ F then (if a < h then toArc (y a) else -toArc (y a)) else 0) else 0
theorem moveArc_eq [Bad] (s : Finset (Party G)) (x : Use) (h : Party G) (y : Party G → Vals) :
    movePads s x h y = star h fun a u => if u = x then piece G.corrupt s h y a else 0 := by
  funext a b u
  show moveArc s x h y a b u = _
  unfold moveArc star piece
  simp only [mem_erase, mem_sdiff]
  by_cases p : b = h ∧ a < h
  · rw [if_pos p, if_pos p.2, if_neg fun r : a = h ∧ _ => p.2.ne r.1]; have := p.2.ne; split_ifs <;> first | rfl | tauto
  · rw [if_neg p, if_neg fun r : b = h ∧ _ ∧ a < h => p ⟨r.1, r.2.2⟩]
    by_cases q : a = h ∧ h < b
    · rw [if_pos q, if_neg q.2.asymm]; have := q.2.ne'; split_ifs <;> first | rfl | tauto
    · rw [if_neg q, if_neg fun r : a = h ∧ _ ∧ h < b => q ⟨r.1, r.2.2⟩, ite_self]; rfl
theorem piece_made (G : Setup) : Made (2 ^ 11) fun c => ∀ E [Fair G] (t : Task G) F s (h a : Party G) y wF ws wy, flags F wF → seatSet s ws →
    (∀ i ∈ s, i ∈ seats t) → atSeats t vals y wy → Ev E (pair (pair (pair wF ws) (pair (code h) wy)) (code a)) (piece F s h y a) column c (2 ^ 30 + 2 ^ 19) :=
  ⟨_, fun E _ t F s h a y wF ws wy h₀ h₁ h₂ h₃ => by
    have : Has _ F wF := ⟨h₀⟩; have : Has _ s ws := ⟨h₁⟩; have : Has _ y wy := ⟨h₃⟩
    have : Has seat h (code h) := ⟨rfl, seat_size h⟩; have : Has seat a (code a) := ⟨rfl, seat_size a⟩
    exact (Safe.evIte Ev.wantCode (fun p => have : Among t a := ⟨h₂ a p⟩; Safe.evIte Ev.wantCode (fun _ => (Ev.want (e := y a) (r := vals)).keep fun u q =>
      have : Has _ (y a) u := ⟨q⟩
      Safe.evIte Ev.wantCode (fun _ => ev_column fun i => Ev.want (e := y a i.a)) fun _ => ev_column fun i => Ev.want (e := -y a i.a))
      fun _ => Ev.blank) fun _ => Ev.blank).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable [Fair G] {F s : Finset (Party G)} {h a : Party G} {y : Party G → Vals} {c₀ c₁ c₂ c₃ c₄ : Code} {m₀ m₁ m₂ m₃ m₄ : ℕ}
theorem ev_piece (h₀ : Ev E v F flags c₀ m₀) (h₁ : Ev E v s seatSet c₁ m₁) (h₂ : Ev E v h seat c₂ m₂) (h₃ : Ev E v y (atSeats t vals) c₃ m₃)
    (h₄ : Ev E v a seat c₄ m₄) (e : ∀ i ∈ s, i ∈ seats t) : Ev E v (piece F s h y a) column
      (.comp (piece_made G).code (.pair (.pair (.pair c₀ c₁) (.pair c₂ c₃)) c₄)) (m₀ + m₁ + m₂ + m₃ + m₄ + (2 ^ 30 + 2 ^ 19 + 5)) :=
  ((((h₀.two h₁).two (h₂.two h₃)).two h₄).comp (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, _, _, rfl, ⟨rfl, -⟩, p₃⟩, rfl, -⟩
    exact (piece_made G).spec E t F s h a y _ _ _ p₀ p₁ e p₃)).le (by omega)
theorem ev_star {l : List (Party G)} {e : Party G → PairStreams} (h₀ : Ev E v l (many seat 256) c₀ m₀) (h₁ : Ev E v h seat c₁ m₁)
    (h₂ : ∀ a : Held seat, Ev E (pair v a.w) (e a.a) arc c₂ m₂) (z : ∀ a ∉ l, e a = 0) : Ev E v (star h e) (streams t)
      (.comp (star_made G).code (three c₀ c₁ (cellsCode c₀ c₂))) (2 * m₀ + m₁ + 256 * m₂ + 2 ^ 30) :=
  (use3 h₀ h₁ (evCells (s := 2 ^ 35) h₀ fun a _ => h₂ a) fun _ _ _ p₀ p₁ p₂ => p₁.1 ▸ (star_made G).spec E t h e l _ _ p₀
    (p₂.table fun a q => z a q ▸ Blank.out) z).le (by simp only [sizes]; omega)
end
theorem pads_made (G : Setup) : Made (2 ^ 14) fun c => ∀ E [Fair G] [Bad] (t : Task G) s (x : Use) (h : Party G) v wF ws wv, flags G.corrupt wF →
    seatSet s ws → (∀ i ∈ s, i ∈ seats t) → atSeats t vals v wv → Ev E (tuple [wF, ws, code x, code h, wv]) (movePads s x h v) (streams t) c (2 ^ 40) :=
  ⟨_, fun E _ _ t s x h y wF ws wy h₀ h₁ h₂ h₃ => by
    have : Has _ G.corrupt wF := ⟨h₀⟩; have : Has _ s ws := ⟨h₁⟩; have : Has _ y wy := ⟨h₃⟩
    have : Has seat h (code h) := ⟨rfl, seat_size h⟩; have : Has (sized 11) x (code x) := ⟨rfl, Small.out x⟩
    rw [moveArc_eq]
    show Ev E (pair wF (pair ws (pair (code x) (pair (code h) (pair wy (num 0)))))) _ _ _ _
    exact (ev_star (l := s.sort (· ≤ ·)) Ev.want Ev.want (fun a => ev_arc (l := [x]) (n := 1) Ev.want (by decide)
      (fun u p => (Ev.inRound (ev_piece (F := G.corrupt) (h := h) (y := y) (a := a.a) Ev.want Ev.want Ev.want Ev.want Ev.want h₂)).as fun _ q => by rwa [if_pos (List.mem_singleton.1 p)])
      fun u p => if_neg (mt List.mem_singleton.2 p)) fun a p => funext fun u => by
        rw [piece, if_neg fun q : a ∈ s => p (by simpa using q), ite_self]; rfl).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def openings : List Use := (List.finRange 32).map .opening
theorem openings_made : Made 400 fun g => ∀ E v, Ev E v openings (many (sized 11) 32) g 400 :=
  have e : (code openings).size ≤ 400 := by decide +kernel
  ⟨quote (code openings), fun E v => ⟨_, _, run_quote E v _, many_code fun x _ => ⟨rfl, Small.out x⟩, e⟩, (size_quote _).trans_le e⟩
/-- The streams that hold g n for opening number n, and 0 for the other uses. -/
def byOpening (g : Fin 32 → Fin (2 ^ 21) → Twin) : PairStreams | .opening n => g n | _ => 0
theorem sum_star (h : Party G) (g : Fin 32 → Party G → Fin (2 ^ 21) → Twin) :
    ∑ n, star h (fun a u => if u = .opening n then g n a else 0) = star h fun a => byOpening (g · a) := by
  have e (a) : ∑ n, (fun u => if u = Use.opening n then g n a else 0 : PairStreams) = byOpening (g · a) := funext fun u => by
    rw [Finset.sum_apply]; cases u <;> simp only [byOpening, Use.opening.injEq, sum_ite_eq, mem_univ, if_true, reduceCtorEq, if_false, sum_const_zero]
  funext a b
  simp only [Finset.sum_apply, star]
  split_ifs; exacts [e a, e b, sum_const_zero]
theorem openPads_made (G : Setup) : Made (2 ^ 14) fun c => ∀ E [Fair G] [Bad] (t : Task G) (s : Fin 32 → Finset (Party G)) (h : Party G)
    (v : Fin 32 → Party G → Vals) wF wS ws wv, flags G.corrupt wF → many seat 256 (seats t) wS → table seatSet s ws → (∀ n, ∀ i ∈ s n, i ∈ seats t) →
    table (atSeats t vals) v wv → Ev E (tuple [wF, wS, ws, code h, wv]) (∑ n : Fin 32, movePads (s n) (.opening n) h (v n)) (streams t) c (2 ^ 45) :=
  ⟨_, fun E _ _ t s h y wF wS ws wy h₀ h₁ h₂ h₃ h₄ => by
    have : Has _ G.corrupt wF := ⟨h₀⟩; have : Has _ (seats t) wS := ⟨h₁⟩; have : Has _ s ws := ⟨h₂⟩; have : Has _ y wy := ⟨h₄⟩
    have : Has seat h (code h) := ⟨rfl, seat_size h⟩
    simp only [moveArc_eq, sum_star]
    show Ev E (pair wF (pair wS (pair ws (pair (code h) (pair wy (num 0)))))) _ _ _ _
    have key (a : Held seat) (n : Fin 32) := have : Has (sized (wd 32)) n (code n) := ⟨rfl, Small.out n⟩
      ev_piece (E := E) (v := pair (pair (pair wF (pair wS (pair ws (pair (code h) (pair wy (num 0)))))) a.w) (pair (num 2) (code n)))
        (F := G.corrupt) (h := h) (y := y n) (a := a.a) Ev.want Ev.want Ev.want Ev.want Ev.want (h₃ n)
    exact (ev_star (l := seats t) Ev.want Ev.want (fun a => ev_arc (openings_made.spec E _) (by decide)
      (List.forall_mem_map.2 fun n _ => key a n)
      fun u p => by cases u <;> first | rfl | exact absurd (List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩) p) fun a p => funext fun u => by
        cases u <;> first | rfl | exact if_neg fun q => p (h₃ _ a q)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Star
theorem tables : Tables (G := G) := ⟨Star.sum_made G, Star.pads_made G, Star.openPads_made G⟩
end MoulinMajority.Adaptive.Code
