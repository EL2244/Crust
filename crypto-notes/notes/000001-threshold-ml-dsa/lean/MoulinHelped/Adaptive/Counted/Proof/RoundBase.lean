import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyStub
import MoulinHelped.Adaptive.Counted.Proof.Code.GameSide
import MoulinHelped.Adaptive.Counted.Proof.Code.GameWOwn
import MoulinHelped.Adaptive.Counted.Proof.Code.SimTotal
import MoulinHelped.Adaptive.Counted.Proof.Tables
/-! # Sums over signers, pads and terms of a round -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common Simulator Safe
open Cost.Data (code)
open Moulin.Engine (nth)
open Stored (Note up)
open scoped ENNReal
variable {G : Setup} {E : Library} {v : Val} {c c' g : Code} {m m' n : ℕ} (k : Kit G)

theorem addV : Made 400 fun g => ∀ E (z : Held (Cost.both vals vals)), Ev E z.w (z.a.1 + z.a.2) vals g (2 ^ 32) :=
  ⟨_, fun E z => (ev_into (r := vals)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem subV : Made 500 fun g => ∀ E (z : Held (Cost.both vals vals)), Ev E z.w (z.a.1 - z.a.2) vals g (2 ^ 32) :=
  ⟨_, fun E z => (ev_into (r := vals)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_addV {x y : Vals} (h : Ev E v x vals c m) (h' : Ev E v y vals c' m') :
    Ev E v (x + y) vals (.comp addV.code (.pair c c')) (m + m' + 1 + 2 ^ 32 + 1) := call2 (f := (· + ·)) (addV.spec E) h h'
theorem ev_subV {x y : Vals} (h : Ev E v x vals c m) (h' : Ev E v y vals c' m') :
    Ev E v (x - y) vals (.comp subV.code (.pair c c')) (m + m' + 1 + 2 ^ 32 + 1) := call2 (f := (· - ·)) (subV.spec E) h h'
abbrev overCode (c g : Code) : Code := walk c (.num 0) (.comp (.comp addV.code (.pair (.comp .fst .snd) (.comp g (.pair .fst (.comp .snd .snd)))))
  (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)))
theorem ev_over [Fair G] {S : Finset (Party G)} {x : Party G → Vals} (h : Ev E v S seatSet c m) (e : #S ≤ 128)
    (H : ∀ j ∈ S, Ev E (pair v (code j)) (x j) vals g n) : Ev E v (∑ j ∈ S, x j) vals (overCode c g) (m + 128 * (n + 2 ^ 32 + 60) + 20) := by
  rw [sum_sort, List.sum_eq_foldl, List.foldl_map]
  refine (Ev.foldl vals (k := 128) (r := fun j w => seat j w ∧ j ∈ S) (h.as fun _ p => many_in (seatSet_sort p e) fun j q => (mem_sort _).1 q)
    Ev.blank fun y => ev_addV (evAt (.comp .fst .snd) y.ok.1 rfl)
      (evAfter (c' := .pair .fst (.comp .snd .snd)) (y.ok.2.1.1 ▸ H _ y.ok.2.2) rfl)).le ?_
  simp only [Code.sizes]; omega
theorem signer_seat {t : Task G} {j : Party G} (h : j ∈ t.signers) : j ∈ seats t := mem_seats.2 (mem_union_left _ (signers_sub t h))
theorem few_signers [Fair G] {t : Task G} {S : Finset (Party G)} (h : t.Ok) (e : S ⊆ t.signers) : #S ≤ 128 := (card_le_card e).trans (card_signers' h).2

theorem among_made : Made (2 ^ 15) fun c => ∀ E β π [Lends E G k β π] (t : Task G) T H (j : Party G) A wt wT wH, task t wt → streams t (lateOf T) wT →
    seatSet H wH → j ∈ seats t → (∀ i ∈ H, i ∈ seats t) → #H ≤ A → A ≤ 128 →
    Ev E (pair (pair wt wT) (pair wH (code j))) (padAmong T H j) vals c (2 ^ 21 * (A * 1030) + 3 * 2 ^ 32 + 2 * π) :=
  ⟨_, fun E β π _ t T H j A wt wT wH ht hT hH hj e few le => by
    have : Has task t wt := ⟨ht⟩; have : Has (atSeats t (atSeats t arc)) (lateOf T) wT := ⟨hT⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    have : Among t j := ⟨hj⟩
    have K : Ev E (pair (pair wt wT) (pair wH (code j))) (fun i => (lateOf T j i, lateOf T i j)) (cells (seats t) (2 ^ 36 + 1) arcs) _ _ :=
      evCells ((ev (seats t)).among fun _ => id) fun i _ => ev_arcs Ev.want Ev.want
    rw [show padAmong T H j = padOver j H (fun i => (lateOf T j i, lateOf T i j)) .online by simp only [padAmong, padOver, lateOf, if_true]]
    refine ((Early.ev_padTo (N := 2 ^ 21) (fetch (r := Early.band t A) ⟨_, sort_nodup _ _, sort_toFinset _ _, many_among (seatSet_sort hH few)
      fun i p => e i ((mem_sort _).1 p)⟩) (ev j) (K.as fun _ p => p.atSeats) (evAt (r := sized 11) (n := 4) (.num 4) ⟨rfl, Small.out Use.online⟩ rfl) (ev_upto (by decide))
      (by omega)).comp fun w p => ev_vals (N := 2 ^ 21) (ev_upto (by decide)) (by decide) (fun i l => ev_at (evAt .fst p rfl) (ev_snd (upto_sized i.ok)) l)
        (Early.padOver_far _ _)).le ?_
    simp only [wd_eq, Code.sizes, show Nat.size (2 ^ 21) = 22 by decide +kernel]; omega, Sized.out.trans (by decide +kernel)⟩

/-- The step f is that of a message of party j on d. -/
abbrev speaks (β : ℕ) (d : Transcript G) (j : Party G) : Cost.Rep (Outgoing G OutputShares) := fun f w => ∃ i, spokeAt β d j (i, f) w
section
variable {k} {β π : ℕ} [L : Lends E G k β π] {c₀ c₁ : Code} {m₀ m₁ : ℕ} {j : Party G} {o : OutputShares}
theorem ev_says {d : Transcript G} {f} (h₀ : Ev E v d (digest β) c₀ m₀) (h₁ : Ev E v j seat c₁ m₁) (h : Ev E v f (speaks β d j) c m) (h' : Ev E v o keep c' m') :
    Ev E v f (sent d.task o) (.comp (shortSent_made k).code (.pair c₀ (three c₁ (.comp .snd c) c'))) (m₀ + m₁ + m + m' + (6 * 2 ^ 38 + 2 ^ 10 + 140 * π)) :=
  ((h₀.two (ev_three h₁ (h.comp (c' := .snd) (e' := ()) (r' := fun _ w => j ∈ seats d.task ∧ ∃ g i, going β (shortKind β G) d j i (.send f g) w)
    fun _ ⟨_, p⟩ => ⟨_, 1, rfl, p.2, le_rfl⟩) h')).comp (by
      rintro _ ⟨_, _, rfl, p₀, _, _, _, rfl, ⟨rfl, -⟩, ⟨e, g, i, p₁⟩, p₂⟩
      exact (shortSent_made k).spec E β π d j f g i o _ _ _ p₀ e p₁ p₂)).le (by omega)
/-- The cell x with another sum and other messages. -/
theorem ev_recell {d : Transcript G} {x y z} (h : Ev E v x (sideCell β d) c m) (h₀ : Ev E v y vals c₀ m₀) (h₁ : Ev E v z (atSeats d.task vals) c₁ m₁) :
    Ev E v (x.1, y, z, x.2.2.2) (sideCell β d) (five (.comp (placeCode 0) c) c₀ c₁ (.comp (placeCode 3) c) (.num 0)) (2 * m + m₀ + m₁ + 17) :=
  (ev_sideCell (x := (x.1, y, z, x.2.2.2)) (cell_mask (x := x) h) h₀ h₁ (cell_spokes (x := x) h)).le (by omega)
include L in
theorem ev_shares {t : Task G} (h₀ : Ev E v t task c₀ m₀) (h : Ev E v j seat c m) (h' : Ev E v o keep c' m') (e : j ∈ seats t) :
    Ev E v (additiveShares t j o) keep (.comp (sharesAt_made k).code (three c₀ c c')) (m₀ + m + m' + (16 * 2 ^ 38 + 2 ^ 27 + 400 * π) + 5) :=
  use3 h₀ h h' (by rintro _ _ _ p ⟨rfl, -⟩; exact (sharesAt_made k).spec E β π t j o _ _ p e)
end
end MoulinHelped.Adaptive.Code
