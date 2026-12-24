import MoulinMajority.Counted.Proof.Programs.SeatCode
open Cost Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}

def capCode (n : ℕ) : Code := .num (n % 2 ^ 256)
instance : Sized (capCode n) 257 := ⟨size_le_of_lt (Nat.mod_lt _ (by positivity))⟩
theorem evCap (h : n < 2 ^ 256) : Ev E v n (also (sized 257) (upto n)) (capCode n) 257 :=
  ⟨num n, _, by rw [capCode, Nat.mod_eq_of_lt h]; rfl, ⟨⟨rfl, size_le_of_lt h⟩, rfl, le_rfl⟩, size_le_of_lt h⟩
class Cap (E : Library) (n : ℕ) : Prop where out : n < 2 ^ 256
section
variable [l : Lends E G k β π]
instance : Cap E G.n := ⟨by have := l.caps; omega⟩
instance : Cap E G.maxRuns := ⟨by have := l.caps; omega⟩
instance : Cap E G.maxKeys := ⟨by have := l.caps; omega⟩
instance : Cap E G.maxBatches := ⟨by have := l.caps; omega⟩
instance : Cap E G.maxReshares := ⟨by have := l.caps; omega⟩
instance : Cap E G.maxAttempts := ⟨by have := l.caps; omega⟩
end
instance (priority := 470) [h : Cap E n] : Ev E v n (upto n) (capCode n) 257 := (evCap h.out).as fun _ u => u.2
instance (priority := 490) [h : Cap E n] : Ev E v n (sized 257) (capCode n) 257 := (evCap h.out).as fun _ u => u.1

section
variable [l : Lends E G k β π] {j : Party G}
include l in
theorem evSeat (h : Ev E v j (sized b) c m) : Ev E v (G.committee j, G.point j, j ∈ G.corrupt, k.host j) (fun x w => w = code x)
    (.comp (.box 7) c) (m + π + 1) := h.comp fun _ u => u.1 ▸ (Lends.seat (E := E) j).as fun _ g => g.1
instance evHome [h : Ev E v j (sized b) c m] : Ev E v (G.committee j) (sized 257) (.comp (placeCode 0) (.comp (.box 7) c)) (m + π + 3) :=
  (evSeat (k := k) h).place 0 fun _ u => u ▸ ⟨rfl, size_le_of_lt (l.small j)⟩
instance evPoint [h : Ev E v j (sized b) c m] : Ev E v (G.point j) (upto 128) (.comp (placeCode 1) (.comp (.box 7) c)) (m + π + 5) :=
  (evSeat (k := k) h).place 1 fun _ u => u ▸ ⟨rfl, point_le j⟩
instance (priority := 900) [h : Ev E v (G.point j) (upto 128) c m] : Ev E v (G.point j) (sized 9) c m :=
  h.as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (d := 8) (u.2.trans_lt (by decide))⟩
instance (priority := 1200) evCorrupt [h : Ev E v j (sized b) c m] :
    Ev E v (j ∈ G.corrupt) (sized 2) (.comp (placeCode 2) (.comp (.box 7) c)) (m + π + 7) :=
  (evSeat (k := k) h).place 2 fun _ u => u ▸ ⟨rfl, Small.out (α := Prop) _⟩
instance evHost [h : Ev E v j (sized b) c m] :
    Ev E v (k.host j) (sized 257) (.comp .snd (.comp .snd (.comp .snd (.comp (.box 7) c)))) (m + π + 7) :=
  ((((evSeat h).comp (e' := ()) (r' := fun _ w => w = code (G.point j, j ∈ G.corrupt, k.host j)) fun _ u => ⟨_, _, rfl, by rw [u]; rfl, le_rfl⟩).comp
    (e' := ()) (r' := fun _ w => w = code (j ∈ G.corrupt, k.host j)) fun _ u => ⟨_, _, rfl, by rw [u]; rfl, le_rfl⟩).comp
    fun _ u => ⟨_, _, rfl, ⟨by rw [u]; rfl, by rw [u]; exact seat_size _⟩, le_rfl⟩).le (by omega)
end

abbrev byClass [Data α] (f : Moulin.Proof.Class → α) (c : Code) : Code := .ite c (quote (code (f .c128))) (quote (code (f .c32)))
theorem evByClass [Data α] {x : Moulin.Proof.Class} (f : Moulin.Proof.Class → α) (h : Ev E v x (sized a) c m) (e : ∀ y, (code (f y)).size ≤ b) :
    Ev E v (f x) (sized b) (byClass f c) (m + b + 1) :=
  (h.branch (p := x = .c128) (m' := b) (m'' := b) (fun _ u => by rw [u.1]; cases x <;> simp [code])
    (fun g => ⟨_, _, run_quote .., by subst g; exact ⟨rfl, e _⟩, e _⟩)
    fun g => ⟨_, _, run_quote .., by cases x; exacts [⟨rfl, e _⟩, absurd rfl g], e _⟩).le (by simp)
theorem evByRow [Data α] {r : Row} (f : Row → α) (h : Ev E v r row c m) (e : ∀ y : Moulin.Proof.Class, (code (f y.row)).size ≤ b) :
    Ev E v (f r) (sized b) (byClass (fun y => f y.row) c) (m + b + 1) := by
  obtain ⟨w, j, h1, ⟨x, rfl, rfl⟩, h3⟩ := h.out
  exact evByClass (fun y => f y.row) (a := 2) ⟨_, j, h1, ⟨rfl, Small.out x⟩, h3⟩ e
instance {x : Moulin.Proof.Class} [h : Ev E v x (sized a) c m] : Ev E v x.row row c m := h.as fun _ u => ⟨x, rfl, u.1⟩
instance {x : Moulin.Proof.Class} [h : Ev E v x (sized a) c m] : Ev E v (Up.most x) (sized 9) (byClass Up.most c) (m + 9 + 1) :=
  evByClass _ h fun y => by cases y <;> decide
section
variable {r : Row} [h : Ev E v r row c m]
instance : Ev E v r.sc1 (sized 8) (byClass (·.row.sc1) c) (m + 8 + 1) := evByRow Row.sc1 h fun y => by cases y <;> decide
instance : Ev E v r.sc2 (sized 8) (byClass (·.row.sc2) c) (m + 8 + 1) := evByRow Row.sc2 h fun y => by cases y <;> decide
instance : Ev E v r.lift1 (sized 20) (byClass (·.row.lift1) c) (m + 20 + 1) := evByRow Row.lift1 h fun y => by cases y <;> decide
instance : Ev E v r.lift2 (sized 20) (byClass (·.row.lift2) c) (m + 20 + 1) := evByRow Row.lift2 h fun y => by cases y <;> decide
instance : Ev E v r.wlo (sized 45) (byClass (·.row.wlo) c) (m + 45 + 1) := evByRow Row.wlo h fun y => by cases y <;> decide
instance : Ev E v r.whi (sized 45) (byClass (·.row.whi) c) (m + 45 + 1) := evByRow Row.whi h fun y => by cases y <;> decide
end

section
variable [l : Lends E G k β π] {ρ : ℕ}
include l in
theorem evRoster (h : Ev E v ρ (sized b) c m) (e : (code ρ).size ≤ β) :
    Ev E v (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·)) (sized (2 ^ 16)) (.comp (.box 8) c) (m + π + 1) :=
  h.comp fun _ u => u.1 ▸ l.roster ρ e
theorem lends_low (l : Lends E G k β π) (e : a ≤ 2 ^ 20) : a ≤ β := e.trans l.large.1
class Reach (β b : ℕ) : Prop where out : b ≤ β
instance : Reach β β := ⟨le_rfl⟩
instance (priority := 900) [h : Le b (2 ^ 20)] : Reach β b := ⟨lends_low l h.out⟩
theorem _root_.Cost.Ev.short (h : Ev E v ρ (sized b) c m) (e : b ≤ β) : (code ρ).size ≤ β :=
  let ⟨_, _, _, u, _⟩ := h.out; (u.1 ▸ u.2).trans e
instance (priority := 900) evT [h : Ev E v ρ (sized b) c m] [e : Reach β b] :
    Ev E v (G.threshold ρ) (sized (2 ^ 16)) (.comp (placeCode 0) (.comp (.box 8) c)) (m + π + 3) :=
  (evRoster h (h.short e.out)).place 0 fun _ u => ⟨by rw [u.1]; rfl, le_trans (by
    rw [u.1]; exact Nat.le_add_right_of_le (Nat.le_add_right ..)) u.2⟩
instance (priority := 900) [h : Ev E v ((G.threshold ρ - 1) / 2) (sized b) c m] : Ev E v (G.f ρ) (sized b) c m := h
include l in
theorem evCls (h : Ev E v ρ (sized b) c m) (e : (code ρ).size ≤ β) :
    Ev E v (G.params ρ) (sized 2) (.comp (placeCode 1) (.comp (.box 8) c)) (m + π + 5) :=
  (evRoster h e).place 1 fun _ u => u.1 ▸ ⟨rfl, Small.out (G.params ρ)⟩
instance [h : Ev E v ρ (sized b) c m] [e : Reach β b] :
    Ev E v (G.params ρ) (sized 2) (.comp (placeCode 1) (.comp (.box 8) c)) (m + π + 5) := evCls h (h.short e.out)
class Manned (G : Setup) (ρ : ℕ) : Prop where out : (G.members ρ).Nonempty
theorem Manned.short (l : Lends E G k β π) [g : Manned G ρ] : (code ρ).size ≤ β :=
  (size_le_of_lt (t_le g.out).2.2).trans (lends_low l (by norm_num))
instance evManned [g : Manned G ρ] [h : Ev E v ρ (sized b) c m] :
    Ev E v (G.threshold ρ) (upto 128) (.comp (placeCode 0) (.comp (.box 8) c)) (m + π + 3) :=
  (evRoster h (Manned.short l)).place 0 fun _ u => u.1 ▸ ⟨rfl, (t_le g.out).2.1⟩
theorem f_le [Fair G] (g : (G.members ρ).Nonempty) : G.f ρ ≤ 63 := by have := t_le g; unfold Setup.f; omega
theorem halve_made : Made 16 fun c => ∀ E x w, upto 128 x w → Ev E w ((x - 1) / 2) (upto 63) c 128 :=
  ⟨_, fun E x w h => by
    have : Has (upto 128) x w := ⟨h⟩
    exact (Ev.wantCode.upto (by have := h.2; omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [Manned G ρ] [h : Ev E v (G.threshold ρ) (upto 128) c m] : Ev E v (G.f ρ) (upto 63) (.comp halve_made.code c) (m + 128 + 1) :=
  h.comp (halve_made.spec E _)
instance [Manned G ρ] [h : Ev E v ρ (sized b) c m] :
    Ev E v (G.params ρ) (sized 2) (.comp (placeCode 1) (.comp (.box 8) c)) (m + π + 5) := evCls h (Manned.short l)
instance {j : Party G} : Manned G (G.committee j) := ⟨j, by simp [Setup.members]⟩
theorem on_made : Made 300 fun c => ∀ (G : Setup) k E β π [Lends E G k β π] b ρ w, sized b ρ w →
    Ev E w (G.members ρ) seatSet c (2 * b + 1024 + π) :=
  ⟨.ite (ap .shr .id (.num 256)) (.num 0) (.comp .snd (.comp .snd (.comp (.box 8) .id))), fun G k E β π l b ρ w h => by
    have h0 : Ev E w ρ (sized b) .id 1 := ev_id h
    refine ((h0.shr (ev_num 256 10)).branch (p := ¬ ρ < 2 ^ 256) (m' := 1) (m'' := π + 6) (fun _ u => ?_) (fun e => ?_) fun e => ?_).le (by omega)
    · rw [(sized_num.1 u).1, not_not, Val.num.injEq, Nat.div_eq_zero_iff_lt (by positivity)]
    · rw [on_large e]; exact ⟨_, _, rfl, ⟨by simp [code], by simp⟩, le_rfl⟩
    · have e' := (size_le_of_lt (not_not.1 e)).trans (lends_low l (by norm_num))
      exact (((evRoster h0 e').comp (e' := ()) (r' := fun _ w => w = code (G.params ρ, (G.members ρ).sort (· ≤ ·)))
        fun _ u => ⟨_, _, rfl, by rw [u.1]; rfl, le_rfl⟩).comp
        fun _ u => ⟨_, _, rfl, ⟨by rw [u]; rfl, (card_on ρ).trans (by decide)⟩, le_rfl⟩).le (by omega),
  by decide +kernel⟩
instance evOn [h : Ev E v ρ (sized b) c m] : Ev E v (G.members ρ) seatSet (.comp on_made.code c) (m + (2 * b + 1024 + π) + 1) :=
  h.comp (on_made.spec G k E β π b ρ)
end
end MoulinMajority.Counted.Programs
