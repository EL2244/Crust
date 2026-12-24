import MoulinHelped.Adaptive.Counted.Proof.Code.GameMarks
/-! # The tables for rounds of four -/
open Cost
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
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {γ : Type} {β : ℕ} {E : Library} {v w : Val} {c c' c'' c₀ c₁ c₂ c₃ : Code} {b m m' m'' m₀ m₁ m₂ m₃ : ℕ}
  {d : Transcript G} {j : Party G} {y : Stored.Side G}

/-! ## The cell of a transcript -/
/-- The runs and the steps behind the messages on d. -/
abbrev spokes (β : ℕ) (d : Transcript G) : _root_.Cost.Rep (Party G → Option (ℕ × Outgoing G OutputShares)) :=
  keyedBy (fun _ => True) code fun j => maybe (spokeAt β d j)
section
variable {x : Vals × Vals × (Party G → Vals) × (Party G → Option (ℕ × Outgoing G OutputShares))} (h : Ev E v x (sideCell β d) c m)
include h
theorem cell_mask : Ev E v x.1 vals (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
theorem cell_sum : Ev E v x.2.1 vals (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1
theorem cell_sent : Ev E v x.2.2.1 (atSeats d.task vals) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.1
theorem cell_spokes : Ev E v x.2.2.2 (spokes β d) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u j _ => u.2.2.2 j
theorem cell_spoke (h' : Ev E v j (sized b) c' m') :
    Ev E v (x.2.2.2 j) (maybe (spokeAt β d j)) (ap .get (.comp (placeCode 3) c) c') (m + m' + 2 * b + 10) :=
  (keyedBy.get (cell_spokes h) h' trivial).le (by omega)
omit h in
theorem ev_sideCell (h₀ : Ev E v x.1 vals c₀ m₀) (h₁ : Ev E v x.2.1 vals c₁ m₁) (h₂ : Ev E v x.2.2.1 (atSeats d.task vals) c₂ m₂)
    (h₃ : Ev E v x.2.2.2 (spokes β d) c₃ m₃) : Ev E v x (sideCell β d) (five c₀ c₁ c₂ c₃ (.num 0)) (m₀ + m₁ + m₂ + m₃ + 7) :=
  (ev_five h₀ h₁ h₂ h₃ evEnd fun _ _ _ _ _ g₀ g₁ g₂ g₃ _ => ⟨g₀, g₁, g₂, fun j => g₃ j trivial⟩).le (by omega)
end
theorem atSeats.put {t : Task G} {f : Party G → γ} {x : γ} {r : _root_.Cost.Rep γ} (h : Ev E v f (atSeats t r) c m) (h' : Ev E v j (sized b) c' m')
    (h'' : Ev E v x r c'' m'') : Ev E v (update f j x) (atSeats t r) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  keyedBy.put (P := (· ∈ seats t)) (key := code) (r := fun _ => r) h h' h'' (fun _ _ g => Inj.out g) (update_self ..) fun _ _ e => update_of_ne e ..
theorem spokes.put {f x} (h : Ev E v f (spokes β d) c m) (h' : Ev E v j (sized b) c' m') (h'' : Ev E v x (maybe (spokeAt β d j)) c'' m'') :
    Ev E v (update f j x) (spokes β d) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  keyedBy.put h h' h'' (fun _ _ g => Inj.out g) (update_self ..) fun _ _ e => update_of_ne e ..

/-! ## Reads -/
def cellOf (y : Stored.Side G) (d : Transcript G) := (y.masks d, y.sums d, y.sent d, y.spoke d)
theorem aside.quiet (h : aside β y w) (no) : Quiet (y.extra no) := h.2.2.2 no
section
variable (h : Ev E v y (aside β) c m)
include h
theorem ev_cells : Ev E v (cellOf y) (keyedBy Fine dkey (sideCell β)) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
theorem ev_extra : Ev E v y.extra (table keep) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1
theorem ev_used : Ev E v y.used (table (_root_.Cost.both (sized 2) (sized 2))) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.1
theorem ev_cellAt [Fair G] (h' : Ev E v d (digest β) c' m') : Ev E v (cellOf y d) (sideCell β d)
    (ap .get (.comp (placeCode 0) c) (.comp (placeCode 2) c')) (m + m' + 2 * keyBits β + 10) := (ev_byDigest (ev_cells h) h').le (by omega)
end
theorem ev_aside (h₀ : Ev E v (cellOf y) (keyedBy Fine dkey (sideCell β)) c₀ m₀) (h₁ : Ev E v y.extra (table keep) c₁ m₁)
    (h₂ : Ev E v y.used (table (_root_.Cost.both (sized 2) (sized 2))) c₂ m₂) (e : ∀ no, Quiet (y.extra no)) :
    Ev E v y (aside β) (three c₀ c₁ c₂) (m₀ + m₁ + m₂ + 4) :=
  (ev_three h₀ h₁ h₂).as fun _ ⟨_, _, _, g, g₀, g₁, g₂⟩ => g ▸ ⟨g₀, g₁, g₂, e⟩

/-! ## Changes -/
/-- The tables y' differ from y in the cell of d alone. -/
theorem cellPut_made (k : Kit G) : Made (2 ^ 7) fun c => ∀ E β π [Lends E G k β π] (y y' : Stored.Side G) d wy wd wc, aside β y wy → digest β d wd →
    sideCell β d (cellOf y' d) wc → (∀ z, z ≠ d → cellOf y' z = cellOf y z) → y'.extra = y.extra → y'.used = y.used →
    Ev E (tuple [wy, wd, wc]) y' (aside β) c (82 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π L y y' d wy wd wc h hd hc e e₁ e₂ => by
    have f₁ : Ev E (tuple [wy, wd, wc]) y (aside β) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E (tuple [wy, wd, wc]) d (digest β) (placeCode 1) 3 := ⟨_, _, run_place 1 _, hd, le_rfl⟩
    have f₃ : Ev E (tuple [wy, wd, wc]) (cellOf y' d) (sideCell β d) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hc, le_rfl⟩
    have := L.large
    exact (ev_aside (ev_atDigest (ev_cells f₁) f₂ f₃ rfl e) ((ev_extra f₁).as fun _ p => e₁ ▸ p)
      ((ev_used f₁).as fun _ p => e₂ ▸ p) (e₁ ▸ h.quiet)).le (by rw [keyBits]; omega), Sized.out.trans (by decide +kernel)⟩
theorem extraPut_made (G : Setup) : Made (2 ^ 7) fun c => ∀ E β (y : Stored.Side G) (no : ℕ) x wy wn wx, aside β y wy → cnt no wn → keep x wx →
    Quiet x → Ev E (tuple [wy, wn, wx]) { y with extra := update y.extra no x } (aside β) c (2 ^ 10) :=
  ⟨_, fun E β y no x wy wn wx h hn hx e => by
    have f₁ : Ev E (tuple [wy, wn, wx]) y (aside β) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E (tuple [wy, wn, wx]) no cnt (placeCode 1) 3 := ⟨_, _, run_place 1 _, hn, le_rfl⟩
    have f₃ : Ev E (tuple [wy, wn, wx]) x keep (placeCode 2) 5 := ⟨_, _, run_place 2 _, hx, le_rfl⟩
    refine (ev_aside (y := { y with extra := update y.extra no x }) (ev_cells (y := y) f₁) (table.put (ev_extra f₁) f₂ f₃
      (update_self ..) fun _ g => update_of_ne g ..) (ev_used (y := y) f₁) fun i => ?_).le (by omega)
    by_cases q : i = no
    · subst q; simpa using e
    · simpa [q] using h.quiet i, Sized.out.trans (by decide +kernel)⟩
theorem usedPut_made (G : Setup) : Made (2 ^ 7) fun c => ∀ E β b (y : Stored.Side G) p x wy wp wx, aside β y wy → sized b p wp →
    _root_.Cost.both (sized 2) (sized 2) x wx → Ev E (tuple [wy, wp, wx]) { y with used := update y.used p x } (aside β) c (2 * b + 2 ^ 6) :=
  ⟨_, fun E β b y p x wy wp wx h hp hx => by
    have f₁ : Ev E (tuple [wy, wp, wx]) y (aside β) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E (tuple [wy, wp, wx]) p (sized b) (placeCode 1) 3 := ⟨_, _, run_place 1 _, hp, le_rfl⟩
    have f₃ : Ev E (tuple [wy, wp, wx]) x (_root_.Cost.both (sized 2) (sized 2)) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hx, le_rfl⟩
    exact (ev_aside (y := { y with used := update y.used p x }) (ev_cells (y := y) f₁) (ev_extra (y := y) f₁) (table.put (ev_used f₁) f₂ f₃
      (update_self ..) fun _ g => update_of_ne g ..) h.quiet).le (by omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
