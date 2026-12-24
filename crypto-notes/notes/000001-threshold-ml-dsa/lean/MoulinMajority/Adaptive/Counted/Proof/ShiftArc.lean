import MoulinMajority.Adaptive.Counted.Proof.ShiftForm
import MoulinMajority.Adaptive.Counted.Proof.ShiftLead
/-! # The codes of the moves of a pair and of a dealer -/
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Shifts
attribute [local instance] Bad.none
open Classical Finset Moulin.Proof MoulinMajority Cost.Val Function Early
open Cost.Data (code)
variable {G : Setup} {E : Library} {v : Val} {c c' : Code} {a m m' : ℕ}

abbrev column : Cost.Rep (Fin (2 ^ 21) → Twin) := fits (2 ^ 30) (table twin)
theorem ev_update {f : PairStreams} {y : Use × (Fin (2 ^ 21) → Twin)} (h : Ev E v f (fits a (table (table twin))) c m)
    (h' : Ev E v y (Cost.both (sized 11) column) c' m') : Ev E v (update f y.1 y.2) (fits (a + 44 + 2 ^ 30) (table (table twin))) (ap .put c c') (m + m' + 1 + 22 + 1) :=
  h.op (k := 22) .put h' fun u w p q => by
    have := size_put w.snd w.fst.path u; have := length_path w.fst; have := p.2; have := q.1.2; have := q.2.2
    refine ⟨And.intro (fun x => ?_) (by change (u.put w.fst.path w.snd).size ≤ _; omega), Nat.mul_le_mul_left 2 q.1.2⟩
    change table twin _ ((u.put w.fst.path w.snd).get _)
    rw [q.1.1, get_put, update_apply]
    by_cases e : x = y.1
    · rw [if_pos e, if_pos (by rw [e])]; exact q.2.1
    · rw [if_neg e, if_neg fun e' => e (Inj.out e')]; exact p.1 x
instance {t : Task G} {b : Bool} {i s : Party G} [h : Ev E v (¬ t.slots = 0 ∨ s ∈ t.seeded b i) (sized a) c m] : Ev E v (Seeds t b i s) (sized a) c m := h
theorem half_made : Made 16000 fun g => ∀ (G : Setup) E (t : Task G) (i s : Party G) (z : Twin) (x : Bool → Vals) (b : Bool) u₁ u₂ u₃ u₄ u₅ u₆,
    Has view t u₁ → Has seat i u₂ → Has seat s u₃ → Has twin z u₄ → Has (sides vals) x u₅ → Has (sized 2) b u₆ →
    Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) (useOf t b i s, toArc (scale t b i s z • x b)) (Cost.both (sized 11) column) g (2 ^ 35 + 2 ^ 31) :=
  ⟨_, fun G E t i s z x b u₁ u₂ u₃ u₄ u₅ u₆ _ _ _ _ _ _ => by
    have A : Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) (scale t b i s z) twin _ _ :=
      seekAs E _ (if s = i then 0 else if Seeds t b i s then z else if t.Unseeded b i s then -z else 0) twin
    have B : Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) (useOf t b i s) (sized 11) _ _ :=
      (Ev.wantCode (e := if Seeds t b i s then Use.point b else .deal b)).as fun _ p => ⟨p.1, p.1 ▸ Small.out _⟩
    exact (ev_pair B ((seek E _ (scale t b i s z • x b)).as fun _ p => ⟨fun g => p.1.1 g, p.1.2⟩)).le (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
theorem moveOf_made : Made 33000 fun g => ∀ (G : Setup) E (t : Task G) (i s : Party G) (z : Twin) (x : Bool → Vals) u₁ u₂ u₃ u₄ u₅,
    view t u₁ → seat i u₂ → seat s u₃ → twin z u₄ → sides vals x u₅ →
    Ev E (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) (moveOf t i s z x) arc g (2 ^ 36 + 2 ^ 32 + 100) :=
  ⟨_, fun G E t i s z x u₁ u₂ u₃ u₄ u₅ h₁ h₂ h₃ h₄ h₅ =>
    have H (b : Bool) {c m} (h : Ev E (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) b (sized 2) c m) :=
      h.keep fun u p => half_made.spec G E t i s z x b u₁ u₂ u₃ u₄ u₅ u ⟨h₁⟩ ⟨h₂⟩ ⟨h₃⟩ ⟨h₄⟩ ⟨h₅⟩ ⟨p⟩
    (ev_update (ev_update (a := 1) Ev.blank (H false inferInstance)) (H true inferInstance)).mono (fun _ p => ⟨p.1, p.2.trans (by decide)⟩) (by decide),
  Sized.out.trans (by decide +kernel)⟩
instance {t : Task G} : Cost.Sub (Cost.both (seatOf t) (upto 128)) node :=
  ⟨fun _ _ p => ⟨sized_le (by decide) p.1.1, sized_le (show wd 128 ≤ 32 by decide +kernel) (upto_sized p.2)⟩⟩
instance : Cost.Sub (sized a) twin := ⟨fun _ _ p => p.1 ▸ twin_code _⟩
abbrev arcsOf (t : Task G) : Cost.Rep (Party G → PairStreams) := fits (128 * (1028 + 2 ^ 35) + 1) (atSeats t arc)
theorem row_made : Made 52000 fun g => ∀ (G : Setup) [Fair G] E (t : Task G) (L : List (Party G)) K (w : ℕ) (δ : Bool → Vals) (z : Party G → Twin) (i : Party G)
    u₁ u₂ u₃ u₄ u₅ u₆, Lists L K → t.receivers = ∅ → Has view t u₁ → Has (atSeats t (sized 70)) z u₂ → Has (many node 128) (L.map fun b => (b, G.point b)) u₃ →
    Has (upto 128) w u₄ → Has (sides vals) δ u₅ → Has (seatOf t) i u₆ → Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆)
      (fun s => moveOf t i s (z s) fun b => lead K G.point w (δ b) i) (arcsOf t) g (13 * 2 ^ 40 - 2 ^ 20) :=
  ⟨_, fun G _ E t L K w δ z i u₁ u₂ u₃ u₄ u₅ u₆ e none h₁ _ h₃ _ _ h₆ => by
    have H (b : Bool) {c m} (h : Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) (δ b) vals c m) :=
      use4 (ev_snd h₃.out).inRound.inRound.inRound (seekAs E _ (i, G.point i) node) (Ev.want (e := w) (r := upto 128)) h
        fun _ _ _ _ => lead_made.spec _ E L K G.point i w (δ b) _ _ _ _ e
    refine ((Ev.sides (g := fun b => lead K G.point w (δ b) i) (H false Ev.want) (H true Ev.want)).keep fun u p =>
      (evCells (ρ := seatOf t) (r := arc) (l := t.parties.sort (· ≤ ·)) (n := 128) Ev.want fun y _ =>
        use4 ((Ev.want (e := t) (r := view)).two (Ev.want (e := i) (r := seat))) (Ev.want (e := y.a) (r := seat)) (seekAs E _ (z y.a) twin) (ev_snd p).inRound
          fun _ _ _ _ ⟨_, _, q, p₁, p₂⟩ p₃ p₄ p₅ => q ▸ moveOf_made.spec G E t i y.a _ _ _ _ _ _ _ p₁ p₂ p₃ p₄ p₅).as fun _ q =>
        And.intro (fun s hs => q.1 s (by simpa [mem_seats, none] using hs)) (q.2.2.trans ?_)).le (by decide +kernel)
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ h₁.out.old.1),
  Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Shifts
