import Glaze.Families.Proof.Cells
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Law

/-! # One party, store and family, on fixed oracles

The real run is compared with a player of the game Search, which a relay makes with the game that draws no digit on the
family. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Families

open Common Finset Glaze.Lasting
open scoped Classical ENNReal

variable {N : Size} {W X Z : Type} {V : Z → Type} {Y : X → Type}

abbrev Player (N : Size) (W : Type) (V : Z → Type) (Y : X → Type) := Prog (Move N Z X) (Move.Reply N W V Y) Unit
abbrev Tests (N : Size) := State N.Pair (Fin N.n) (Fin (2 ^ N.b))
abbrev Log (Y : X → Type) := List ((x : X) × Y x)

/-- The relay looks at the records that `sel` picks, and answers tests with no digit on `J`. -/
def relay (J : N.Pair → Finset (Fin N.n)) (sel : Fin N.m → X → Prop) (w : W) (Δ : N.Pair → N.Row) :
    Relay (Move.Reply N W V Y) (Search.Call.Reply V Y) :=
  ⟨Tests N, Empty, fun _ => Unit, fun _ => .pure (), start, fun
    | .other z, s => .ask (.inl (.other z)) fun r => .ret (r, s)
    | .ask x, s => .ask (.inl (.ask x)) fun r => .ret (r, s)
    | .data, s => .ret (w, s)
    | .look h x, s => if sel h x then .ask (.inl (.look x)) fun r => .ret (r, s) else .ask (.inl (.ask x)) fun r => .ret (r, s)
    | .test t, s => .ret ((stepOff J (fun _ => t) Δ s).verdicts.headD false, stepOff J (fun _ => t) Δ s)
    | .show p, s => .ret (if p ∈ s.marked then some (Δ p) else none, s)
    | .pass .., s => .ret ((), s)⟩

variable (J : N.Pair → Finset (Fin N.n)) (sel : Fin N.m → X → Prop) (w : W)

theorem look_yes {Δ : N.Pair → N.Row} {h : Fin N.m} {x : X} (hx : sel h x) (s : (relay (V := V) (Y := Y) J sel w Δ).σ) :
    (relay J sel w Δ).answer (.look h x) s = .ask (.inl (.look x)) fun r => .ret (r, s) := if_pos hx
theorem look_no {Δ : N.Pair → N.Row} {h : Fin N.m} {x : X} (hx : ¬ sel h x) (s : (relay (V := V) (Y := Y) J sel w Δ).σ) :
    (relay J sel w Δ).answer (.look h x) s = .ask (.inl (.ask x)) fun r => .ret (r, s) := if_neg hx

theorem relay_fits (Δ : N.Pair → N.Row) (A : Player N W V Y) {l : ℕ} (h : Law.Calls (Move.looks N) A l) :
    (relay J sel w Δ).Fits (Move.oracle N) (fun c => !c matches .look _) (fun c => !c matches .other _) A 1 l := by
  refine fits_of_own _ (fun x s hx => ?_) ?_
  · cases x <;> cases hx
    · exact ⟨.ask (.inl (.other _)) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inl (.ask _)) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · generalize (relay (V := V) (Y := Y) J sel w Δ).start = s
    induction A generalizing s l with
    | ret _ => trivial
    | draw p k ih => exact fun b hb => ih b (h b hb) s
    | ask x k ih =>
      obtain ⟨c₁, c₂⟩ := h
      cases x with
      | other z => exact fun r => ih r (c₂ r) s
      | ask x => exact fun r => ih r (c₂ r) s
      | look h x =>
        show Law.Spends _ ((relay J sel w Δ).answer (.look h x) s) _ _
        by_cases hx : sel h x
        · rw [look_yes J sel w hx]; exact ⟨c₁, fun r => ih r (c₂ r) s⟩
        · rw [look_no J sel w hx]; exact ⟨c₁, fun r => ih r (c₂ r) s⟩
      | data => exact ih _ (c₂ _) _
      | test t => exact ih _ (c₂ _) _
      | «show» p => exact ih _ (c₂ _) _
      | pass h r S => exact ih _ (c₂ _) _

variable (g : (c : Z ⊕ X) → Search.Both V Y c)

/-- The mean of `Φ` at the end of the real run. -/
def real (Φ : Book N Y → ℝ≥0∞) (Δ : N.Pair → N.Row) (A : Player N W V Y) (s : Book N Y) : ℝ≥0∞ :=
  mean (fixed g (A.serve (host w Δ) s)) fun r => Φ r.2

/-- The mean of `Ψ` on the log of the game Search. -/
def side (Ψ : Log Y → ℝ≥0∞) (Δ : N.Pair → N.Row) (A : Player N W V Y) (s : Tests N) (l : Log Y) : ℝ≥0∞ :=
  mean (fixed g (((relay J sel w Δ).go A s fun _ => none).serve Search.answer l)) fun r => Ψ r.2

/-- The family that a pass names. -/
def family (s : Tests N) (h : Fin N.m) (r : Fin N.R) (S : Finset (Fin N.f)) : N.Family :=
  fun j => if j ∈ S then s.known ((h, r), j) else ∅

/-- The state after a pass. -/
def passed (s : Book N Y) (h : Fin N.m) (r : Fin N.R) (S : Finset (Fin N.f)) : Book N Y :=
  if ∀ j ∈ S, ((h, r), j) ∉ s.tests.marked then
    { s with joined := (s.looks.filter (·.1 = h)).map ((r, family s.tests h r S), ·) ++ s.joined } else s

theorem passed_tests (s : Book N Y) (h r S) : (passed s h r S).tests = s.tests := by unfold passed; split_ifs <;> rfl
theorem passed_looks (s : Book N Y) (h r S) : (passed s h r S).looks = s.looks := by unfold passed; split_ifs <;> rfl
theorem mem_passed {s : Book N Y} {h r S} {e : (Fin N.R × N.Family) × Record N Y} (he : e ∈ (passed s h r S).joined) :
    e ∈ s.joined ∨ (∀ j ∈ S, ((h, r), j) ∉ s.tests.marked) ∧ e.1 = (r, family s.tests h r S) ∧ e.2 ∈ s.looks ∧ e.2.1 = h := by
  unfold passed at he
  split_ifs at he with c
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      exact .inr ⟨c, rfl, h1, of_decide_eq_true h2⟩
    · exact .inl he
  · exact .inl he

section Steps
variable {Φ : Book N Y → ℝ≥0∞} {Ψ : Log Y → ℝ≥0∞} {Δ : N.Pair → N.Row} {s : Book N Y} {u : Tests N} {l : Log Y}

theorem real_ret : real w g Φ Δ (.ret ()) s = Φ s := mean_pure _ _
theorem real_draw {β : Type} (p : PMF β) (k : β → Player N W V Y) :
    real w g Φ Δ (.draw p k) s = mean p fun b => real w g Φ Δ (k b) s := mean_bind _ _ _
theorem real_show (p : N.Pair) (k : Option N.Row → Player N W V Y) : real w g Φ Δ (.ask (.show p) k) s =
    real w g Φ Δ (k (if p ∈ s.tests.marked then some (Δ p) else none)) s := rfl
theorem side_ret : side (V := V) J sel w g Ψ Δ (.ret ()) u l = Ψ l := mean_pure _ _
theorem side_draw {β : Type} (p : PMF β) (k : β → Player N W V Y) :
    side J sel w g Ψ Δ (.draw p k) u l = mean p fun b => side J sel w g Ψ Δ (k b) u l := mean_bind _ _ _
theorem side_look (h : Fin N.m) (x : X) (k : Y x → Player N W V Y) : side J sel w g Ψ Δ (.ask (.look h x) k) u l =
    side J sel w g Ψ Δ (k (g (.inr x))) u (if sel h x then ⟨x, g (.inr x)⟩ :: l else l) := by
  show mean (fixed g (((down _ ((relay J sel w Δ).answer (.look h x) u) _).bind _).serve _ _)) _ = _
  by_cases hx : sel h x
  · erw [look_yes J sel w hx, if_pos hx]; rfl
  · erw [look_no J sel w hx, if_neg hx]; rfl
end Steps

variable (B : (x : X) → Set (Y x)) (good : (Fin N.R × N.Family) × Record N Y → Prop)

/-- A joined record of this party, store and family is rare. -/
def Won (s : Book N Y) : Prop := ∃ e ∈ s.joined, good e ∧ e.2.2.2 ∈ B e.2.2.1
/-- A logged value is rare. -/
def Found (l : Log Y) : Prop := ∃ y ∈ l, y.2 ∈ B y.1

theorem side_found (Δ : N.Pair → N.Row) (A : Player N W V Y) (u : Tests N) (l : Log Y) (h : Found B l) :
    1 ≤ side J sel w g (fun l => Common.ind (Found B l)) Δ A u l := by
  induction A generalizing u l with
  | ret _ => exact (Common.ind_pos h).ge.trans (Eq.ge (side_ret J sel w g))
  | draw p k ih => rw [side_draw]; exact le_mean _ fun b _ => ih b u l h
  | ask x k ih =>
    cases x with
    | look h' x =>
      rw [side_look]
      refine ih _ _ _ ?_
      split_ifs
      exacts [h.imp fun y hy => ⟨List.mem_cons_of_mem _ hy.1, hy.2⟩, h]
    | _ => exact ih _ _ _ h

/-- A record that a pass joins and that `good` takes is one that the relay looks at, and the columns of `J` are then known. -/
def Serves : Prop := ∀ (s : Tests N) h r S (e : Record N Y), (∀ j ∈ S, ((h, r), j) ∉ s.marked) → e.1 = h →
  good ((r, family s h r S), e) →
  sel e.1 e.2.1 ∧ (∀ p, J p ⊆ s.known p) ∧ ∀ p, (J p).Nonempty → p ∉ s.marked

variable {J sel good}

theorem real_dead (hs : Serves J sel good) (Δ : N.Pair → N.Row) (A : Player N W V Y) (s : Book N Y)
    (h : ¬ Won B good s) {p : N.Pair} (hp : (J p).Nonempty) (hm : p ∈ s.tests.marked) :
    real w g (fun s => Common.ind (Won B good s)) Δ A s = 0 := by
  induction A generalizing s with
  | ret _ => exact (real_ret w g).trans (Common.ind_neg h)
  | draw q k ih => rw [real_draw, mean_congr _ fun b _ => ih b s h hm, mean_const]
  | ask x k ih =>
    cases x with
    | test t => exact ih _ { s with tests := step (fun _ => t) Δ s.tests } h (marked_step _ _ _ hm)
    | pass h' r S =>
      refine ih () (passed s h' r S) (fun ⟨e, he, a, b⟩ => ?_) (by rwa [passed_tests])
      rcases mem_passed he with he | ⟨c, e1, -, e2⟩
      · exact h ⟨e, he, a, b⟩
      · exact (hs _ _ _ _ e.2 c e2 (e1 ▸ a)).2.2 p hp hm
    | look h' x => exact ih _ { s with looks := (h', ⟨x, g (.inr x)⟩) :: s.looks } h hm
    | _ => exact ih _ s h hm

/-- The size of a cell in which all columns of `J` are known. -/
def least (J : N.Pair → Finset (Fin N.n)) : ℕ := ∏ p, ∏ c, if c ∈ J p then 1 else 2 ^ N.b

theorem card_known {s : Tests N} (h : ∀ p, J p ⊆ s.known p) : #(cell J s.fits) = least J := by
  rw [card_cell]
  refine prod_congr (by congr) fun p _ => prod_congr rfl fun c _ => ?_
  split_ifs with hc
  exacts [(mem_filter.1 (h p hc)).2, Fintype.card_fin _]

theorem core (hs : Serves J sel good) (Δ : N.Pair → N.Row) (A : Player N W V Y) (s : Book N Y) (l : Log Y)
    (logged : ∀ e ∈ s.looks, sel e.1 e.2.1 → e.2 ∈ l) (won : Won B good s → #(cell J s.tests.fits) ≤ least J ∧ Found B l) :
    ∑ δ ∈ cell J s.tests.fits, real w g (fun s => Common.ind (Won B good s)) (mix J δ Δ) A s ≤
      least J * side J sel w g (fun l => Common.ind (Found B l)) Δ A s.tests l := by
  have done (A : Player N W V Y) (s : Book N Y) (l : Log Y) (h : #(cell J s.tests.fits) ≤ least J ∧ Found B l) :
      ∑ δ ∈ cell J s.tests.fits, real w g (fun s => Common.ind (Won B good s)) (mix J δ Δ) A s ≤
        least J * side J sel w g (fun l => Common.ind (Found B l)) Δ A s.tests l := by
    refine (sum_le_card_nsmul _ _ 1 fun δ _ => mean_le_one _ fun _ => Common.ind_le_one _).trans ?_
    rw [nsmul_one]
    exact (Nat.cast_le.2 h.1).trans (le_mul_of_one_le_right' (side_found J sel w g B Δ _ _ l h.2))
  induction A generalizing s l with
  | ret _ =>
    by_cases h : Won B good s
    · exact done _ s l (won h)
    · exact (sum_eq_zero fun δ _ => (real_ret w g).trans (Common.ind_neg h)).trans_le zero_le
  | draw q k ih =>
    simp only [real_draw, side_draw]
    rw [← mean_sum, ← mean_mul]
    exact mean_mono _ fun b _ => ih b s l logged won
  | ask x k ih =>
    by_cases h : Won B good s
    · exact done _ s l (won h)
    cases x with
    | other z => exact ih _ s l logged won
    | ask x => exact ih _ s l logged won
    | data => exact ih _ s l logged won
    | look h' x =>
      rw [side_look]
      refine ih _ { s with looks := (h', ⟨x, g (.inr x)⟩) :: s.looks } _ (fun e he a => ?_) fun c => absurd c h
      rcases List.mem_cons.1 he with rfl | he
      · rw [if_pos a]; exact List.mem_cons_self
      · split_ifs
        exacts [List.mem_cons_of_mem _ (logged e he a), logged e he a]
    | test t =>
      refine (sum_test J (fun _ => t) (fun δ u => real w g (fun s => Common.ind (Won B good s)) (mix J δ Δ)
        (k (u.verdicts.headD false)) { s with tests := u }) fun e δ =>
          real_dead w g B hs _ _ _ h e (Set.mem_insert _ _)).trans_le ?_
      exact ih _ { s with tests := stepOff J (fun _ => t) Δ s.tests } l logged fun c => absurd c h
    | «show» p =>
      by_cases hm : p ∈ s.tests.marked
      · by_cases e : (J p).Nonempty
        · exact (sum_eq_zero fun δ _ => real_dead w g B hs _ _ _ h e hm).trans_le zero_le
        · refine le_of_eq_of_le (sum_congr rfl fun δ _ => ?_) (ih (if p ∈ s.tests.marked then some (Δ p) else none) s l logged won)
          rw [← mix_apart J e δ Δ]; rfl
      · refine le_of_eq_of_le (sum_congr rfl fun δ _ => ?_) (ih (if p ∈ s.tests.marked then some (Δ p) else none) s l logged won)
        rw [real_show, if_neg hm, if_neg hm]
    | pass h' r S =>
      have := ih () (passed s h' r S) l (by rwa [passed_looks]) fun ⟨e, he, a, b⟩ => by
        rcases mem_passed he with he | ⟨c, e1, e0, e2⟩
        · exact absurd ⟨e, he, a, b⟩ h
        · obtain ⟨k1, k2, -⟩ := hs _ _ _ _ e.2 c e2 (e1 ▸ a)
          rw [passed_tests]
          exact ⟨(card_known k2).le, _, logged _ e0 k1, b⟩
      rw [passed_tests] at this
      exact this

end Glaze.Families

end
