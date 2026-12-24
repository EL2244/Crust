import HelpedWhiteout.Proof.PlanGame
import HelpedWhiteout.Proof.Base
import HelpedWhiteout.Proof.MacGuess
/-! # A tag between honest parties that was not sent passes by a guess alone -/
noncomputable section
namespace HelpedWhiteout.Plan
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type}

/-! ## Only tags and their tests read the cells of words -/
def isWord : Point G → Bool | .keyed _ (.word _) => true | _ => false
section Free
variable {Q : Type} {R : Q → Type} {c : Q → Bool}
theorem free_row {n : ℕ} {V : Type} [Zero V] {J : Finset (Fin n)} {f : Fin n → Prog Q R V} (h : ∀ j, Law.Calls c (f j) 0) :
    Law.Calls c (row J f) 0 := calls_row J h
theorem free_bind {β : Type} {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) 0 := calls_add h h'
theorem free_map {β : Type} {p : Prog Q R α} (f : α → β) (h : Law.Calls c p 0) : Law.Calls c (f <$> p) 0 :=
  free_bind (f := fun a => pure (f a)) h fun _ => trivial
end Free
theorem free_real (x : Hook G) (s : Secrets G) (a : ¬ Hook.isAsk x) (b : ¬ Hook.isCheck x) (t : ∀ u, x ≠ .tag u) :
    Law.Calls isWord (real x s) 0 := by
  have one (y : Point G) (h : isWord y = false) : Law.Calls isWord (call y : Prog (Point G) Point.Ans _) 0 := calls_call y (by simp [h])
  cases x with
  | ask => exact (a rfl).elim
  | check => exact (b rfl).elim
  | tag u => exact (t u rfl).elim
  | lend j β k => exact free_map _ (free_bind (one _ rfl) fun _ => free_bind (free_map _ (free_row fun _ => one _ rfl)) fun _ => trivial)
  | commit p i β k => exact fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
  | reveal => trivial
  | answer p i β rq sd =>
    refine free_bind (free_bind (free_row fun _ => one _ rfl) fun _ => calls_ite (free_map _
      (free_bind (one _ rfl) fun _ => free_bind (one _ rfl) fun _ => trivial)) trivial) ?_
    rintro (_ | ⟨ct, c⟩)
    · trivial
    · exact calls_ite (free_bind (free_bind (free_row fun _ => one _ rfl) fun _ => free_bind (free_row fun _ => one _ rfl) fun _ => trivial)
        fun _ => trivial) trivial

/-- The cell of a word between honest parties that was not sent. -/
def Unsent (l : List (Word G)) (z : Side G ⊕ Sessions.Point G) : Prop :=
  ∃ u, z = .inl (.cell (.word u)) ∧ ¬ Known (Cell.word u).ends ∧ u ∉ l
theorem cellOf_word (u : Word G) : cellOf (.word u) = call (Sum.inl (Side.cell (.word u))) := if_pos (.inr ⟨u, rfl⟩)
theorem free_own (l : List (Word G)) (x : Point G) (h : ¬ isWord x) : Law.Calls (Unsent l ·) (ownCall x) 0 := by
  cases x with
  | keyed k x =>
    cases x with
    | word u => exact (h rfl).elim
    | _ => exact calls_ite (calls_call _ (by simp [Unsent])) (calls_call _ (by simp [Unsent]))
  | _ => exact calls_call _ (by simp [Unsent])
theorem free_via (l : List (Word G)) {p : Prog (Point G) Point.Ans α} (h : Law.Calls isWord p 0) :
    Law.Calls (Unsent l ·) (p.via ownCall) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    exact free_bind (p := ownCall x) (free_own l x fun e => by simpa [e] using h.1) fun r => ih r (by simpa using h.2 r)
theorem free_ask (l : List (Word G)) (key) (x : Point G) : Law.Calls (Unsent l ·) (askCall key x) 0 := by
  cases x with
  | keyed k x =>
    simp only [askCall]
    split_ifs with h
    · refine calls_call _ (Bool.toNat_eq_zero.2 (decide_eq_false ?_)).le
      rintro ⟨u, e, n, -⟩; cases e; exact n h.1
    · exact calls_call _ (by simp [Unsent])
  | _ => exact calls_call _ (by simp [Unsent])
theorem free_host (l : List (Word G)) (x : Hook G) (s : Secrets G) (b : ¬ Hook.isCheck x) (t : ∀ u, x ≠ .tag u) :
    Law.Calls (Unsent l ·) (hiddenHost x s) 0 := by
  cases x with
  | ask y => exact free_map _ (free_ask l _ y)
  | _ => exact free_via l (free_real _ s (by simp [Hook.isAsk]) b t)

/-! ## The two hosts -/
/-- The host with hidden keys under strict tags. -/
def sharpHost (x : Hook G) (t : List (Word G) × Secrets G) : OnBoth G (x.Ans × List (Word G) × Secrets G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (strictly x t.1).serve hiddenHost t.2
theorem host_tag (u : Word G) (s : Secrets G) : hiddenHost (.tag u) s = (·, s) <$> call (Sum.inl (Side.cell (.word u))) := by
  rw [← cellOf_word]; exact (Common.via_map ..).trans (congrArg _ (via_call ..))
theorem host_check (u : Word G) (v) (s : Secrets G) :
    hiddenHost (.check u v) s = (fun y : Tag => (y = v, s)) <$> call (Sum.inl (Side.cell (.word u))) := by
  rw [← cellOf_word]; exact (Common.via_map ..).trans (congrArg _ (via_call ..))
theorem sharp_tag (u : Word G) (t : List (Word G) × Secrets G) :
    sharpHost (.tag u) t = (·, u :: t.1, t.2) <$> call (Sum.inl (Side.cell (.word u))) := by
  simp only [sharpHost, strictly, serve_map, serve_call, host_tag, Functor.map_map]
theorem sharp_check (u : Word G) (v) (t : List (Word G) × Secrets G) : sharpHost (.check u v) t =
    (fun y : Tag => (y = v ∧ (¬ Known (Cell.word u).ends → u ∈ t.1), t)) <$> call (Sum.inl (Side.cell (.word u))) := by
  simp only [sharpHost, strictly, serve_map, serve_call, host_check, Functor.map_map]
theorem sharp_other (x : Hook G) (t : List (Word G) × Secrets G) (b : ¬ Hook.isCheck x) (n : ∀ u, x ≠ .tag u) :
    sharpHost x t = (fun r => (r.1, t.1, r.2)) <$> hiddenHost x t.2 := by
  cases x with
  | check => exact (b rfl).elim
  | tag u => exact (n u rfl).elim
  | _ => simp only [sharpHost, strictly, serve_map, serve_call, Functor.map_map]
theorem sharp_step (x : Hook G) (t : List (Word G) × Secrets G) : Alike hiddenHost sharpHost Prod.snd (Unsent ·.1) x t ∨ Hook.isCheck x ∧
    Guess (laws Side.law Sessions.Point.law) hiddenHost sharpHost Prod.snd (Unsent ·.1) (Fintype.card Tag : ℝ≥0∞)⁻¹ x t := by
  by_cases n : ∃ u, x = .tag u
  · obtain ⟨u, rfl⟩ := n
    refine .inl ⟨by rw [sharp_tag, host_tag]; rfl, (Unsent (u :: t.1) ·), ?_⟩
    rw [sharp_tag]
    exact ⟨⟨by simp [Unsent], fun _ => trivial⟩, fun y z ⟨w, e, a, b⟩ => ⟨⟨w, e, a, fun m => b (.tail _ m)⟩, decide_eq_true ⟨w, e, a, b⟩⟩⟩
  by_cases b : Hook.isCheck x
  · obtain ⟨u, v, rfl⟩ : ∃ u v, x = .check u v := by cases x <;> simp [Hook.isCheck] at b ⊢
    by_cases e : ¬ Known (Cell.word u).ends → u ∈ t.1
    · refine .inl ⟨by rw [sharp_check, host_check, eq_true e]; simp only [and_true]; rfl, (Unsent t.1 ·), ?_⟩
      rw [sharp_check]
      exact ⟨⟨by simpa [Unsent] using e, fun _ => trivial⟩, fun y z hz => ⟨hz, decide_eq_true hz⟩⟩
    · refine .inr ⟨rfl, .inl (.cell (.word u)), (· = v), False, ⟨u, rfl, Classical.not_imp.1 e⟩, host_check .., ?_, mean_guess v fun _ h => h⟩
      rw [sharp_check, eq_false e]; simp only [and_false]
  · have e := sharp_other x t b (not_exists.1 n)
    refine .inl ⟨by rw [e, Functor.map_map]; exact (id_map _).symm, (Unsent t.1 ·), ?_⟩
    rw [e]
    exact ⟨free_map _ (free_host t.1 x t.2 b (not_exists.1 n)), leaves_map _ fun r z hz => ⟨hz, decide_eq_true hz⟩⟩
theorem tags : Tags := fun G B n c => by
  have card : (Fintype.card Tag : ℝ) = 2 ^ 256 := by simp; norm_num
  unfold hidden
  rw [chance_on, chance_on, ← card]
  refine toReal_guess (PMF.apply_ne_top _ _) Fintype.card_pos ?_
  refine (bind_true _ _).trans_le (le_of_le_of_eq (mean_mono _ fun y _ => ?_) ((mean_add_const ..).trans
    (congrArg (· + _) (bind_true ..).symm)))
  refine (guess_run sharp_step (fun b _ => pure b) (B y.1) n ([], y.2) _ (c _) fun _ _ => rfl).trans (le_of_eq ?_)
  congr 3
  show _ = (strict B y.1).serve hiddenHost y.2 >>= fun r => pure r.1
  rw [strict, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]; rfl
end HelpedWhiteout.Plan
