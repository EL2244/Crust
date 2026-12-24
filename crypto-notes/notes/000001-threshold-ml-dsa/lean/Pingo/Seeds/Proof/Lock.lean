import Pingo.Seeds.Proof.LockFit
import Pingo.Seeds.Proof.Piece

/-! # Lemma 6 (d): the protocol and the simulator, call by call -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds Lock
open scoped ENNReal

variable {W F β : Type} {T f : ℕ} [Field F] [Fintype F] {π : Places T F} {ν : PMF F} {γ : ℝ≥0∞}
  {r : Record W π f} {b : Book W T F} {μ : PMF (Cell W T f → F)}

omit [Fintype F] in
lemma keyed_self {w : W} {x : F} (h : b.keys w = some x) : b.keyed w x = b := by
  rw [Book.keyed, ← h, update_eq_self]

lemma step_part (hT : 2 * f + 1 ≤ T) (h : Fit ν r b μ) (w : W) (j : Fin T) :
    Step (fun x ω r => step ω r x) simulate (Fit ν) β (.part w j) r b μ (excess ν (unif F)) := by
  cases hs : r.scene w with
  | none => exact Step.same (a := none) (fun ω _ => by simp [step, hs]) (by simp [simulate, h.scene, hs]) h
  | some s =>
    have hb : b.scene w = some ⟨s.corruptᶜ, s.term, s.delta = 0⟩ := by rw [h.scene, hs]; rfl
    by_cases ha : j ∉ s.corrupt ∧ j ∉ r.sent w
    swap
    · refine Step.same (a := none) (fun ω _ => by simp only [step, hs, Option.elim_some, if_neg ha]) ?_ h
      simp only [simulate, hb, Option.elim_some]
      exact if_neg (by rwa [mem_compl, h.parts])
    have real : ∀ ω, step ω r (.part w j) = (some (s.sends ω w j), sentBy r w j) := fun ω => by
      simp only [step, hs, Option.elim_some, if_pos ha, sentBy]
    have ha' : j ∈ s.corruptᶜ ∧ b.parts w j = none := by rwa [mem_compl, h.parts]
    by_cases hl : ∀ l ∈ s.corruptᶜ, l ≠ j → l ∈ r.sent w
    · have hl' : ∀ l ∈ s.corruptᶜ, l ≠ j → b.parts w l ≠ none := fun l m n => mt (h.parts w l).1 (not_not.2 (hl l m n))
      by_cases hz : s.delta = 0
      · cases hk : b.keys w with
        | some x =>
          refine Step.same (fun ω hω => by
            rw [real, h.last_value hT hs ha.1 ha.2 hl hz hω, h.fitsKey ω hω w s hs x hk]) ?_
            (h.noted_last hT hs ha.1 ha.2 hl hz hk)
          simp only [simulate, hb, Option.elim_some, if_pos ha', if_pos hl', if_pos hz, Book.draw, hk, PMF.pure_map,
            keyed_self hk]
        | none =>
          obtain ⟨U, d₀, sp, D₀, h₀⟩ := h.key_dir hT hs hk
          refine Step.fresh (fun ω => s.secret 0 w + keyL s w ω) (unif F) _ (fun x => some (s.term + x - b.earlier w))
            (fun _ => sentBy r w j) (fun x => (b.keyed w x).noted w j (s.term + x - b.earlier w))
            (D₀.redraw.fresh (by rw [h₀]; exact one_ne_zero) _)
            (fun ω hω => by rw [real, h.last_value hT hs ha.1 ha.2 hl hz hω, ← secret_eq]) ?_
            fun x => (h.keyed hs sp D₀ h₀ x).noted_last hT hs ha.1 ha.2 hl hz (keyed_keys.trans (if_pos rfl))
          simp only [simulate, hb, Option.elim_some, if_pos ha', if_pos hl', if_pos hz, Book.draw, hk, Option.elim_none]
      · have e : ∃ U : Sets T f, Hidden s.corrupt U := (exists_hidden hT s.few ha.1).imp fun _ => And.left
        have nc : ¬ Closed r w := by
          rintro ⟨s', e', m⟩
          obtain rfl := Option.some.inj (hs.symm.trans e')
          exact ha.2 (m ha'.1)
        obtain ⟨d₀, D₀⟩ := h.free (w, .inr (.inl e.choose)) ⟨nc, fun s' e' => by
          obtain rfl := Option.some.inj (hs.symm.trans e')
          exact ⟨e, rfl⟩⟩
        have h₀ : partL s w j d₀ ≠ 0 := by
          rw [D₀.last_value hT hs ha.1 hl, D₀.keyL_eq, keyL_single_other (by simp), zero_add, blindL_apply,
            sum_eq_single e.choose]
          · rwa [if_pos e.choose_spec, D₀.unit (w, .inr (.inl _)) nc, Pi.single_eq_same, one_mul]
          · intro U _ hU
            rw [D₀.unit (w, .inr (.inl _)) nc, Pi.single_eq_of_ne (by simpa using hU), ite_self]
          · simp
        refine Step.fresh (fun ω => s.sends 0 w j + partL s w j ω) (unif F) _ some (fun _ => sentBy r w j) (b.noted w j)
          (D₀.redraw.fresh h₀ _) (fun ω _ => by rw [real, ← sends_eq]) ?_
          (h.noted_move hs ha.1 D₀ h₀ (not_not.2 ⟨s, hs, fun l m => mem_sentBy.2 ?_⟩))
        · simp only [simulate, hb, Option.elim_some, if_pos ha', if_pos hl', if_neg hz]
          conv_rhs => rw [← unif_map_equiv (Equiv.subRight (b.earlier w)), PMF.map_comp]
          rfl
        · by_cases c : l = j
          · exact .inr ⟨rfl, c⟩
          · exact .inl (hl l m c)
    · have hl' : ¬ ∀ l ∈ s.corruptᶜ, l ≠ j → b.parts w l ≠ none := fun c =>
        hl fun l m n => not_not.1 (mt (h.parts w l).2 (c l m n))
      obtain ⟨l, m, n, o⟩ : ∃ l ∈ s.corruptᶜ, l ≠ j ∧ l ∉ r.sent w := by
        by_contra c
        exact hl fun l m n => by_contra fun o => c ⟨l, m, n, o⟩
      obtain ⟨x, y, lt, hx, hy, hxy⟩ : ∃ x y : Fin T, x < y ∧ (x ∉ s.corrupt ∧ x ∉ r.sent w) ∧
          (y ∉ s.corrupt ∧ y ∉ r.sent w) ∧ (x = j ∨ y = j) := by
        rcases lt_or_gt_of_ne n with c | c
        · exact ⟨l, j, c, ⟨mem_compl.1 m, o⟩, ha, .inr rfl⟩
        · exact ⟨j, l, c, ha, ⟨mem_compl.1 m, o⟩, .inl rfl⟩
      obtain ⟨d₀, D₀⟩ := h.free (w, .inr (.inr (x, y))) ⟨hx.2, hy.2⟩
      have h₀ : partL s w j d₀ ≠ 0 := by
        rw [D₀.plain _ rfl]
        exact partL_single_self s w lt hx.1 hy.1 hxy
      refine Step.fresh (fun ω => s.sends 0 w j + partL s w j ω) (unif F) _ some (fun _ => sentBy r w j) (b.noted w j)
        (D₀.redraw.fresh h₀ _) (fun ω _ => by rw [real, ← sends_eq]) ?_ (h.noted_move hs ha.1 D₀ h₀ fun c => ?_)
      · simp only [simulate, hb, Option.elim_some, if_pos ha', if_neg hl']
      · exact hxy.elim (fun e => c.1 (mem_sentBy.2 (.inr ⟨rfl, e⟩))) fun e => c.2 (mem_sentBy.2 (.inr ⟨rfl, e⟩))

lemma step_key (hT : 2 * f + 1 ≤ T) (h : Fit ν r b μ) (w : W) :
    Step (fun x ω r => step ω r x) simulate (Fit ν) β (.key w) r b μ (excess ν (unif F)) := by
  cases hs : r.scene w with
  | none => exact Step.same (a := none) (fun ω _ => by simp [step, hs]) (by simp [simulate, h.scene, hs]) h
  | some s =>
    have hb : b.scene w ≠ none := by simp [h.scene, hs]
    cases hk : b.keys w with
    | some x =>
      refine Step.same (a := some x) (fun ω hω => by simp [step, hs, h.fitsKey ω hω w s hs x hk]) ?_ h
      simp only [simulate, if_neg hb, Book.draw, hk, Option.elim_some, PMF.pure_map, keyed_self hk]
    | none =>
      obtain ⟨U, d₀, sp, D₀, h₀⟩ := h.key_dir hT hs hk
      refine Step.fresh (fun ω => s.secret 0 w + keyL s w ω) (unif F) _ some (fun _ => r) (b.keyed w)
        (D₀.redraw.fresh (by rw [h₀]; exact one_ne_zero) _) (fun ω _ => by simp [step, hs, ← secret_eq]) ?_
        (h.keyed hs sp D₀ h₀)
      simp only [simulate, if_neg hb, Book.draw, hk, Option.elim_none]

lemma step_test (hT : 2 * f + 1 ≤ T) (hν : ∀ x, ν x ≤ γ) (h : Fit ν r b μ) (w : W) (x : F) :
    Step (fun x ω r => step ω r x) simulate (Fit ν) β (.test w x) r b μ γ := by
  cases hs : r.scene w with
  | none => exact Step.same (a := none) (fun ω _ => by simp [step, hs]) (by simp [simulate, (h.unnamed w hs).2]) h
  | some s =>
    cases hk : b.keys w with
    | some y =>
      exact Step.same (a := if y = x then some x else none) (fun ω hω => by simp [step, hs, h.fitsKey ω hω w s hs y hk])
        (by simp [simulate, hk]) h
    | none =>
      obtain ⟨U, d₀, sp, D₀, h₀⟩ := h.key_dir hT hs hk
      exact Step.of_bad (a := none) _ (D₀.redraw.guess h₀ hν (s.secret 0 w) x)
        (fun ω _ c => by simp [step, hs, secret_eq s w ω, c]) (by simp [simulate, hk]) h

lemma step_name (h : Fit ν r b μ) (w : W) (s : Scene π f) :
    Step (fun x ω r => step ω r x) simulate (Fit ν) β (.name w s) r b μ 0 := by
  by_cases hw : r.scene w = none
  · exact Step.same (a := none) (fun ω _ => by simp only [step, if_pos hw])
      (by simp only [simulate, if_pos (show b.scene w = none by simp [h.scene, hw])]) (h.named hw s)
  · exact Step.same (a := none) (fun ω _ => by simp only [step, if_neg hw])
      (by simp only [simulate, if_neg (show b.scene w ≠ none by simpa [h.scene] using hw)]) h

lemma excess_lock {B α : Type} [Fintype W] [Fintype B] [Nonempty B] (fe : B → F) (hT : 2 * f + 1 ≤ T) {p : Call W π f → Bool}
    {δ : ℝ≥0∞} (hδ : ∀ x, x.shows → excess (piece fe) (unif F) ≤ (p x).toNat * δ) (hν : ∀ x, piece fe x ≤ γ)
    (A : Prog (Call W π f) (fun _ => Option F) α) {n m : ℕ} (hn : Law.Calls p A n) (hm : Law.Calls Call.tests A m) :
    excess ((real W π f fe).law A) ((simulated W π f).law A) ≤ n * δ + m * γ := by
  have start : Fit (π := π) (f := f) (W := W) (piece fe) ⟨fun _ => none, fun _ => ∅⟩
      ⟨fun _ => none, fun _ _ => none, fun _ => none⟩ ((unif (Cell W T f → B)).map (fe ∘ ·)) :=
    ⟨fun _ => rfl, fun _ _ => by simp, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun,
      fun c _ => ⟨_, fun _ _ => rfl, nofun, nofun, fun _ _ => rfl, redraw_start fe c⟩⟩
  have := excess_run (h := fun x ω r => step ω r x) (h' := simulate) (Fit := Fit (piece fe)) (p := p) (q := Call.tests)
    (δ := δ) (γ := γ) (fun x r b μ h => by
      cases x with
      | name w s => exact (step_name h w s).mono zero_le
      | part w j => exact (step_part hT h w j).mono ((hδ _ rfl).trans le_self_add)
      | key w => exact (step_key hT h w).mono ((hδ _ rfl).trans le_self_add)
      | test w x => exact (step_test hT hν h w x).mono (by simp [Call.tests]))
    (fun a _ => a) (fun a _ => a) (fun _ _ _ _ _ => rfl) A n m hn hm _ _ _ start
  convert this using 1
  congr 1
  · refine (PMF.bind_map _ _ _).trans ?_
    congr 1
    funext ω
    exact law_tape (h := fun x ω r => step ω r x) ω A _
  · exact PMF.pure_bind _ _

theorem near : Near := by
  intro W F B α T f _ _ _ _ _ π fe δ γ A n m hT hδ hγ hn hm
  have d0 : 0 ≤ δ := (statDist_nonneg _ _).trans hδ
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (hγ 0)
  rw [statDist_le_iff (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  exact excess_lock fe hT (fun x hx => by simpa [hx] using excess_le_ofReal hδ)
    (fun x => (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) g0).2 (hγ x)) A hn hm

theorem lockExact : Lock.Exact := by
  intro W F α T f _ _ _ π A hT hm
  refine eq_of_excess ?_
  simpa using excess_lock (γ := 1) (δ := 0) (p := fun _ => false) id hT (fun _ _ => by simp [piece, PMF.map_id])
    (fun x => PMF.coe_le_one _ _) A (calls_false A) hm

/-- With uniform pieces only the tests cost, however many parts and keys are asked for. -/
theorem lock_uniform {W F α : Type} {T f : ℕ} [Fintype W] [Field F] [Fintype F] (π : Places T F) (hT : 2 * f + 1 ≤ T)
    (A : Prog (Call W π f) (fun _ => Option F) α) {m : ℕ} (hm : Law.Calls Call.tests A m) :
    excess ((real W π f id).law A) ((simulated W π f).law A) ≤ m / Fintype.card F := by
  simpa [div_eq_mul_inv] using excess_lock (γ := (Fintype.card F : ℝ≥0∞)⁻¹) (δ := 0) (p := fun _ => false) id hT
    (fun _ _ => by simp [piece, PMF.map_id]) (fun x => by simp [piece, PMF.map_id]) A (calls_false A) hm

theorem nearPrime : NearPrime := by
  intro W α T f _ π A n m hT hn hm
  rw [div_eq_mul_one_div (m : ℝ)]
  refine near W _ _ α T f π reduced _ _ A n m hT fieldPiece.1 (fun x => ?_) hn hm
  simpa using ENNReal.toReal_mono (by simp) (fieldPiece.2 x)

end Pingo.Seeds.Proof
