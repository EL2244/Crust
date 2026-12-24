import Pingo.Seeds.Proof.Forms
import Pingo.Seeds.Proof.Redraw

/-! # Lemma 6 (d): what is known of the streams after a run

The streams fit all parts and keys that were shown. One piece of each key that was not shown, one piece of each blind under
a label that has not closed, and each pad of two signers that have not sent may be drawn again. -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds Lock
open scoped ENNReal

variable {W F : Type} {T f : ℕ} [Field F] {π : Places T F}

/-- The chosen hidden set without the keeper. -/
def IsSpot (s : Scene π f) (U : Sets T f) : Prop := ∃ h : ∃ U : Sets T f, Hidden s.corrupt U ∧ s.keeper ∉ U.1, U = h.choose
/-- The chosen hidden set. -/
def IsStar (s : Scene π f) (U : Sets T f) : Prop := ∃ h : ∃ U : Sets T f, Hidden s.corrupt U, U = h.choose

def Closed (r : Record W π f) (w : W) : Prop := ∃ s, r.scene w = some s ∧ s.corruptᶜ ⊆ r.sent w

/-- The cells at which each direction is a unit vector. -/
def Opn (r : Record W π f) : Cell W T f → Prop
  | (_, .inl _) => True
  | (w, .inr (.inl _)) => ¬ Closed r w
  | (w, .inr (.inr p)) => p.1 ∉ r.sent w ∧ p.2 ∉ r.sent w

/-- The cells that may be drawn again. -/
def Free (r : Record W π f) (b : Book W T F) : Cell W T f → Prop
  | (w, .inl U) => ∀ s, r.scene w = some s → IsSpot s U ∧ b.keys w = none
  | (w, .inr (.inl U)) => ¬ Closed r w ∧ ∀ s, r.scene w = some s → IsStar s U
  | (w, .inr (.inr p)) => p.1 ∉ r.sent w ∧ p.2 ∉ r.sent w

lemma Free.opn {r : Record W π f} {b : Book W T F} {c : Cell W T f} (h : Free r b c) : Opn r c := by
  obtain ⟨w, U | U | p⟩ := c
  · trivial
  · exact h.1
  · exact h

structure Dir (ν : PMF F) (r : Record W π f) (b : Book W T F) (μ : PMF (Cell W T f → F)) (c : Cell W T f)
    (d : Cell W T f → F) : Prop where
  unit : ∀ c', Opn r c' → d c' = (Pi.single c 1 : Cell W T f → F) c'
  keys : ∀ w s, r.scene w = some s → b.keys w ≠ none → keyL s w d = 0
  parts : ∀ w s, r.scene w = some s → ∀ j ∈ r.sent w, partL s w j d = 0
  plain : ∀ p, c.2 = .inr (.inr p) → d = Pi.single c 1
  redraw : Redraw ν μ c d

structure Fit (ν : PMF F) (r : Record W π f) (b : Book W T F) (μ : PMF (Cell W T f → F)) : Prop where
  scene : ∀ w, b.scene w = (r.scene w).map fun s => ⟨s.corruptᶜ, s.term, s.delta = 0⟩
  parts : ∀ w j, b.parts w j = none ↔ j ∉ r.sent w
  unnamed : ∀ w, r.scene w = none → r.sent w = ∅ ∧ b.keys w = none
  honest : ∀ w s, r.scene w = some s → ∀ j ∈ r.sent w, j ∉ s.corrupt
  known : ∀ w s, r.scene w = some s → s.keeper ∈ s.corrupt → b.keys w ≠ none
  fitsPart : ∀ ω ∈ μ.support, ∀ w s, r.scene w = some s → ∀ j a, b.parts w j = some a → s.sends ω w j = a
  fitsKey : ∀ ω ∈ μ.support, ∀ w s, r.scene w = some s → ∀ x, b.keys w = some x → s.secret ω w = x
  free : ∀ c, Free r b c → ∃ d, Dir ν r b μ c d

variable {ν : PMF F} {r : Record W π f} {b : Book W T F} {μ : PMF (Cell W T f → F)} {w : W} {s : Scene π f}
  {c c₀ : Cell W T f} {d d₀ : Cell W T f → F} {j : Fin T}

/-- The record after signer `j` has sent. -/
def sentBy (r : Record W π f) (w : W) (j : Fin T) : Record W π f := { r with sent := update r.sent w (insert j (r.sent w)) }

lemma mem_sentBy {w' : W} {l : Fin T} : l ∈ (sentBy r w j).sent w' ↔ l ∈ r.sent w' ∨ w' = w ∧ l = j := by
  by_cases e : w' = w
  · subst e; simp [sentBy, or_comm]
  · simp [sentBy, e]

lemma noted_parts {w' : W} {l : Fin T} {a : F} :
    (b.noted w j a).parts w' l = if w' = w ∧ l = j then some a else b.parts w' l := by
  by_cases e : w' = w
  · subst e; simp [Book.noted, update_apply]
  · simp [Book.noted, e]

lemma keyed_keys {w' : W} {x : F} : (b.keyed w x).keys w' = if w' = w then some x else b.keys w' := by
  simp [Book.keyed, update_apply]

lemma closed_sentBy {w' : W} (h : Closed r w') : Closed (sentBy r w j) w' := by
  obtain ⟨s, a, e⟩ := h
  exact ⟨s, a, fun l hl => mem_sentBy.2 (.inl (e hl))⟩

lemma opn_sentBy (h : Opn (sentBy r w j) c) : Opn r c := by
  obtain ⟨w, U | U | p⟩ := c
  · trivial
  · exact fun e => h (closed_sentBy e)
  · exact ⟨fun e => h.1 (mem_sentBy.2 (.inl e)), fun e => h.2 (mem_sentBy.2 (.inl e))⟩

lemma free_sentBy {a : F} (h : Free (sentBy r w j) (b.noted w j a) c) : Free r b c := by
  obtain ⟨w, U | U | p⟩ := c
  · exact h
  · exact ⟨fun e => h.1 (closed_sentBy e), h.2⟩
  · exact ⟨fun e => h.1 (mem_sentBy.2 (.inl e)), fun e => h.2 (mem_sentBy.2 (.inl e))⟩

lemma Dir.keyL_eq (h : Dir ν r b μ c d) (s : Scene π f) (w : W) : keyL s w d = keyL s w (Pi.single c 1) := by
  simp only [keyL_apply, h.unit (w, .inl _) trivial]

lemma keyL_single_self {U : Sets T f} (h : IsSpot s U) : keyL s w (Pi.single ((w, .inl U) : Cell W T f) 1) = 1 := by
  obtain ⟨e, rfl⟩ := h
  rw [keyL_apply, sum_eq_single e.choose]
  · rw [if_pos e.choose_spec, Pi.single_eq_same]
  · intro U _ hU
    rw [Pi.single_eq_of_ne (by simpa using hU), ite_self]
  · simp

lemma keyL_single_other (h : ∀ U, c ≠ (w, .inl U)) : keyL s w (Pi.single c 1) = 0 := by
  rw [keyL_apply]
  exact sum_eq_zero fun U _ => by rw [Pi.single_eq_of_ne (h U).symm, ite_self]

/-- The sum of the parts in the book, when all honest signers but `j` have sent. -/
lemma Fit.sum_eq (h : Fit ν r b μ) (hs : r.scene w = some s) (hj : j ∉ r.sent w)
    (hl : ∀ l ∈ s.corruptᶜ, l ≠ j → l ∈ r.sent w) {g g' : Fin T → F} (e : ∀ l ∈ r.sent w, g l = g' l)
    (z : ∀ l ∉ r.sent w, g l = 0) : ∑ l, g l = ∑ l ∈ s.corruptᶜ.erase j, g' l := by
  rw [← sum_subset (subset_univ (s.corruptᶜ.erase j)) fun l _ c => z l fun m =>
    c (mem_erase.2 ⟨by rintro rfl; exact hj m, mem_compl.2 (h.honest w s hs l m)⟩)]
  exact sum_congr rfl fun l m => e l (hl l (mem_of_mem_erase m) (ne_of_mem_erase m))

lemma Fit.last_value (h : Fit ν r b μ) (hT : 2 * f + 1 ≤ T) (hs : r.scene w = some s) (hc : j ∉ s.corrupt)
    (hj : j ∉ r.sent w) (hl : ∀ l ∈ s.corruptᶜ, l ≠ j → l ∈ r.sent w) (hz : s.delta = 0) {ω : Cell W T f → F}
    (hω : ω ∈ μ.support) : s.sends ω w j = s.term + s.secret ω w - b.earlier w := by
  have e := closing W F T f π s ω w hT
  rw [← add_sum_erase _ _ (mem_compl.2 hc), hz, mul_zero, add_zero] at e
  rw [Book.earlier, h.sum_eq hs hj hl (g' := fun l => s.sends ω w l), ← e, add_sub_cancel_right]
  · intro l m
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mt (h.parts w l).1 (not_not.2 m))
    rw [ha, h.fitsPart ω hω w s hs l a ha]
    rfl
  · intro l m
    rw [(h.parts w l).2 m]
    rfl

lemma Dir.last_value (h : Dir ν r b μ c d) (hT : 2 * f + 1 ≤ T) (hs : r.scene w = some s) (hc : j ∉ s.corrupt)
    (hl : ∀ l ∈ s.corruptᶜ, l ≠ j → l ∈ r.sent w) :
    partL s w j d = keyL s w d + value ((blank s).blinds d w) * s.delta := by
  rw [← sum_partL s w hT, ← add_sum_erase _ _ (mem_compl.2 hc), sum_eq_zero, add_zero]
  exact fun l m => h.parts w s hs l (hl l (mem_of_mem_erase m) (ne_of_mem_erase m))

/-- What stays true when a part is noted. -/
lemma Fit.noted (h : Fit ν r b μ) (hs : r.scene w = some s) (hc : j ∉ s.corrupt) {a : F} {μ' : PMF (Cell W T f → F)}
    (new : ∀ ω ∈ μ'.support, s.sends ω w j = a)
    (old : ∀ ω' ∈ μ'.support, ∃ ω ∈ μ.support, ∀ w s, r.scene w = some s →
      (∀ l ∈ r.sent w, s.sends ω' w l = s.sends ω w l) ∧ (b.keys w ≠ none → s.secret ω' w = s.secret ω w))
    (free : ∀ c, Free (sentBy r w j) (b.noted w j a) c → ∃ d, Dir ν (sentBy r w j) (b.noted w j a) μ' c d) :
    Fit ν (sentBy r w j) (b.noted w j a) μ' := by
  refine ⟨h.scene, fun w' l => ?_, fun w' e => ⟨?_, (h.unnamed w' e).2⟩, fun w' s' e l m => ?_, h.known,
    fun ω hω w' s' e l a' m => ?_, fun ω hω w' s' e x m => ?_, free⟩
  · rw [noted_parts, mem_sentBy, not_or, ← h.parts]
    split_ifs with c <;> simp [c]
  · refine eq_empty_of_forall_notMem fun l m => ?_
    rcases mem_sentBy.1 m with m | ⟨rfl, rfl⟩
    · simp [(h.unnamed w' e).1] at m
    · exact Option.some_ne_none _ (hs.symm.trans e)
  · rcases mem_sentBy.1 m with m | ⟨rfl, rfl⟩
    · exact h.honest w' s' e l m
    · obtain rfl := Option.some.inj (hs.symm.trans e)
      exact hc
  · rw [noted_parts] at m
    split_ifs at m with c
    · obtain ⟨rfl, rfl⟩ := c
      obtain rfl := Option.some.inj (hs.symm.trans e)
      exact (new ω hω).trans (Option.some.inj m)
    · obtain ⟨ω₀, h₀, k⟩ := old ω hω
      rw [(k w' s' e).1 l (not_not.1 (mt (h.parts w' l).2 (by simp [m])))]
      exact h.fitsPart ω₀ h₀ w' s' e l a' m
  · obtain ⟨ω₀, h₀, k⟩ := old ω hω
    have m' : b.keys w' = some x := m
    rw [(k w' s' e).2 (by simp [m'])]
    exact h.fitsKey ω₀ h₀ w' s' e x m'

/-- The last part under a label with `Δ = 0` and a key in the book shows nothing new. -/
lemma Fit.noted_last (h : Fit ν r b μ) (hT : 2 * f + 1 ≤ T) (hs : r.scene w = some s) (hc : j ∉ s.corrupt)
    (hj : j ∉ r.sent w) (hl : ∀ l ∈ s.corruptᶜ, l ≠ j → l ∈ r.sent w) (hz : s.delta = 0) {x : F} (hx : b.keys w = some x) :
    Fit ν (sentBy r w j) (b.noted w j (s.term + x - b.earlier w)) μ := by
  refine h.noted hs hc (fun ω hω => by rw [h.last_value hT hs hc hj hl hz hω, h.fitsKey ω hω w s hs x hx])
    (fun ω hω => ⟨ω, hω, fun _ _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩) fun c hf => ?_
  obtain ⟨d, D⟩ := h.free c (free_sentBy hf)
  refine ⟨d, fun c' o => D.unit c' (opn_sentBy o), D.keys, fun w' s' e l m => ?_, D.plain, D.redraw⟩
  rcases mem_sentBy.1 m with m | ⟨rfl, rfl⟩
  · exact D.parts w' s' e l m
  · obtain rfl := Option.some.inj (hs.symm.trans e)
    rw [D.last_value hT hs hc hl, hz, mul_zero, add_zero, D.keys _ _ hs (by simp [hx])]

/-- A part that uses up the cell `c₀`. -/
lemma Fit.noted_move (h : Fit ν r b μ) (hs : r.scene w = some s) (hc : j ∉ s.corrupt) (D₀ : Dir ν r b μ c₀ d₀)
    (h₀ : partL s w j d₀ ≠ 0) (ho : ¬ Opn (sentBy r w j) c₀) (a : F) :
    Fit ν (sentBy r w j) (b.noted w j a) (μ.map (move (partL s w j) d₀ (s.sends 0 w j) a)) := by
  refine h.noted hs hc (fun ω hω => ?_) (fun ω hω => ?_) fun c hf => ?_
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
    rw [sends_eq, move_value h₀]
  · obtain ⟨ω₀, hω₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
    refine ⟨ω₀, hω₀, fun w' s' e => ⟨fun l m => ?_, fun m => ?_⟩⟩
    · rw [sends_eq, move_keeps (D₀.parts w' s' e l m), ← sends_eq]
    · rw [secret_eq, move_keeps (D₀.keys w' s' e m), ← secret_eq]
  · obtain ⟨d, D⟩ := h.free c (free_sentBy hf)
    have z : ∀ c', Opn (sentBy r w j) c' → d₀ c' = 0 := fun c' o => by
      rw [D₀.unit c' (opn_sentBy o), Pi.single_eq_of_ne (by rintro rfl; exact ho o)]
    refine ⟨bend (partL s w j) d₀ d, fun c' o => by rw [bend_apply (z c' o), D.unit c' (opn_sentBy o)],
      fun w' s' e m => bend_keeps (D.keys w' s' e m) (D₀.keys w' s' e m), fun w' s' e l m => ?_, fun p e => ?_,
      D.redraw.keep (z c hf.opn) _ _ _⟩
    · rcases mem_sentBy.1 m with m | ⟨rfl, rfl⟩
      · exact bend_keeps (D.parts w' s' e l m) (D₀.parts w' s' e l m)
      · obtain rfl := Option.some.inj (hs.symm.trans e)
        exact bend_value h₀ d
    · obtain ⟨w', q⟩ := c
      obtain rfl : q = .inr (.inr p) := e
      rw [D.plain p rfl]
      refine bend_of_zero (partL_single_other s w ?_)
      rintro rfl
      exact ⟨fun e => hf.1 (mem_sentBy.2 (.inr ⟨rfl, e⟩)), fun e => hf.2 (mem_sentBy.2 (.inr ⟨rfl, e⟩))⟩

/-- A key that is not in the book has a direction that moves it by one. -/
lemma Fit.key_dir (h : Fit ν r b μ) (hT : 2 * f + 1 ≤ T) (hs : r.scene w = some s) (hk : b.keys w = none) :
    ∃ U d₀, IsSpot s U ∧ Dir ν r b μ (w, .inl U) d₀ ∧ keyL s w d₀ = 1 := by
  have e := exists_hidden hT s.few fun c => h.known w s hs c hk
  have sp : IsSpot s e.choose := ⟨e, rfl⟩
  obtain ⟨d, D⟩ := h.free (w, .inl e.choose) fun s' hs' => by
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    exact ⟨sp, hk⟩
  exact ⟨_, d, sp, D, (D.keyL_eq s w).trans (keyL_single_self sp)⟩

/-- A key is drawn. -/
lemma Fit.keyed (h : Fit ν r b μ) (hs : r.scene w = some s) {U : Sets T f} (sp : IsSpot s U)
    (D₀ : Dir ν r b μ (w, .inl U) d₀) (h₀ : keyL s w d₀ = 1) (x : F) :
    Fit ν r (b.keyed w x) (μ.map (move (keyL s w) d₀ (s.secret 0 w) x)) := by
  have h₁ : keyL s w d₀ ≠ 0 := by rw [h₀]; exact one_ne_zero
  refine ⟨h.scene, h.parts, fun w' e => ⟨(h.unnamed w' e).1, ?_⟩, h.honest, fun w' s' e m => ?_,
    fun ω hω w' s' e l a m => ?_, fun ω hω w' s' e y m => ?_, fun c hf => ?_⟩
  · rw [keyed_keys, if_neg (by rintro rfl; exact Option.some_ne_none _ (hs.symm.trans e)), (h.unnamed w' e).2]
  · rw [keyed_keys]
    split_ifs
    · simp
    · exact h.known w' s' e m
  · obtain ⟨ω₀, hω₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
    have m' : b.parts w' l = some a := m
    rw [sends_eq, move_keeps (D₀.parts w' s' e l (not_not.1 (mt (h.parts w' l).2 (by simp [m'])))), ← sends_eq]
    exact h.fitsPart ω₀ hω₀ w' s' e l a m'
  · obtain ⟨ω₀, hω₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
    rw [keyed_keys] at m
    split_ifs at m with c
    · subst c
      obtain rfl := Option.some.inj (hs.symm.trans e)
      rw [secret_eq, move_value h₁]
      exact Option.some.inj m
    · rw [secret_eq, move_keeps (D₀.keys w' s' e (by simp [m])), ← secret_eq]
      exact h.fitsKey ω₀ hω₀ w' s' e y m
  · have ne : ∀ U', c ≠ (w, .inl U') := by
      rintro U' rfl
      simpa [keyed_keys] using (hf s hs).2
    have hf' : Free r b c := by
      obtain ⟨w', U' | U' | p⟩ := c
      · refine fun s' e => ⟨(hf s' e).1, ?_⟩
        have := (hf s' e).2
        rwa [keyed_keys, if_neg (by rintro rfl; exact ne U' rfl)] at this
      · exact hf
      · exact hf
    obtain ⟨d, D⟩ := h.free c hf'
    have z : keyL s w d = 0 := (D.keyL_eq s w).trans (keyL_single_other ne)
    refine ⟨d, D.unit, fun w' s' e m => ?_, D.parts, D.plain, ?_⟩
    · rw [keyed_keys] at m
      split_ifs at m with c
      · subst c
        obtain rfl := Option.some.inj (hs.symm.trans e)
        exact z
      · exact D.keys w' s' e m
    · have := D.redraw.keep (d₀ := d₀) (by rw [D₀.unit c hf'.opn, Pi.single_eq_of_ne (ne U)]) (keyL s w) (s.secret 0 w) x
      rwa [bend_of_zero z] at this

/-- A label is named. -/
lemma Fit.named (h : Fit ν r b μ) (hw : r.scene w = none) (s : Scene π f) :
    Fit ν { r with scene := update r.scene w (some s) } { b with
      scene := update b.scene w (some ⟨s.corruptᶜ, s.term, s.delta = 0⟩)
      keys := update b.keys w (if s.keeper ∈ s.corrupt then some (value (without s.keeper s.key)) else none) } μ := by
  have split : ∀ w' s', update r.scene w (some s) w' = some s' → w' = w ∧ s' = s ∨ w' ≠ w ∧ r.scene w' = some s' := by
    intro w' s' e
    by_cases c : w' = w
    · subst c
      rw [update_self] at e
      exact .inl ⟨rfl, (Option.some.inj e).symm⟩
    · rw [update_of_ne c] at e
      exact .inr ⟨c, e⟩
  have ne : ∀ w' s', r.scene w' = some s' → w' ≠ w := by
    rintro w' s' e rfl
    exact Option.some_ne_none _ (e.symm.trans hw)
  have cl : ∀ w', Closed r w' → Closed { r with scene := update r.scene w (some s) } w' := by
    rintro w' ⟨s', e, m⟩
    exact ⟨s', (update_of_ne (ne w' s' e) _ _).trans e, m⟩
  refine ⟨fun w' => ?_, h.parts, fun w' e => ?_, fun w' s' e l m => ?_, fun w' s' e m => ?_,
    fun ω hω w' s' e l a m => ?_, fun ω hω w' s' e y m => ?_, fun c hf => ?_⟩
  · by_cases c : w' = w
    · subst c; simp
    · simp [update_of_ne c, h.scene]
  · have c : w' ≠ w := by
      rintro rfl
      simp at e
    simp only [update_of_ne c] at e ⊢
    exact h.unnamed w' e
  · rcases split w' s' e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · simp [(h.unnamed w' hw).1] at m
    · exact h.honest w' s' e l m
  · rcases split w' s' e with ⟨rfl, rfl⟩ | ⟨c, e⟩
    · simp [m]
    · simpa only [update_of_ne c] using h.known w' s' e m
  · rcases split w' s' e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · have := (h.parts w' l).2 (by simp [(h.unnamed w' hw).1])
      exact absurd (this.symm.trans m) (by simp)
    · exact h.fitsPart ω hω w' s' e l a m
  · rcases split w' s' e with ⟨rfl, rfl⟩ | ⟨c, e⟩
    · simp only [update_self] at m
      split_ifs at m with k
      rw [secret_corrupt _ _ k]
      exact Option.some.inj m
    · simp only [update_of_ne c] at m
      exact h.fitsKey ω hω w' s' e y m
  · have hf' : Free r b c := by
      obtain ⟨w', U | U | p⟩ := c
      · intro s' e
        simpa only [update_of_ne (ne w' s' e)] using hf s' ((update_of_ne (ne w' s' e) _ _).trans e)
      · exact ⟨fun e => hf.1 (cl w' e), fun s' e => hf.2 s' ((update_of_ne (ne w' s' e) _ _).trans e)⟩
      · exact hf
    obtain ⟨d, D⟩ := h.free c hf'
    refine ⟨d, fun c' o => D.unit c' ?_, fun w' s' e m => ?_, fun w' s' e l m => ?_, D.plain, D.redraw⟩
    · obtain ⟨w', U | U | p⟩ := c'
      · trivial
      · exact fun e => o (cl w' e)
      · exact o
    · rcases split w' s' e with ⟨rfl, rfl⟩ | ⟨c, e⟩
      · refine keyL_corrupt _ _ ?_ d
        by_contra k
        simp [k] at m
      · exact D.keys w' s' e (by simpa only [update_of_ne c] using m)
    · rcases split w' s' e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · simp [(h.unnamed w' hw).1] at m
      · exact D.parts w' s' e l m

end Pingo.Seeds.Proof
