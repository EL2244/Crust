import Sylvanite.Spec.Final.Password
import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Oracle.Sim
/-!
Guessing a hidden point of a random function. A program asks a random function on triples, has a
password drawn from a law of its choice, and may ask for the value at the password under a key and
a tag. It names the password with no better chance than by guessing, with one more try for each
point that it asked under such a key and tag.
-/
open ENNReal
namespace Sylvanite.Final.PwGuess
open Sylvanite.Comp hiding pure
open Privacy

inductive J
  | fn (p : Triple)
  | steal (k : ℕ × Bytes)
  | enrol (D : PMF Bytes)

abbrev JR : J → Type
  | .fn _ => Bytes
  | .steal _ => Bytes
  | .enrol _ => ℕ

abbrev Tab := Log Triple fun _ => Bytes

structure St where
  pw : Option (Bytes × PMF Bytes) := none
  table : Tab := []
  asked : List Triple := []
  stolen : List (ℕ × Bytes) := []

/-- The inputs asked under a key and tag whose value was stolen. -/
def tried (asked : List Triple) (stolen : List (ℕ × Bytes)) : Finset Bytes :=
  ((asked.filter fun p => (p.1, p.2.1) ∈ stolen).map (·.2.2)).toFinset

theorem mem_tried {a s x} : x ∈ tried a s ↔ ∃ k ∈ s, (k.1, k.2, x) ∈ a := by
  simp only [tried, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨p, ⟨h, h'⟩, e⟩ => ⟨_, h', e ▸ h⟩, fun ⟨k, h, h'⟩ => ⟨_, ⟨h', h⟩, rfl⟩⟩

theorem tried_mono {a a' s s'} (h : a ⊆ a') (h' : s ⊆ s') : tried a s ⊆ tried a' s' := fun _ hx =>
  have ⟨k, e, e'⟩ := mem_tried.1 hx
  mem_tried.2 ⟨k, h' e, h e'⟩

variable (out : PMF Bytes) (g : ℕ) (p : ℝ≥0∞)

noncomputable def real : ∀ q : J, St → PMF (JR q × St)
  | .fn t, s => (ro (fun _ => out) t s.table).map fun o =>
      (o.1, { s with table := o.2, asked := t :: s.asked })
  | .steal k, s => match s.pw with
    | some x => (ro (fun _ => out) (k.1, k.2, x.1) s.table).map fun o =>
      (o.1, { s with table := o.2, stolen := k :: s.stolen })
    | none => PMF.pure ([], s)
  | .enrol D, s => match s.pw with
    | some x => PMF.pure (x.1.length, s)
    | none => D.map fun x => (x.length, { s with pw := some (x, D) })

/-- The state of the world in which stolen values come from a table of their own. -/
structure Rest where
  table : Tab := []
  own : Log (ℕ × Bytes) fun _ => Bytes := []
  asked : List Triple := []
  stolen : List (ℕ × Bytes) := []

open Classical in
noncomputable def lenOf (D : PMF Bytes) : ℕ :=
  if h : ∃ len, ∀ x ∈ D.support, x.length = len then h.choose else 0

theorem lenOf_eq {D n x} (h : Guessable D n p) (hx : x ∈ D.support) : x.length = lenOf D := by
  rw [lenOf, dif_pos h.1]; exact h.1.choose_spec x hx

/-- Points are recorded while there are at most `g` tries. -/
noncomputable def fnR (t : Triple) (r : Rest) : PMF (Bytes × Rest) :=
  (ro (fun _ => out) t r.table).map fun o => (o.1, { r with
    table := o.2, asked := if (tried (t :: r.asked) r.stolen).card ≤ g then t :: r.asked else r.asked })

noncomputable def stealR (k : ℕ × Bytes) (r : Rest) : PMF (Bytes × Rest) :=
  (ro (fun _ => out) k r.own).map fun o => (o.1, { r with
    own := o.2, stolen := if (tried r.asked (k :: r.stolen)).card ≤ g then k :: r.stolen else r.stolen })

noncomputable def apart : ∀ q : J, Option (Bytes × PMF Bytes) × Rest →
    PMF (JR q × (Option (Bytes × PMF Bytes) × Rest))
  | .fn t, s => (fnR out g t s.2).map fun o => (o.1, s.1, o.2)
  | .steal k, s => match s.1 with
    | some _ => (stealR out g k s.2).map fun o => (o.1, s.1, o.2)
    | none => PMF.pure ([], s)
  | .enrol D, s => match s.1 with
    | some x => PMF.pure (lenOf x.2, s)
    | none => D.map fun x => (lenOf D, some (x, D), s.2)

/-- The same with the password not yet drawn. -/
noncomputable def late : ∀ q : J, Option (PMF Bytes) × Rest → PMF (JR q × (Option (PMF Bytes) × Rest))
  | .fn t, s => (fnR out g t s.2).map fun o => (o.1, s.1, o.2)
  | .steal k, s => match s.1 with
    | some _ => (stealR out g k s.2).map fun o => (o.1, s.1, o.2)
    | none => PMF.pure ([], s)
  | .enrol D, s => match s.1 with
    | some D' => PMF.pure (lenOf D', s)
    | none => PMF.pure (lenOf D, some D, s.2)

noncomputable def draw : Option (PMF Bytes) → PMF (Option (Bytes × PMF Bytes))
  | none => PMF.pure none
  | some D => D.map fun x => some (x, D)

structure Rel (s : St) (t : Option (Bytes × PMF Bytes) × Rest) : Prop where
  pw : s.pw = t.1
  asked : s.asked = t.2.asked
  stolen : s.stolen = t.2.stolen
  none : s.pw = none → s.stolen = []
  len : ∀ x D, s.pw = some (x, D) → x ∈ D.support
  same : ∀ u : Triple, (∀ x D, s.pw = some (x, D) → (u.1, u.2.1) ∈ s.stolen → u.2.2 ≠ x) →
    s.table.get u = t.2.table.get u
  own : ∀ x D, s.pw = some (x, D) → ∀ k ∈ s.stolen, s.table.get (k.1, k.2, x) = t.2.own.get k
  fresh : ∀ k ∉ s.stolen, t.2.own.get k = Option.none
  keys : ∀ u ∉ s.asked, t.2.table.get u = Option.none

/-- The game is lost. -/
def Dead (s : St) : Prop :=
  g < (tried s.asked s.stolen).card ∨ ∃ x D, s.pw = some (x, D) ∧ ¬ Guessable D (g + 1) p
/-- The password was tried. -/
def Hit (t : Option (Bytes × PMF Bytes) × Rest) : Prop :=
  ∃ x D, t.1 = some (x, D) ∧ Guessable D (g + 1) p ∧ x ∈ tried t.2.asked t.2.stolen

theorem real_grows (q s) : ∀ o ∈ (real out q s).support,
    s.asked ⊆ o.2.asked ∧ s.stolen ⊆ o.2.stolen ∧ (s.pw.isSome → o.2.pw = s.pw) := by
  intro o ho
  cases q <;> simp only [real] at ho
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; simp
  · split at ho
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; simp
    · simp at ho; subst ho; simp
  · split at ho
    · simp at ho; subst ho; simp
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; simp [*]

theorem dead_real (q s) (h : Dead g p s) : ∀ o ∈ (real out q s).support, Dead g p o.2 := by
  intro o ho
  obtain ⟨a, b, c⟩ := real_grows out q s o ho
  rcases h with h | ⟨x, D, e, h⟩
  · exact .inl (h.trans_le (Finset.card_le_card (tried_mono a b)))
  · exact .inr ⟨x, D, by rw [c (by simp [e]), e], h⟩

theorem fnR_grows (t r) : ∀ o ∈ (fnR out g t r).support, r.asked ⊆ o.2.asked ∧ r.stolen ⊆ o.2.stolen ∧
    ((tried r.asked r.stolen).card ≤ g → (tried o.2.asked o.2.stolen).card ≤ g) := by
  intro o ho
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  dsimp only; split_ifs with h <;> simp [h]

theorem stealR_grows (t r) : ∀ o ∈ (stealR out g t r).support,
    r.asked ⊆ o.2.asked ∧ r.stolen ⊆ o.2.stolen ∧
    ((tried r.asked r.stolen).card ≤ g → (tried o.2.asked o.2.stolen).card ≤ g) := by
  intro o ho
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  dsimp only; split_ifs with h <;> simp [h]

theorem hit_apart (q t) (h : Hit g p t) : ∀ o ∈ (apart out g q t).support, Hit g p o.2 := by
  intro o ho
  obtain ⟨x, D, e, h, hx⟩ := h
  cases q <;> simp only [apart, e] at ho
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    have := fnR_grows out g _ _ a ha
    exact ⟨x, D, rfl, h, tried_mono this.1 this.2.1 hx⟩
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    have := stealR_grows out g _ _ a ha
    exact ⟨x, D, rfl, h, tried_mono this.1 this.2.1 hx⟩
  · simp at ho; subst ho; exact ⟨x, D, e, h, hx⟩

theorem late_card (q s) (h : (tried s.2.asked s.2.stolen).card ≤ g) :
    ∀ o ∈ (late out g q s).support, (tried o.2.2.asked o.2.2.stolen).card ≤ g := by
  intro o ho
  cases q <;> simp only [late] at ho
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact (fnR_grows out g _ _ a ha).2.2 h
  · split at ho
    · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact (stealR_grows out g _ _ a ha).2.2 h
    · simp at ho; subst ho; exact h
  · split at ho <;> simp at ho <;> subst ho <;> exact h

/-- Two tables that agree at the points asked. -/
theorem ro_pair {A B : Type} [DecidableEq A] [DecidableEq B] {L : Log A fun _ => Bytes}
    {L' : Log B fun _ => Bytes} {a : A} {b : B} (h : L.get a = L'.get b) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2.get a = o'.2.get b ∧ (∀ u ≠ a, o.2.get u = L.get u) ∧
      ∀ u ≠ b, o'.2.get u = L'.get u) 0 (ro (fun _ => out) a L) (ro (fun _ => out) b L') := by
  cases e : L'.get b with
  | some r =>
    rw [ro_of_some _ (h.trans e), ro_of_some _ e]
    exact Lift.pure ⟨rfl, h, fun _ _ => rfl, fun _ _ => rfl⟩
  | none =>
    rw [ro_of_none _ (h.trans e), ro_of_none _ e]
    exact Lift.of_map _ _ _ fun r _ => ⟨rfl, by simp, fun u hu => Log.get_cons_ne hu _ _,
      fun u hu => Log.get_cons_ne hu _ _⟩

theorem step (q s t) (h : Rel s t) (hd : ¬ Dead g p s) :
    Lift (fun o o' => Dead g p o.2 ∨ Hit g p o'.2 ∨ (o.1 = o'.1 ∧ Rel o.2 o'.2)) 0
      (real out q s) (apart out g q t) := by
  have hG : ∀ x D, s.pw = some (x, D) → Guessable D (g + 1) p := fun x D e =>
    by_contra fun c => hd (.inr ⟨x, D, e, c⟩)
  obtain ⟨pw, r⟩ := t
  obtain ⟨e1, e2, e3, h4, h5, h6, h7, h8, h9⟩ := h
  dsimp only at e1 e2 e3 h6 h7 h8 h9
  cases q with
  | fn u =>
    simp only [real, apart, fnR, PMF.map_comp, ← e2, ← e3]
    refine Lift.map_iff ?_
    by_cases hc : (tried (u :: s.asked) s.stolen).card ≤ g
    swap
    · exact Lift.of_forall fun a _ b _ => .inl (.inl (not_le.1 hc))
    by_cases hu : ∀ x D, s.pw = some (x, D) → (u.1, u.2.1) ∈ s.stolen → u.2.2 ≠ x
    · refine (ro_pair out (h6 u hu)).mono ?_ le_rfl
      rintro a b ⟨a1, a2, a3, a4⟩
      refine .inr (.inr ⟨a1, e1, by simp [hc], rfl, h4, h5, fun v hv => ?_, fun x D e k hk => ?_,
        h8, fun v hv => ?_⟩)
      · by_cases c : v = u
        · exact c ▸ a2
        · exact (a3 v c).trans ((h6 v hv).trans (a4 v c).symm)
      · refine (a3 _ ?_).trans (h7 x D e k hk)
        rintro rfl; exact hu x D e hk rfl
      · simp only [List.mem_cons, not_or] at hv
        exact (a4 v hv.1).trans (h9 v hv.2)
    · push Not at hu
      obtain ⟨x, D, e, hk, rfl⟩ := hu
      exact Lift.of_forall fun a _ b _ => .inr (.inl ⟨_, D, e1 ▸ e, hG _ _ e,
        mem_tried.2 ⟨_, hk, by simp [hc]⟩⟩)
  | steal k =>
    simp only [real, apart, ← e1]
    cases e : s.pw with
    | none => exact Lift.pure (.inr (.inr ⟨rfl, e, e2, e3, h4, h5, h6, h7, h8, h9⟩))
    | some xD =>
      obtain ⟨x, D⟩ := xD
      simp only [stealR, PMF.map_comp, ← e2, ← e3]
      refine Lift.map_iff ?_
      by_cases hc : (tried s.asked (k :: s.stolen)).card ≤ g
      swap
      · exact Lift.of_forall fun a _ b _ => .inl (.inl (not_le.1 hc))
      by_cases ha : (k.1, k.2, x) ∈ s.asked
      · exact Lift.of_forall fun a _ b _ => .inr (.inl ⟨_, D, rfl, hG _ _ e,
          mem_tried.2 ⟨k, by simp [hc], ha⟩⟩)
      have e0 : s.table.get (k.1, k.2, x) = r.own.get k := by
        by_cases c : k ∈ s.stolen
        · exact h7 x D e k c
        · rw [h8 k c, h6 _ fun _ _ _ c' => absurd c' c, h9 _ ha]
      refine (ro_pair out e0).mono ?_ le_rfl
      rintro a b ⟨a1, a2, a3, a4⟩
      refine .inr (.inr ⟨a1, rfl, rfl, by simp [hc], by simp, fun _ _ c => h5 _ _ (e.trans c),
        fun v hv => ?_, fun x' D' e' k' hk => ?_, fun k' hk => ?_, h9⟩)
      · refine (a3 v ?_).trans (h6 v fun x' D' e' c => hv x' D' (e.symm.trans e') (by simp [c]))
        rintro rfl; exact hv x D rfl (by simp) rfl
      · obtain ⟨rfl, rfl⟩ : x = x' ∧ D = D' := by simpa using e'
        by_cases c : k' = k
        · exact c ▸ a2
        · refine (a3 _ fun c' => c (Prod.ext (congrArg (·.1) c') (congrArg (·.2.1) c'))).trans
            ((h7 x D e k' ?_).trans (a4 _ c).symm)
          simpa [c] using hk
      · simp only [List.mem_cons, not_or] at hk
        exact (a4 _ hk.1).trans (h8 _ hk.2)
  | enrol D =>
    simp only [real, apart, ← e1]
    cases e : s.pw with
    | some xD =>
      exact Lift.pure (.inr (.inr ⟨lenOf_eq p (hG _ _ e) (h5 _ _ e), e, e2, e3, h4, h5, h6, h7, h8, h9⟩))
    | none =>
      refine Lift.of_map _ _ _ fun x hx => ?_
      by_cases c : Guessable D (g + 1) p
      · refine .inr (.inr ⟨lenOf_eq p c hx, rfl, e2, e3, by simp, ?_, fun u _ => h6 u (by simp [e]),
          by simp [h4 e], h8, h9⟩)
        rintro _ _ ⟨⟩; exact hx
      · exact .inl (.inr ⟨x, D, rfl, c⟩)

theorem late_apart (q s) : (late out g q s).bind (fun o => ((draw o.2.1).map (·, o.2.2)).map (o.1, ·)) =
    ((draw s.1).map (·, s.2)).bind (apart out g q) := by
  obtain ⟨_ | D', r⟩ := s <;> cases q <;>
    simp only [late, apart, draw, PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
  · rfl
  · exact (PMF.bind_comm _ _ fun a b => PMF.pure _)
  · exact (PMF.bind_comm _ _ fun a b => PMF.pure _)
  · rfl

variable {B σ β : Type} {RB : B → Type} (hB : ∀ q, σ → PMF (RB q × σ))

theorem guess_le (P : Comp (B ⊕ J) (SumR RB JR) (Bytes × β)) (s₀ : σ) :
    Pr (P.run (sumH hB (real out)) (s₀, {})) (fun o => ∃ D, o.2.2.pw = some (o.1.1, D) ∧
      Guessable D (g + 1) p ∧ (tried o.2.2.asked o.2.2.stolen).card ≤ g) ≤ p := by
  have a := run_until_bad (h := sumH hB (real out)) (h' := sumH hB (apart out g))
    (fun s t => s.1 = t.1 ∧ Rel s.2 t.2) (fun s => Dead g p s.2) (fun t => Hit g p t.2)
    (by
      rintro (q | q) s hs o ho <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      · exact hs
      · exact dead_real out g p q _ hs a ha)
    (by
      rintro (q | q) s hs o ho <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      · exact hs
      · exact hit_apart out g p q _ hs a ha)
    (by
      rintro (q | q) s t ⟨e, h⟩ hd -
      · simp only [sumH, e]
        exact Lift.of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, rfl, h⟩)
      · simp only [sumH]
        refine Lift.map_iff ?_
        exact (step out g p q _ _ h hd).mono (fun a b => Or.imp_right (Or.imp_right
          fun c => ⟨c.1, e, c.2⟩)) le_rfl)
    P (s := (s₀, {})) (t := (s₀, none, {})) ⟨rfl, by constructor <;> simp⟩
  have b := run_kernel (h := sumH hB (late out g)) (h' := sumH hB (apart out g))
    (fun s => ((draw s.2.1).map (·, s.2.2)).map (s.1, ·)) (fun _ => True) (by simp)
    (by
      rintro (q | q) s -
      · simp only [sumH, PMF.bind_map, PMF.map_comp, Function.comp_def]
        exact (PMF.bind_comm _ _ fun a b => PMF.pure _)
      · have := congrArg (PMF.map fun o => (o.1, s.1, o.2)) (late_apart out g q s.2)
        simp only [sumH, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.map_bind] at this ⊢
        exact this)
    P (s₀, none, {}) trivial
  simp only [draw, PMF.pure_map, PMF.pure_bind] at b
  refine (a.pr_le (E' := fun o => ∃ x D, o.2.2.1 = some (x, D) ∧ Guessable D (g + 1) p ∧
    x ∈ insert o.1.1 (tried o.2.2.2.asked o.2.2.2.stolen)) ?_).trans ?_
  · rintro o o' (h | ⟨x, D, e, h, hx⟩ | ⟨e, -, h⟩) ⟨D', e', h', hc⟩
    · rcases h with h | ⟨x, D, e, h⟩
      · omega
      · rw [e'] at e; cases e; exact absurd h' h
    · exact ⟨x, D, e, h, Finset.mem_insert_of_mem hx⟩
    · exact ⟨_, D', h.pw ▸ e', h', e ▸ Finset.mem_insert_self _ _⟩
  rw [add_zero, ← b]
  rw [pr_bind_ex]
  refine ex_le_of_le _ fun o ho => ?_
  have hc := run_inv (sumH hB (late out g)) (fun s => (tried s.2.2.asked s.2.2.stolen).card ≤ g)
    (by
      rintro (q | q) s hs o ho <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      · exact hs
      · exact late_card out g q _ hs a ha) P _ (by simp [tried]) o ho
  obtain ⟨r, s, _ | D, t⟩ := o
  · rw [pr_eq_zero (by simp [PMF.pure_map])]; exact zero_le
  by_cases c : Guessable D (g + 1) p
  · simp only [PMF.map_comp, Pr_map]
    refine le_trans (Pr_mono _ ?_) (c.2 (insert r.1 (tried t.asked t.stolen))
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc)))
    rintro x - ⟨_, _, ⟨⟩, -, h⟩; exact h
  · rw [pr_eq_zero]; · exact zero_le
    simp only [PMF.map_comp]
    intro a ha
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    rintro ⟨_, _, ⟨⟩, h, -⟩; exact c h

end Sylvanite.Final.PwGuess
