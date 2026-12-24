import Gyre.Engine.Proof.Guard
/-! # Echoes and locks along a transcript -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical
variable {p : Setup} {S : Type}

def stepRun (x : Plan S × Bool) (e : Event p) : Plan S × Bool := ((x.1.after e).1, x.2 || (x.1.after e).2)
def runFrom (x : Plan S × Bool) (V : View p) : Plan S × Bool := V.foldl stepRun x
theorem run_eq_from (c : Plan S) (V : View p) : c.run V = runFrom (c, false) V := rfl
theorem runFrom_append (x : Plan S × Bool) (V W : View p) : runFrom x (V ++ W) = runFrom (runFrom x V) W := by
  simp [runFrom]
theorem runFrom_concat (x : Plan S × Bool) (V : View p) (e) : runFrom x (V ++ [e]) = stepRun (runFrom x V) e := by
  simp [runFrom]
theorem runFrom_cons (x : Plan S × Bool) (V : View p) (e) : runFrom x (e :: V) = runFrom (stepRun x e) V := rfl
theorem runFrom_locked (x : Plan S × Bool) (V : View p) (h : x.2 = true) : (runFrom x V).2 = true := by
  induction V generalizing x with
  | nil => exact h
  | cons e V ih => exact ih _ (by simp [stepRun, h])
theorem locked_mono (x : Plan S × Bool) {V W : View p} (h : V <+: W) (hV : (runFrom x V).2 = true) : (runFrom x W).2 = true := by
  obtain ⟨U, rfl⟩ := h
  rw [runFrom_append]; exact runFrom_locked _ _ hV

/-- The stage of a program with its mark of the lock. -/
def St (x : Plan S × Bool) (b : Bool) : Prop := if x.2 then Post x.1 b else Pre x.1 b
theorem St.stop (l b : Bool) : St ((.stop : Plan S), l) b := by cases l <;> simp [St, Pre, Post]
def settle (c : Plan S) : Plan S × Bool := match c with | .lock k => (k, true) | c' => (c', false)
theorem settle_of {c : Plan S} {l b : Bool} (h : St (c, l) b) : settle c = (c, false) := by
  cases c <;> first | rfl | (cases l <;> simp only [St] at h <;> exact h.elim)

theorem St.step {x : Plan S × Bool} {b : Bool} (h : St x b) (e : Event p) : ∃ b', St (stepRun x e) b' ∧
    (b' = true → (stepRun x e).2 = x.2 ∧ ((b = true ∧ x.1.front.1 ∈ ({3, 4} : Set ℕ)) ∨ (e = .echoed ∧ x.1.front.1 = 2))) ∧
    (x.2 = false → (stepRun x e).2 = true → x.1.front.1 = 3 ∧ ∃ o, e = .shown o) := by
  obtain ⟨c, l⟩ := x
  have stop : ∀ (c : Plan S), c.after e = (.stop, false) → ∃ b', St (stepRun (c, l) e) b' ∧
      (b' = true → (stepRun (c, l) e).2 = l ∧ ((b = true ∧ c.front.1 ∈ ({3, 4} : Set ℕ)) ∨ (e = .echoed ∧ c.front.1 = 2))) ∧
      (l = false → (stepRun (c, l) e).2 = true → c.front.1 = 3 ∧ ∃ o, e = .shown o) := fun c hc =>
    ⟨false, by simp only [stepRun, hc]; exact St.stop _ _, by simp, by simp +contextual [stepRun, hc]⟩
  have go : ∀ (c k : Plan S) (b' : Bool), c.after e = settle k → St (k, l) b' →
      (b' = true → (b = true ∧ c.front.1 ∈ ({3, 4} : Set ℕ)) ∨ (e = .echoed ∧ c.front.1 = 2)) → ∃ b', St (stepRun (c, l) e) b' ∧
      (b' = true → (stepRun (c, l) e).2 = l ∧ ((b = true ∧ c.front.1 ∈ ({3, 4} : Set ℕ)) ∨ (e = .echoed ∧ c.front.1 = 2))) ∧
      (l = false → (stepRun (c, l) e).2 = true → c.front.1 = 3 ∧ ∃ o, e = .shown o) := fun c k b' hc hk hb =>
    have hc := hc.trans (settle_of hk)
    ⟨b', by simpa [stepRun, hc] using hk, fun h' => ⟨by simp [stepRun, hc], hb h'⟩, by simp +contextual [stepRun, hc]⟩
  cases l with
  | false =>
    replace h : Pre c b := by simpa [St] using h
    cases c <;> cases e <;> first | exact stop _ rfl | exact h.elim | skip
    · rename_i v k o; exact go _ (k o) false rfl (by simpa [St] using h.2 _) (by simp)
    · rename_i k o; exact go _ (k o) false rfl (by simpa [St] using h.2 _) (by simp)
    · rename_i k; exact go _ k true rfl (by simpa [St] using h.2) (by simp [Plan.front])
    · rename_i v n k o
      have := h.2 o
      have e₁ : (Plan.show v n k).after (Event.shown (p := p) o) = settle (k o) := rfl
      cases hk : k o <;> rw [hk] at this e₁ <;> first | exact this.elim | skip
      · exact ⟨false, by simp only [stepRun, e₁, settle, St]; exact this, by simp, by simp [Plan.front]⟩
      · exact stop _ e₁
  | true =>
    replace h : Post c b := by simpa [St] using h
    cases c <;> cases e <;> first | exact stop _ rfl | exact h.elim | skip
    · rename_i k; exact go _ k true rfl (by simp only [St]; exact h) (by simp [Plan.front])
    · rename_i v n k o; exact go _ (k o) true rfl (by simpa [St] using h.2 _) (by simp [Plan.front, h.1])
    · rename_i v k; exact go _ k true rfl (by simpa [St] using h.2) (by simp [Plan.front, h.1])
    · rename_i k m; exact go _ (k m) false rfl (by simp only [St]; exact h _) (by simp)

theorem St.guard {x : Plan S × Bool} {b : Bool} (h : St x b) (hk : x.1.front.1 ∈ ({3, 4, 7} : Set ℕ)) : b = true := by
  obtain ⟨c, l⟩ := x
  cases l <;> cases c <;> simp_all [St, Pre, Post, Plan.front]
theorem St.no_sum {x : Plan S × Bool} {b : Bool} (h : St x b) (hl : x.2 = true) : x.1.front.1 ≠ 0 := by
  obtain ⟨c, l⟩ := x
  cases l <;> cases c <;> simp_all [St, Pre, Post, Plan.front]

theorem St.run {x : Plan S × Bool} {b : Bool} (h : St x b) (V : View p) : ∃ b', St (runFrom x V) b' ∧ (b' = true →
    (b = true ∧ (V ≠ [] → x.1.front.1 ∈ ({3, 4} : Set ℕ)) ∧ (runFrom x V).2 = x.2) ∨
    ∃ U, U ++ [.echoed] <+: V ∧ (runFrom x U).2 = (runFrom x V).2) := by
  induction V using List.reverseRecOn with
  | nil => exact ⟨b, h, fun hb => .inl ⟨hb, by simp, rfl⟩⟩
  | append_singleton V e ih =>
    obtain ⟨b₁, h₁, ih⟩ := ih
    obtain ⟨b₂, h₂, hb, -⟩ := h₁.step e
    refine ⟨b₂, by rwa [runFrom_concat], fun hb₂ => ?_⟩
    obtain ⟨hl, hb⟩ := hb hb₂
    rw [runFrom_concat, hl]
    rcases hb with ⟨hb₁, hk⟩ | ⟨rfl, -⟩
    · rcases ih hb₁ with ⟨hb, hV, hl'⟩ | ⟨U, hU, hl'⟩
      · refine .inl ⟨hb, fun _ => ?_, hl'⟩
        by_cases hV0 : V = []
        · subst hV0; exact hk
        · exact hV hV0
      · exact .inr ⟨U, hU.trans (List.prefix_append _ _), hl'⟩
    · exact .inr ⟨V, List.prefix_rfl, rfl⟩

variable {c : Plan S} (hc : Pre c false)
include hc
theorem st_run (V : View p) : ∃ b, St (c.run V) b := (St.run (x := (c, false)) (by simpa [St] using hc) V).imp fun _ h => h.1
/-- A show, tell or store has an echo before it on the same side of the lock. -/
theorem echo_before {V : View p} (hV : (c.run V).1.front.1 ∈ ({3, 4, 7} : Set ℕ)) :
    ∃ U, U ++ [.echoed] <+: V ∧ (c.run U).2 = (c.run V).2 := by
  obtain ⟨b, hb, h⟩ := St.run (x := (c, false)) (b := false) (by simpa [St] using hc) V
  simpa [run_eq_from] using h (hb.guard hV)
/-- After a node that is no show or tell, and no echo, an echo comes before the next show, tell or store. -/
theorem echo_between {W V : View p} {e : Event p} (hW : (c.run W).1.front.1 ∉ ({2, 3, 4} : Set ℕ)) (h : W ++ [e] <+: V)
    (hV : (c.run V).1.front.1 ∈ ({3, 4, 7} : Set ℕ)) : ∃ U, W ++ [e] <+: U ∧ U ++ [.echoed] <+: V := by
  obtain ⟨X, rfl⟩ := h
  obtain ⟨b, hb⟩ := st_run hc W
  obtain ⟨b₁, h₁, hb₁, -⟩ := hb.step e
  have hf : b₁ = false := by
    cases b₁ with
    | false => rfl
    | true => rcases (hb₁ rfl).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp_all
  subst hf
  obtain ⟨b₂, h₂, h⟩ := h₁.run X
  have e₁ : c.run (W ++ [e] ++ X) = runFrom (stepRun (c.run W) e) X := by
    rw [run_eq_from, runFrom_append, runFrom_concat, ← run_eq_from]
  rw [e₁] at hV
  rcases h (h₂.guard hV) with ⟨h, -⟩ | ⟨U, hU, -⟩
  · cases h
  · exact ⟨W ++ [e] ++ U, List.prefix_append _ _, by
      rw [List.append_assoc (W ++ [e])]; exact (List.prefix_append_right_inj _).2 hU⟩
/-- A program locks on the opening of a show. -/
theorem lock_step {V : View p} {e : Event p} (h₀ : (c.run V).2 = false) (h₁ : (c.run (V ++ [e])).2 = true) :
    (c.run V).1.front.1 = 3 ∧ ∃ o, e = .shown o := by
  obtain ⟨b, hb⟩ := st_run hc V
  obtain ⟨_, -, -, h⟩ := hb.step e
  exact h h₀ (by rwa [run_eq_from, runFrom_concat] at h₁)
theorem no_sum_after {V : View p} (h : (c.run V).2 = true) : (c.run V).1.front.1 ≠ 0 :=
  let ⟨_, hb⟩ := st_run hc V; hb.no_sum h
end Gyre.Engine
