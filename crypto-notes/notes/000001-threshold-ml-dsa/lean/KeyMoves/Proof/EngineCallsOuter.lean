import KeyMoves.Proof.EngineCallsTools

/-! # The calls that reach the systems of the working keys -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {Q : ℕ} {key : KeyOnly.Key} {H : Bytes → Out}

theorem spent_opening {c : π.Sys ⊕ Pos T → ℕ} (pos : ∀ z, c (.inr z) = 0) (z w l) {e : ℕ} (a : ∀ a b, c (.inl ⟨w, .inr (.key a b)⟩) ≤ e)
    (b : ∀ k, c (.inl ⟨w, .inr (.fix k)⟩) ≤ e) : (π.opening key z w l).Spent c (e + e) :=
  Spend.bind (a := e) (b := e) (Spend.call (a _ _)) (fun _ => Spend.bind (a := 0) (b := e)
    (Spend.gathered _ (fun _ => Spend.map (Spend.call (pos _).le)) _) (fun _ => Spend.call (b _)) (by omega)) le_rfl
/-- What the front passes on for one call. -/
theorem spent_front {c : π.Sys ⊕ Pos T → ℕ} (pos : ∀ z, c (.inr z) = 0) (x : π.Call) (s) {n : ℕ}
    (look : ∀ k w rid U, x = .inl (.inr (.look k (π.word w (.round rid U)))) → c (.inl ⟨w, .inr (.read rid)⟩) ≤ n)
    (job : ∀ w y l, x = .inr ⟨⟨w, y⟩, l⟩ → c (.inl ⟨w, .inr y⟩) ≤ n ∧ (l ≠ none → ∃ e, (∀ a b, c (.inl ⟨w, .inr (.key a b)⟩) ≤ e) ∧
      (∀ k, c (.inl ⟨w, .inr (.fix k)⟩) ≤ e) ∧ e + e + c (.inl ⟨w, .inr y⟩) ≤ n)) : (π.frontAt C key H x s).Spent c n := by
  rcases x with (z | x) | ⟨⟨w, y⟩, l⟩
  · trivial
  · refine Spend.bind (a := 0) (b := n) (Spend.via (c := fun _ => 0) (fun z => Spend.call (pos z).le) (Spend.zero _ _)) (fun r => ?_) (by omega)
    split
    · rename_i h
      obtain ⟨-, k, e, -⟩ := h.choose_spec
      exact Spend.map (Spend.call (look k _ _ _ (congrArg _ (congrArg _ e))))
    · trivial
  · obtain ⟨a, b⟩ := job w y l rfl
    simp only [Plan.frontAt]
    split
    · exact Spend.map (Spend.call a)
    cases l with
    | none => exact Spend.map (Spend.call a)
    | some l =>
      obtain ⟨e, b₁, b₂, b₃⟩ := b nofun
      exact Spend.bind (spent_opening pos _ w l b₁ b₂) (fun _ => Spend.map (Spend.call le_rfl)) b₃

variable (π) in
/-- Marks on calls behind the gates, for the working key `w`. -/
def behind (w : Serving D g) (k : Fin 5) : π.Call → ℕ
  | .inl (.inr (.look _ x)) => if 3 ≤ k ∧ ∃ rid U, x = π.word w (.round rid U) then 1 else 0
  | .inl _ => 0
  | .inr ⟨⟨w', y⟩, l⟩ => if k = 3 ∧ l ≠ none then (decide (w' = w)).toNat else (decide (w' = w ∧ (π.at' w').mark k (.inr y))).toNat
theorem outer_spent {α : Type} (w : Serving D g) (k : Fin 5) {A : π.Player α} {o : (Bytes ⊕ Act T) ⊕ π.Job → Bool} {n : ℕ} (h : A.Calls o n)
    (act : ∀ y, behind π w k (.inl (.inr y)) ≤ (o (.inl (.inr y))).toNat)
    (job : ∀ w' y l, ¬ Team.Kept y → ((π.at' w').gate y = none → l = none) → behind π w k (.inr ⟨⟨w', y⟩, l⟩) ≤ (o (.inr ⟨w', y⟩)).toNat) :
    (π.outer C Q key H A).Calls (fun x => x.1 = w ∧ (π.at' x.1).mark k x.2) ((if k = 3 then 3 else 1) * n) := by
  refine Spend.calls (Spend.aside _ (Spend.map (Spend.serve (c := fun x => (if k = 3 then 3 else 1) * behind π w k x) (fun x s => ?_)
    (Spend.times _ (Spend.serve (fun x s => ?_) (Prog.Spent.of_calls h) _)) _)))
  · refine spent_front (fun _ => rfl) x s ?_ ?_
    · rintro k' w' rid U rfl
      by_cases e : w' = w
      · subst e
        have : ∃ r V, π.word w' (.round rid U) = π.word w' (.round r V) := ⟨_, _, rfl⟩
        simp only [behind, this, and_true]
        fin_cases k <;> simp [Team.mark]
      · simp [e]
    · rintro w' y l rfl
      have b (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
      by_cases ew : w' = w
      swap
      · exact ⟨by simp [ew], fun _ => ⟨0, by simp [ew]⟩⟩
      subst ew
      by_cases e : k = 3
      · subst e
        refine ⟨?_, fun hl => ⟨1, fun _ _ => b _, fun _ => b _, ?_⟩⟩ <;> simp only [behind, Sum.elim_inl, if_true, true_and]
        · split
          · exact (b _).trans (by simp)
          · omega
        · have := b (decide ((π.at' w').mark 3 (.inr y))); rw [if_pos hl, decide_true, Bool.toNat_true]; omega
      · refine ⟨?_, fun hl => ⟨0, fun _ _ => ?_, fun _ => ?_, ?_⟩⟩
        · simp only [behind, Sum.elim_inl, e, false_and, if_false, one_mul, le_refl]
        · fin_cases k <;> first | exact (e rfl).elim | simp [Team.mark]
        · fin_cases k <;> first | exact (e rfl).elim | simp [Team.mark]
        · simp only [behind, Sum.elim_inl, e, false_and, if_false, one_mul, le_refl, zero_add]
  · exact spent_gates Q (fun y hy => by cases y <;> first | exact hy.elim | rfl) _ _ x s (by rintro z rfl; exact Nat.zero_le _) (by rintro y rfl _; exact act y) (fun _ _ _ => rfl)
      (by rintro w' y l rfl; exact job w' y l)

theorem outer_few {α : Type} {A : π.Player α} {n : Finset _ → Prop} (down : ∀ S S', S ⊆ S' → n S' → n S)
    (h : Names (·.getRight?.map (·.1)) n A ∅) : Names (fun x => some x.1) n (π.outer C Q key H A) ∅ := by
  let f : π.Sys ⊕ Pos T → Option (Serving D g) := Sum.elim (fun x => some x.1) fun _ => none
  have a : Names f n (π.fronted C Q key H A) ∅ := by
    rw [Plan.fronted, serve_serve_pair, Functor.map_map]
    refine few_map _ (few_serve down (I := fun s S => ∀ w ∈ s.1.served, w ∈ S) (fun x s S S' hs h₁ h₂ => ⟨Spend.map ?_, ?_⟩) h nofun)
    · let c : π.Call → ℕ := fun
        | .inl (.inr (.look _ y)) => if ∃ w ∉ S', ∃ rid U, y = π.word w (.round rid U) then 1 else 0
        | .inl _ => 0
        | .inr y => if y.1.1 ∈ S' then 0 else 3
      have o (w) (y) : outside f S' (.inl ⟨w, y⟩) = if w ∈ S' then 0 else 1 := by simp [outside, f]
      refine Spend.serve (c := c) (fun y u => spent_front (fun _ => by simp [outside, f]) y u ?_ ?_) (spent_gates Q
        (fun y hy => by cases y <;> first | exact hy.elim | rfl) _ _ x s.1 (fun _ _ => le_rfl) ?_ (fun _ _ _ => rfl) ?_) _
      · rintro k w rid U rfl
        rw [o]; split
        · exact Nat.zero_le _
        · exact (if_pos ⟨w, ‹_›, rid, U, rfl⟩).ge
      · rintro w y l rfl
        simp only [o, c]
        split
        exacts [⟨le_rfl, fun _ => ⟨0, by simp⟩⟩, ⟨by omega, fun _ => ⟨1, by simp⟩⟩]
      · rintro y rfl nb
        cases y <;> try exact le_rfl
        exact (if_neg fun ⟨w, a, b⟩ => nb ⟨w, fun e => a (h₁ _ (hs w e)), b⟩).le
      · rintro w y l rfl - -
        exact (if_pos (h₂ w rfl)).le
    · refine Spend.leaves_bind (f := fun r => pure _) (Spend.leaves_serve (gates_served Q 0 key.pub x s.1) _ _) fun r hr w e => ?_
      exact (hr w e).elim (fun a => h₁ _ (hs w a)) fun a => h₂ w a
  refine few_map _ (few_serve down (f := f) (f' := fun x : π.Sys => some x.1) (I := fun _ _ => True) ?_ a trivial)
  rintro (x | z) Tb S S' - - h₂
  · exact ⟨Spend.map (Spend.call (if_pos h₂).le), Spend.leaves_true _⟩
  · refine ⟨?_, Spend.leaves_true _⟩
    simp only [keeps]; split
    exacts [trivial, Spend.map fun _ => trivial]

theorem outerCalls : OuterCalls := fun T D C g π Q key H α A caps n c down few => by
  refine ⟨fun k w => ?_, outer_few down few⟩
  fin_cases k
  · refine (outer_spent w 0 (Prog.Calls.none A 0) ?_ ?_).mono (by simp)
    · intro y; cases y <;> simp [behind]
    · intro w' y l _ _; simp [behind, Team.mark]
  · refine (outer_spent w 1 (c.wire w) ?_ ?_).mono (by simp)
    · intro y; cases y <;> simp [behind]
    · intro w' y l _ _; cases y <;> simp [behind, Team.mark]
  · refine (outer_spent w 2 (c.engine w) ?_ ?_).mono (by simp)
    · intro y; cases y <;> simp [behind]
    · intro w' y l _ _; rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [behind, Team.mark]
  · refine (outer_spent w 3 (c.moves w) ?_ ?_).mono (by simp)
    · intro y; cases y <;> simp only [behind, Nat.zero_le]
      split <;> simp_all
    · intro w' y l _ e; rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | (cases e rfl; simp [behind, Team.mark]) | (simp only [behind]; split <;> simp [Team.mark])
  · refine (outer_spent w 4 (c.items w) ?_ ?_).mono (by simp)
    · intro y; cases y <;> simp only [behind, Nat.zero_le]
      split <;> simp_all
    · intro w' y l k _; rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | exact (k trivial).elim | simp [behind, Team.mark]

end KeyMoves.OnEngine
