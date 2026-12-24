import MoulinHelped.Witness.PackedOnBytes.PassLapLock
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf namedOf lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
variable {S : PkScript} {h : Bytes → Dig} {L : Low2 R5.Below S.g h} {parts : List Bytes} {T₁ : Table Tri} {rid₁ : Dig}
  {wd : Sit → MoulinMajority.Vals} {tab : Wit.Tab kit}

def Replies' (l : List (Σ x : ByteMove Tri, x.Reply)) : Prop :=
  ∀ x ∈ l, ∃ (c' : ℕ) (common private' y : Bytes), x = ⟨.reply c' common private', some y⟩
theorem replies'_snoc {l : List (Σ x : ByteMove Tri, x.Reply)} (u : Replies' l) (c' : ℕ) (a b y : Bytes) :
    Replies' (l ++ [⟨.reply c' a b, some y⟩]) := fun x m => by
  rcases List.mem_append.1 m with m | m
  · exact u x m
  · rw [List.mem_singleton.1 m]; exact ⟨c', a, b, y, rfl⟩
theorem makes_answers (mach : Mach2 S.g T₁ S.T rid₁ S.rid wd tab h L) {n j w m y w' m'}
    (mk : L.Makes (moveP S n j) (w, m) (some y) (w', m')) :
    Wit.Answers kit tab ((w, m.1), m.2) (moveP S n j) (some y) ((w', m'.1), m'.2) :=
  R5.OnBytes.answers (L := L.toLow) mach.2.2.1 trivial mk

variable (S L parts tab) in
def AtRound (pk : Sit → Bytes) (ro : List (ℕ × Bytes × Bytes)) (rc : List (Sit × Bytes × KeyInfo × (Sit → ℕ))) (K : ℕ)
    (s₀ : Wit.St kit) (n : ℕ) (D : Finset Sit) : Prop :=
  ∃ w m l, MidP S L parts pk ro rc K (lvl n D) w m ∧ Wit.Path kit tab s₀ l ((w, m.1), m.2)
theorem update_lvl (n : ℕ) (D : Finset Sit) (j : Sit) (hj : j ∉ D) :
    update (lvl n D) j (lvl n D j + 1) = lvl n (insert j D) := by
  funext i
  by_cases e : i = j
  · subst e; rw [update_self, lvl_out hj, lvl_self]
  · rw [update_of_ne e, lvl_other e]

theorem rounds_to_gate (ok : S.Ok) (E : PkEarly) (mach : Mach2 S.g T₁ S.T rid₁ S.rid wd tab h L)
    (hrid : ridOf S.ν h parts = List.ofFn S.rid) (hν : ∀ i, (S.ν i).length = 64) {pk ro rc K s₀}
    (first : AtRound S L parts tab pk ro rc K s₀ 0 ∅) : AtRound S L parts tab pk ro rc K s₀ 16 ∅ :=
  all_rounds (X := AtRound S L parts tab pk ro rc K s₀) (N := 16) (fun n hn D j hj ⟨w, m, l, M, p⟩ => by
    obtain ⟨y, w', m', mk, M', -⟩ := round_step ok E mach hrid hν M j (by rw [lvl_out hj]; omega)
    rw [update_lvl n D j hj] at M'
    exact ⟨w', m', _, M', R5.OnBytes.path_snoc p (makes_answers mach mk)⟩)
    (fun n _ ⟨w, m, l, M, p⟩ => ⟨w, m, l, by rw [show lvl (n + 1) ∅ = lvl n univ from funext (lvl_next n)]; exact M, p⟩)
    first 16 le_rfl
theorem gate_round (ok : S.Ok) (E : PkEarly) (mach : Mach2 S.g T₁ S.T rid₁ S.rid wd tab h L)
    (hrid : ridOf S.ν h parts = List.ofFn S.rid) (hν : ∀ i, (S.ν i).length = 64) {pk ro rc K w m}
    (M : MidP S L parts pk ro rc K (fun _ => 16) w m) : ∃ w' m' l, MidP S L parts pk ro rc K (fun _ => 17) w' m' ∧
      Wit.Path kit tab ((w, m.1), m.2) l ((w', m'.1), m'.2) ∧ Replies' l ∧ ∀ j ∉ (tP S.key).holders,
        ∃ y, (⟨moveP S 16 j, some y⟩ : Σ x : ByteMove Tri, x.Reply) ∈ l ∧ y.length = 32 * #(tP S.key).holders := by
  have key (D : Finset Sit) : ∃ w' m' l, MidP S L parts pk ro rc K (lvl 16 D) w' m' ∧
      Wit.Path kit tab ((w, m.1), m.2) l ((w', m'.1), m'.2) ∧ Replies' l ∧ ∀ j ∈ D, j ∉ (tP S.key).holders →
        ∃ y, (⟨moveP S 16 j, some y⟩ : Σ x : ByteMove Tri, x.Reply) ∈ l ∧ y.length = 32 * #(tP S.key).holders := by
    induction D using Finset.induction_on with
    | empty => exact ⟨w, m, [], by rw [show lvl 16 ∅ = fun _ => 16 from funext fun j => lvl_out (notMem_empty j)]; exact M,
        .nil _, fun _ u => (by cases u), fun _ u => absurd u (notMem_empty _)⟩
    | insert j D hj ih =>
      obtain ⟨w₁, m₁, l₁, M₁, p₁, r₁, q₁⟩ := ih
      have h16 : lvl 16 D j = 16 := lvl_out hj
      obtain ⟨y, w', m', mk, M', len⟩ := round_step ok E mach hrid hν M₁ j (by rw [h16]; omega)
      rw [update_lvl 16 D j hj] at M'
      refine ⟨w', m', _, M', R5.OnBytes.path_snoc p₁ (makes_answers mach mk), replies'_snoc r₁ _ _ _ _, fun i hi hk => ?_⟩
      rcases mem_insert.1 hi with rfl | hi
      · exact ⟨y, List.mem_append_right _ (by rw [h16]; exact List.mem_singleton_self _), len h16 hk⟩
      · obtain ⟨y', m₂, e⟩ := q₁ i hi hk
        exact ⟨y', List.mem_append_left _ m₂, e⟩
  obtain ⟨w', m', l, M', p, r, q⟩ := key univ
  exact ⟨w', m', l, by rw [show (fun _ => 17) = lvl 16 univ from funext fun j => by simp [lvl]]; exact M', p, r,
    fun j hk => q j (mem_univ _) hk⟩

theorem lock_round (ok : S.Ok) (Lk : PkLock) (mach : Mach2 S.g T₁ S.T rid₁ S.rid wd tab h L)
    (hrid : ridOf S.ν h parts = List.ofFn S.rid) (hν : ∀ i, (S.ν i).length = 64) {pk ro rc K w m}
    (M : MidP S L parts pk ro rc K (fun _ => 17) w m) : ∃ w' m' l, MidL S L parts pk ro rc K (tP S.key).holders (fun _ => 17) w' m' ∧
      Wit.Path kit tab ((w, m.1), m.2) l ((w', m'.1), m'.2) ∧ Replies' l := by
  have key (P : Finset Sit) (hP : P ⊆ (tP S.key).holders) : ∃ w' m' l, MidL S L parts pk ro rc K P (fun _ => 17) w' m' ∧
      Wit.Path kit tab ((w, m.1), m.2) l ((w', m'.1), m'.2) ∧ Replies' l := by
    induction P using Finset.induction_on with
    | empty => exact ⟨w, m, [], M.toL, .nil _, fun _ u => by cases u⟩
    | insert j P hj ih =>
      obtain ⟨w₁, m₁, l₁, M₁, p₁, r₁⟩ := ih ((subset_insert j P).trans hP)
      obtain ⟨y, w', m', mk, M'⟩ := lock_step ok Lk mach hrid hν M₁ j hj (hP (mem_insert_self j P)) rfl
      exact ⟨w', m', _, M', R5.OnBytes.path_snoc p₁ (makes_answers mach mk), replies'_snoc r₁ _ _ _ _⟩
  exact key _ subset_rfl
end MoulinHelped.ByteMove.PkWit.Pass
