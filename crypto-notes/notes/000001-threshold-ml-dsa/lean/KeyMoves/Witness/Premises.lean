import KeyMoves.Witness.Moves
import KeyMoves.Witness.Instance

/-! # The premises of the claims can be tested on a state, and the table for written courses -/
namespace KeyMoves.Witness
open Finset Function Common
variable {T : Sorts} (D : Design T) (st : State T)

instance (K G) : Decidable (Seated st K G) := by unfold Seated; infer_instance
instance (K G g) : Decidable (Serving st K G g) := by unfold Serving; infer_instance
instance (K R j) : Decidable (Stores st K R j) := by unfold Stores; infer_instance
instance (z : Move T) : Decidable (z.Ready st) := by unfold Move.Ready; infer_instance
instance (K kind G z) : Decidable (Recorded st K kind G z) := by unfold Recorded; infer_instance
instance (y : Layout) (L K kind) : Decidable (y.Fits D L K kind) := by infer_instance
instance (K kind G I) : Decidable (Ready D st K kind G I) := by unfold Ready; infer_instance
instance (x : Local T) (R g v) : Decidable (x.Holds R g v) := by unfold Local.Holds; infer_instance

/-- The premises of `NotLost`, but the one on the settings of voters. -/
def Faults (σ : Setting T) (G : Genesis T) : Prop := st.gens σ = some G ∧ G.first.setting = σ ∧ G.first.Ok D ∧
  ∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound D st K j) ≤ K.f
instance (σ G) : Decidable (Faults D st σ G) :=
  decidable_of_iff (st.gens σ = some G ∧ G.first.setting = σ ∧ G.first.Ok D ∧
    ∀ y ∈ (σ, G.first) :: st.past.triggers, y.1 = σ → #(y.2.all.filter fun j => ¬ Sound D st y.2 j) ≤ y.2.f)
    (and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h K hK => h (σ, K) (by simpa using hK) rfl,
      fun h y hy e => h y.2 (by subst e; rcases List.mem_cons.1 hy with e | e; exacts [.inl (congrArg Prod.snd e), .inr e])⟩)))
/-- The premise of `NotLost` on the settings of voters. -/
abbrev OneChain (σ : Setting T) (G : Genesis T) : Prop := ∀ K ∈ voters G.first (st.chain σ), K.setting = σ
/-- The conclusion of `NotLost`. -/
def Kept (σ : Setting T) (G : Genesis T) : Prop := ∃ K, (K = G.first ∨ (σ, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain σ)) ∧
  (∀ j p, K.line j = some (p, p) → Sound D st K j → (st.place p).gone = false) ∧
  ∃ R Q, Q ⊆ K.all ∧ K.f + 1 ≤ #Q ∧ ∀ j ∈ Q, Sound D st K j ∧
    ∃ p v, K.line j = some (p, p) ∧ (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v
theorem notLost_iff : NotLost ↔ ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
    ∀ σ G, Faults D st σ G → OneChain st σ G → Kept D st σ G := by
  have (T : Sorts) (D : Design T) (st : State T) : (∀ σ G, Faults D st σ G → OneChain st σ G → Kept D st σ G) ↔ _ :=
    ⟨fun h σ G a b c d e => h σ G ⟨a, b, c, e⟩ d, fun h σ G a d => h σ G a.1 a.2.1 a.2.2.1 d a.2.2.2⟩
  simp only [this]; rfl
/-- The first committee, and each committee that has voted and caused an erasure, has a sound place that has erased, or at most `f` sound places with a
row or a first point under `R`. -/
def Gone (σ : Setting T) (G : Genesis T) (R : T.Name) : Prop := ∀ y ∈ (σ, G.first) :: st.past.triggers.filter (·.2 ∈ voters G.first (st.chain σ)), y.1 = σ →
  (∃ j ∈ y.2.all, y.2.line j = some (y.2.owner j, y.2.owner j) ∧ Sound D st y.2 j ∧ (st.place (y.2.owner j)).gone = true) ∨
  #(y.2.all.filter fun j => Sound D st y.2 j ∧ let x := st.place (y.2.owner j); x.rows.isEmpty = false ∨ (x.firsts R).isSome) ≤ y.2.f
instance (σ G R) : Decidable (Gone D st σ G R) := by unfold Gone; infer_instance
theorem not_kept {σ : Setting T} {G : Genesis T} (h : ∀ R, Gone D st σ G R) : ¬ Kept D st σ G := by
  rintro ⟨K, hK, h₁, R, Q, hQ, hf, h₂⟩
  rcases h R (σ, K) (by simpa using hK) rfl with ⟨j, -, a, b, c⟩ | c
  · simp [h₁ j _ a b] at c
  · refine absurd (hf.trans ((card_le_card fun j hj => mem_filter.2 ⟨hQ hj, (h₂ j hj).1, ?_⟩).trans c)) (by simp)
    obtain ⟨p, v, e, -, ⟨_, -, -, row, e', -⟩ | e'⟩ := (h₂ j hj).2 <;> simp only [Com.owner, e, Option.getD_some]
    · exact .inl (by cases hx : (st.place p).rows <;> simp [hx] at e' ⊢)
    · exact .inr (by simp [e'])

/-- The table of the written courses: four residues of a number that is formed from key and label. -/
def table (z : Pos T₀) : Val T₀ := let h := code z.1 % 2305843009213693951 * 1000081 + z.2 % 2305843009213693951
  ((((h % 1000003 : ℕ), (h % 1000033 : ℕ)), (h % 1000037 : ℕ)), (h % 1000039 : ℕ))
/-- The steps of the model. -/
abbrev model : Steps := fun _ => step
/-- Steps in the small instance, where the listed places are named. -/
abbrev Steps.beside (f : Steps) (named : List Place) := f T₀ (design named) (picks (design named))
theorem ClaimIn.at_end {α : Type} {f P named} (h : ClaimIn f P) {c : Script T₀ α} {r} (e : r ∈ c.ends (f.beside named) table) : P T₀ (design named) r.2.1 :=
  (h _ _ _ name_inj).at_end e

end KeyMoves.Witness
