import MoulinUnaided.Statement.OneKey
import MoulinUnaided.Proof.Joined.Members
import MoulinUnaided.Proof.EngineWire.RealHash
import MoulinUnaided.Proof.Wire
/-! # The keys of the later rounds are those of the engine, and each input has one key -/
noncomputable section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Finset MoulinUnaided.Joined
variable {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)}

theorem keyFor_of {sid t a b i j} (hi : seat (C := C) (R := R) t a = some i) (hj : seat (C := C) (R := R) t b = some j) :
    keyFor T ((sid, t), min a b, max a b) = .inl (match t with
      | .keygen _ => .inr (T.name sid)
      | .batch old k .. => .inl (k.com.label, old)
      | .reshare old k S _ => if a ∈ S ∧ b ∈ S then .inl (k.com.label, old) else .inr (T.name sid), min i j, max i j) := by
  rcases le_total a b with c | c
  · simp only [keyFor, min_eq_left c, max_eq_right c, hi, hj]; cases t <;> rfl
  · simp only [keyFor, min_eq_right c, max_eq_left c, hi, hj, min_comm j i, max_comm j i, and_comm]; cases t <;> rfl
theorem sameKey : SameKey := fun Z C R T sid key i j ok => by
  have on {ρ k} (h : k ∈ (Z.setup C R).on ρ) : Z.member ((Z.setup C R).on ρ) (Z.card k) = some k := member_card ok (subset_refl _) h
  intro s ht hi hj
  have e : T.name sid = s := rfl
  clear_value s
  obtain ⟨⟨ρ | ⟨P, home, no, K⟩ | ⟨P, home, no, ρ⟩⟩, ns⟩ := s
  · rw [keyFor_of (on hi) (on (hj.elim id (·.1))), e]; rfl
  · exact keyFor_of (on (ht.2.1 hi)) (on (ht.2.1 (hj.resolve_right fun q => notMem_empty _ q.1)))
  · have a : Z.card i ∈ P.image Z.card := mem_image_of_mem _ hi
    have si : seat (C := C) (R := R) (taskOf key ⟨.hand P home no ρ⟩) (Z.card i) = some i := by
      simp only [seat, taskOf, if_pos a]; exact on (ht.2.1 hi)
    rcases hj with hj | ⟨hj, no'⟩
    · have b : Z.card j ∈ P.image Z.card := mem_image_of_mem _ hj
      rw [keyFor_of si (by simp only [seat, taskOf, if_pos b]; exact on (ht.2.1 hj))]
      simp only [taskOf, EngineWire.keyOf, if_pos (And.intro a b), if_pos (show i ∈ P ∧ j ∈ P from ⟨hi, hj⟩)]; rfl
    · have b : Z.card j ∉ P.image Z.card := no'
      rw [keyFor_of si (by simp only [seat, taskOf, if_neg b]; exact on hj), e]
      simp only [taskOf, EngineWire.keyOf, if_neg fun q : _ ∧ _ => b q.2, if_neg fun q : i ∈ P ∧ j ∈ P => b (mem_image_of_mem _ q.2)]
theorem oneHandle : OneHandle := fun Z C R T => by
  refine ⟨fun x x' e => (Classical.em (x = x')).imp (congrArg _) fun ne => EngineWire.clash _ ne e,
    fun i j d d' e => (Classical.em _).imp_right fun ne => parting_clash _ _ _ _ _ (fun q => ne (congrArg Prod.fst q)) e,
    fun x x' e => (Classical.em _).imp_right fun ne => ?_⟩
  obtain ⟨l, i, j, v⟩ := x; obtain ⟨l', i', j', v'⟩ := x'
  simp only [Suite.hashed, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, e⟩ := e
  have p := parting_clash T.later.hash _ _ _ _ (fun q => ne (by rw [readView_injective (a₁ := v) (a₂ := v') q])) e
  exact ⟨p.1, T.bytes.injective p.2⟩
end MoulinUnaided.OneKey
