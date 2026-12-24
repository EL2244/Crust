import Sylvanite.Spec.Code.SumDefs
import Sylvanite.Proof.Impl.ProtoMain
import Sylvanite.Proof.Impl.Erase
import Sylvanite.Proof.Math.Fault
/-! From the value of the sums to the verdict of the comparisons. -/
open Aeneas Aeneas.Std sylvanite_core Result

namespace Sylvanite.Impl.Sum
open Words

theorem OneWord.sum_ne {K} [Words K] {a b : K} (h : OneWord a b) : (words a).sum ≠ (words b).sum := by
  obtain ⟨p, x, y, q, ea, eb, ne⟩ := h
  rw [ea, eb]
  simp only [List.sum_append, List.sum_cons]
  exact fun e => ne (add_right_cancel (add_left_cancel e))

theorem checked_of {K} [Words K] {value : K → Result Check} {Alike : K → K → Prop} (total : Check → W)
    (same : ∀ a b, sum.same a b = .ok (decide (a = b)))
    (val : ∀ x, ∃ c, value x = .ok c ∧ total c = (words x).sum) (complete : ∀ a b, words a = words b → Alike a b) :
    Checked value Alike := by
  have iff : ∀ k c c', value k = .ok c → (intact value c' k = true ↔ c = c') := fun k c c' e => by
    simp [intact, e, same]
  have caught : ∀ a b c, value a = .ok c → (words a).sum ≠ (words b).sum → intact value c b = false := by
    intro a b c e ne
    obtain ⟨ca, ea, ta⟩ := val a
    obtain ⟨cb, eb, tb⟩ := val b
    cases ok_injective (e.symm.trans ea)
    rw [← Bool.not_eq_true, iff _ _ _ eb]
    rintro rfl
    exact ne (ta.symm.trans tb)
  have lasting : ∀ {R} k c (fault : R) (x : Hit K R), value k = .ok c → x.Changed value k c →
      x.reply value fault = fault := by
    intro R k c fault x e h
    have meets : ∀ seen stored, Meets value k c seen stored → ¬ intact value stored seen = true := by
      rintro seen stored (⟨o, rfl⟩ | ⟨o, s⟩)
      · simp [caught _ _ _ e o]
      · exact fun i => s ((iff _ _ _ o).1 i).symm
    exact if_neg fun ⟨b, a⟩ => h.elim (meets _ _ · b) (meets _ _ · a)
  refine ⟨fun k => (val k).imp fun _ h => h.1, complete, fun _ _ => OneWord.sum_ne, fun k c fault r e => ?_, lasting,
    fun k c fault right x e h A m => Fault.oneNumber _ _ _ (fun i q => ?_) A m⟩
  · exact if_pos ⟨(iff _ _ _ e).2 rfl, (iff _ _ _ e).2 rfl⟩
  · rcases h i q with h | h
    · exact .inr (lasting k c fault _ e h)
    · unfold Hit.reply Fault.between
      split
      exacts [h, .inr rfl]

theorem joined {𝒪 : List Byte → Block} [Hashing 𝒪] {s n} (S : Checked sum.server ServerAlike) (T : Api.Tolerates s n) :
    Joined s := by
  obtain ⟨cx, e, T⟩ := T
  refine ⟨cx, e, fun srv c x h ck ec H => S.stops srv c _ _ x ec fun i q => (H i q).imp_right ?_⟩
  rintro (⟨k, w, r⟩ | ⟨y, hy, r⟩)
  · exact .inl (by rw [r, (S.complete _ _ w).1])
  · rw [r]; exact T.single srv y _ _ h ck hy

end Sylvanite.Impl.Sum
