import Witness.Claims.Outer
import Proof.Api.Exposes
/-! # The right functions of `outer.c` satisfy the statements that refuse the wrong ones -/
namespace PQ.Api.Claims

def makeRow : Row := ⟨make, 6, 2, true, .stores 0 64, [], 0⟩
def useRow : Row := ⟨use, 12, 1, false, .key 0, [], 0⟩

theorem has : ∀ r ∈ [makeRow, useRow, absorbRow], Has text false r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> constructor <;> decide +kernel

theorem exposed {r μ} (hr : r ∈ [makeRow, useRow, absorbRow]) (h : Listed [r] r.name μ) : Exposes (x86 text) (only r.name μ) := by
  rintro B cpu f _ g hc ⟨e, rfl⟩ l
  cases cancel e
  obtain ⟨_, m, -, G⟩ := h g l
  cases List.mem_singleton.1 m
  exact ⟨public_of (has r hr) G hc, refuses_of (has r hr) G.toShaped B⟩

theorem makes : Exposes (x86 text) (only make making) := exposed (r := makeRow) (.head _) (by
  listed 0
  · exact fun _ i o _ h l => by rw [h.2]; decide
  · rintro _ _ ⟨⟩
    exact ⟨by decide, ⟨_, rfl, nofun⟩, fun _ _ _ _ h z => nomatch h.2.symm.trans z⟩)

theorem uses : Exposes (x86 text) (only use «using») := exposed (r := useRow) (.tail _ (.head _)) (by listed 0)

theorem absorbs : Exposes (x86 text) (only absorb absorbing) := exposed (r := absorbRow) (.tail _ (.tail _ (.head _))) (by
  listed 0
  exact List.forall_mem_singleton.2 ⟨_, false, rfl, fun _ _ _ _ a => length_arg a [_] _ rfl rfl a.2.2.2.2, _, _, _, _, _, _, rfl, nofun⟩)

end PQ.Api.Claims
