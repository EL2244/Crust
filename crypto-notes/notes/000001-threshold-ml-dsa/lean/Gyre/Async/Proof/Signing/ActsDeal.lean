import Gyre.Async.Proof.Model.DealingAlg
import Gyre.Async.Proof.Signing.Twin
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c d : Ctx K A P} {x : Proc P A}

@[simp] theorem none_flag (g : Flag) : Faults.none g = false := rfl

theorem map_shift (l : List Val) (f g : Val → A) (a : K) (Δ : Val → A) (dflt : Val) (h : ∀ v ∈ l, g v = f v + a • Δ v) :
    l.map g = (l.map f).mapIdx fun n y => y + a • Δ (l.getD n dflt) := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_mapIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1),
    Option.getD_some]
  exact h _ (List.getElem_mem _)

theorem countedHere_b {s : Sid P A} {b i : ℕ} {H : Header P A} (hH : Ctx.countedHere .none x s b i = some H) : H.b = b := by
  unfold Ctx.countedHere at hH
  rcases e : Ctx.gateDeal .none x s b with _ | sts <;> rw [e] at hH
  · cases hH
  · have := List.find?_some hH
    simp only [none_flag, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
theorem tests_counted {s : Sid P A} {b i : ℕ} {H : Header P A} (hH : Ctx.countedHere .none x s b i = some H) :
    Tests x s i H := Or.inr (by rw [countedHere_b hH]; exact hH)
theorem stubsOk_position {s : Sid P A} {i l : ℕ} {H : Header P A} {lvs : List (Leaf P A)}
    (hok : c.stubsOk .none s i H l lvs = true) : l ∈ s.members ∧ l ≠ i := by
  obtain ⟨-, hn, ha, -⟩ := Dealing.stubsOk_spec hok
  obtain ⟨lf, hlf⟩ := List.exists_mem_of_length_pos (by omega : 0 < lvs.length)
  exact ⟨(Dealing.stubOk_spec (ha lf hlf)).1, (Dealing.stubOk_spec (ha lf hlf)).2.1⟩
theorem relay_congr {c c' : Ctx K A P} {x x' : Proc P A} {s : Sid P A} {b i l : ℕ} {hs : List ℕ}
    (h1 : (c'.live x' s).map (·.1) = (c.live x s).map (·.1)) (h2 : Ctx.countedHere .none x' = Ctx.countedHere .none x)
    (h3 : ∀ q, x'.has (.failed s b i q) = x.has (.failed s b i q)) (h4 : c'.onHeld .none x' = c.onHeld .none x)
    (h5 : Ctx.complaintOf .none x' = Ctx.complaintOf .none x) (h6 : x'.madeTo = x.madeTo) (h7 : c'.cols = c.cols)
    (h8 : c'.atPosition = c.atPosition) (h9 : ∀ j sh H q, c.live x s = some (j, sh) → Ctx.countedHere .none x s b i = some H →
      s.party i = some q → x.has (.failed s b i q) = true →
      c'.helpFrom .none x' s b i H j = c.helpFrom .none x s b i H j) :
    c'.actRelay .none x' s b i l hs = c.actRelay .none x s b i l hs := by
  unfold Ctx.actRelay
  rw [h2, h4, h5, h6, h7, h8]
  rcases e0 : c.live x s with _ | ⟨j, sh⟩ <;> rcases e0' : c'.live x' s with _ | ⟨j', sh'⟩ <;> rw [e0, e0'] at h1
  · rfl
  · cases h1
  · cases h1
  obtain rfl : j' = j := Option.some.inj h1
  rw [Option.bind_some, Option.bind_some]
  refine Option.bind_congr fun H e1 => Option.bind_congr fun q e2 => ?_
  rw [h3]
  by_cases hf : x.has (.failed s b i q) = true
  · rw [h9 j' sh H q e0 e1 e2 hf]
  · rw [if_neg fun k => hf (by simp only [Bool.and_eq_true] at k; simpa using k.1.1.1.1.1.1),
      if_neg fun k => hf (by simp only [Bool.and_eq_true] at k; simpa using k.1.1.1.1.1.1)]
end Gyre.Async.Both
