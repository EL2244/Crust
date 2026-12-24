-- Counterpart under static corruption: `MoulinMajority.Proof.EarlyGive`.
import MoulinMajority.Adaptive.Static.Proof.EarlyDith
import MoulinMajority.Adaptive.Static.Proof.EarlyRid
import MoulinMajority.Adaptive.Static.Proof.Packed.SumSeats
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {U : Above G} (ρ : Task G → Plan)

theorem none_drew {w : World G} (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (ha : w.runs[c]? = some a)
    (h1 : a.transcript.past.length = 1) {k : ℕ} (hk : w.index a.transcript = some k) : ¬ w.DrewAt k a.party := by
  rintro ⟨a', ha', s, -, m2, m3, m4⟩
  obtain ⟨c', hc'⟩ := List.getElem?_of_mem ha'
  obtain ⟨e1, e2⟩ := rid_of_index m2 hk
  have n : a.transcript.past ≠ [] := fun z => by simp [z] at h1
  have n' : a'.transcript.past ≠ [] := fun z => by simp [z] at m3
  have f := ((hw.toTidy.runs c a ha).mate n).1
  have f' := ((hw.toTidy.runs c' a' hc').mate n').1
  rw [early_mate_congr w e1, s, f] at f'
  cases f'
  omega
theorem mix_dith (μ : Mode G (Laws U)) (hμ : ∀ w a, μ.dither w a = U.pick (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow))
    (k : ℕ) (T : Table G) {D : Finset (Party G)} {j : Party G} (hj : j ∉ D) (v : Party G → Fin 64 → Pair) {w : World G}
    (hw : w.Sane ρ) {c r p a f} (ha : w.runs[c]? = some a) (s : U.σ) :
    Mix (seatDith j) (fun y : (Response G × World G) × U.σ => ¬ w.DrewAt k j ∧ y.1.2.DrewAt k j)
      ((w.drawn (μ.givenOn k T D v) ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replyRest (μ.givenOn k T D v) c a r p f) s)
      fun x => (w.drawn (μ.givenOn k T (insert j D) (Function.update v j x)) ⟨a.transcript.task, r :: a.transcript.past⟩ >>=
        replyRest (μ.givenOn k T (insert j D) (Function.update v j x)) c a r p f) s := by
  have e1 (D v) : w.drawn (μ.givenOn k T D v) ⟨a.transcript.task, r :: a.transcript.past⟩ = w.drawn (μ.fixT k T) ⟨a.transcript.task, r :: a.transcript.past⟩ := rfl
  simp only [e1, early_run_bind]
  refine Mix.bind _ fun y hy => ?_
  obtain ⟨d1, d2⟩ := drawn_shape _ w _ s y hy
  obtain ⟨w₁, s₁⟩ := y
  dsimp only at d1 d2 ⊢
  have e2 (D v) : replyRest (μ.givenOn k T D v) c a r p f w₁ = (if Draws a then (if w₁.index (took a r).transcript = some k ∧ a.party ∈ D then
      pure (nth (v a.party)) else μ.dither w₁ (took a r)) else pure a.own.2) >>= fun v' => w₁.settle μ c (heard a r p v') f := rfl
  simp only [e2]
  by_cases dr : Draws a
  swap
  · simp only [if_neg dr]; exact .same _
  simp only [if_pos dr]
  by_cases hs : a.party = j
  swap
  · simp only [mem_insert, hs, false_or, Function.update_of_ne hs]; exact .same _
  subst hs
  by_cases cd : w₁.index (took a r).transcript = some k
  swap
  · simp only [cd, false_and, if_false]; exact .same _
  simp only [cd, hj, mem_insert_self, and_false, and_self, if_false, if_true, Function.update_self, pure_bind, hμ, pick_bind]
  have law : (nth <$> each 64 fun _ => dither (took a r).transcript.task.roundingRow : PMF (ℕ → Pair)) = (seatDith a.party).map nth := by
    rw [seatDith, narrow_home (hw.runs c a ha).task.1 (rounders_old dr.2.1)]; rfl
  rw [law, PMF.bind_map]
  refine Mix.all fun v y hy => ?_
  obtain ⟨b', h1, h2, h3, h4⟩ := settle_shape μ w₁ c _ f s₁ y hy
  have n : a.transcript.past ≠ [] := fun z => by simp [Draws, z] at dr
  have rs : (took a r).transcript.sid = a.transcript.sid := rid_stays rfl (List.suffix_cons _ _) n
  have ik : w₁.index a.transcript = some k := (index_congr w₁ rs).symm.trans cd
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((hw.toTidy.runs c a ha).mate n).2
  obtain rfl : m = k := Option.some.inj ((index_stays d1 hm).symm.trans ik)
  have hc : c < w₁.runs.length := d2 ▸ (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨none_drew ρ hw ha dr.1 hm, b', ?_, h1, ?_, ?_, ?_, ?_⟩
  · rw [h3]; exact List.mem_of_getElem? (by simp [hc] : (w₁.runs.set c b')[c]? = some b')
  · rw [h2, h1]; exact dr.2.1
  · rw [index_eq, h4, h2, ← index_eq]; exact cd
  · rw [h2]; show 2 ≤ (r :: a.transcript.past).length; simp [dr.1]
  · rw [h2]; exact dr.2.2
end MoulinMajority.Adaptive
