import QuorumLock.Proof.Opening.Search
import QuorumLock.Proof.Opening.Tests
/-! # The search and the tests together -/
open Polynomial
namespace QuorumLock.Opening
variable {F ι : Type} [Field F] [DecidableEq ι]

theorem finds_keys_core {T r0 f : ℕ} (hq : 0 < T) (rej : ι → ι → Prop) [DecidableRel rej] (W0 Corrupt : Finset ι)
    (x : ι → F) (hx : Function.Injective x) (c : Fin T → F[X]) (hc : (c ⟨0, hq⟩).natDegree ≤ f)
    (rows : ι → F[X]) (hdeg : ∀ j, (rows j).natDegree ≤ f)
    (w : Premises rej T r0 W0 Corrupt (fun j => rows j ≠ row c (x j)) f) (hr : f < 2 * r0) (hr1 : r0 ≤ f + 1)
    (h2 : 2 * f < T) (pass : ι → F → Prop) [∀ i v, Decidable (pass i v)]
    (quorum : ∀ i ∈ W0, i ∉ Corrupt → ∀ v, pass i v → v = (c ⟨0, hq⟩).eval (x i))
    (hpass : ∀ i ∈ W0, i ∉ Corrupt → pass i ((c ⟨0, hq⟩).eval (x i)))
    (L : List (Finset ι)) (run : Run rej T r0 W0 L) :
    L.length + r0 ≤ f + 3 ∧ (∃ J ∈ L, Kept T x pass W0 (interp J x rows) ∧ interp J x rows = c ⟨0, hq⟩) ∧
      ∀ J ∈ L, Kept T x pass W0 (interp J x rows) → interp J x rows = c ⟨0, hq⟩ := by
  obtain ⟨hlen, J, hJ, hcard, htrue⟩ := search_finds (rej := rej) (T := T) (r0 := r0) W0 Corrupt _ f w hr hr1 L run
  have hint : interp J x rows = interp J x (fun j => row c (x j)) := by
    unfold interp; refine Finset.sum_congr rfl fun j hj => ?_
    have := htrue j hj; push Not at this; rw [this]
  obtain ⟨e, k⟩ := true_kept hq J W0 Corrupt hcard x hx.injOn c pass hpass w.quorum
  refine ⟨hlen, ⟨J, hJ, hint ▸ k, hint.trans e⟩, fun J' _ k' => ?_⟩
  exact kept_eq T f x hx pass W0 Corrupt w.few _ _ (interp_deg J' x rows f fun j _ => hdeg j) hc quorum h2 k'

theorem finds_keys_local : FindsKeys := by
  intro F ι _ _ T r0 f hT rej _ W0 C x c rows pass _ L hx hc hdeg w hr hr1 h2 hon hpass run
  classical
  obtain ⟨a, ⟨J, hJ, k, e⟩, b⟩ := finds_keys_core hT rej W0 C x hx c hc rows hdeg w hr hr1 h2
    (fun i v => pass i v ∧ (i ∉ C → v = (c ⟨0, hT⟩).eval (x i))) (fun i _ hi v h => h.2 hi)
    (fun i hi hi' => ⟨hpass i hi hi', fun _ => rfl⟩) L run
  refine ⟨a, ⟨J, hJ, k.trans (Finset.card_le_card fun i hi => ?_), e⟩, fun J' hJ' k' => b J' hJ' ?_⟩
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2.1⟩
  · refine k'.trans (Finset.card_le_card fun i hi => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨h1, h2, fun hi' => hon J' hJ' i h1 hi' h2⟩

end QuorumLock.Opening
