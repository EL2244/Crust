import Aggregate.Built.Statement.OnDemand
import Aggregate.Main
import Aggregate.Outer.Proof.Built

/-! # The built scheme on demand: the proof -/

noncomputable section
namespace Aggregate.Built
open Classical Finset Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form Aggregate.Lazy
open Aggregate.Iop.KeyLists (Addr addr)

theorem form_local (F b S) : Local (F := form F b S) named := by
  intro T T' o h
  have hk : ∀ pk ∈ keys o.list, T (addr pk) = T' (addr pk) := fun pk hp =>
    h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
  have hc : o.claim F T = o.claim F T' := by
    have : mats T o.list = mats T' o.list := List.map_congr_left fun pk hp => by simp only [matrices, hk pk hp]
    simp only [Sub.claim, this]
  refine ⟨fun s => by simp only [form, hc], fun _ => and_congr_right' (and_congr_right'
    (forall₂_congr fun pk hp => by rw [hk pk hp])), fun K w e _ => ?_⟩
  refine congrArg (fun G => signatureOf _ e.1 e.2 (Digest.decode K G _)) (sum_congr rfl fun β hβ => ?_)
  obtain ⟨j, -, rfl⟩ := mem_image.1 hβ
  simp only [matrices]
  by_cases hj : j < (keys o.list).length
  · rw [hk _ (by rw [key, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)]
  · rw [key, List.getD_eq_default _ _ (not_lt.1 hj), h _ List.mem_cons_self]

theorem Proof.onDemand : OnDemand := by
  refine ⟨form_local, fun F₀ sol hs b S U n B hn => ?_⟩
  have he := Outer.Proof.extracts_closed.2 F₀ sol hs
  generalize closedForm F₀ sol = F at B hn he ⊢
  exact (((Lazy.moduleBounds Addr U Fips204.real b).1 (form F b S) named B n Outer.error (form_local F b S) hn).1 addr
    fun _ _ => rfl).1 he

end Aggregate.Built
