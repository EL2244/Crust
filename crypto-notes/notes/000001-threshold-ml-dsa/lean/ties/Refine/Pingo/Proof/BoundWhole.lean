import Refine.Pingo.Statement.BoundWhole
import Refine.Pingo.Proof.BoundKeys
import Refine.Pingo.Proof.Whole
import Refine.Pingo.Proof.LateSteps.Name
/-! # From load to the steps, in the bound forms -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace BoundKeys
theorem loaded_did (C desc kid i cert) : Yields (loaded C desc kid i cert) fun r => r.2.1.did = didOf desc := by
  unfold loaded underKid verified
  refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .then (R := fun y => y.2.did = didOf desc)
    (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .then .need fun _ h => .pure h) ?_
  rintro ⟨ρ, x⟩ h
  refine .bind fun _ => .bind fun _ => ?_
  split
  · exact .bind fun _ => .pure h
  · exact .throw
theorem composes : Composes := by
  intro _ _ C hC hp hm hq hw desc stored cert kid i bd s hs
  obtain ⟨h1, h2⟩ := loads C hC hw tabulates
  have hl := (h1 desc stored cert).2 kid i bd
  rw [hs] at hl
  rcases e : (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes stored.val)).run with _ | _ | ⟨⟨ρ, x, k⟩, t⟩ <;> rw [e] at hl
  · have : (ok (.Ok s) : Result (core.result.Result key.bound.Store Abort)) ⦃ _ => True ⦄ := (spec_ok _).2 trivial
    rw [show (ok (.Ok s) : Result (core.result.Result key.bound.Store Abort)) = .div from hl] at this
    simp at this
  · exact (Wh.of_ok hl).elim
  obtain ⟨st, hf, hb⟩ := Wh.of_ok hl
  refine ⟨ρ, x, k, t, rfl, st, fun h X deal set y hy => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, key.Store.key s.inner set = ok r := by
    obtain ⟨no, yes⟩ := stores hw (coded ρ h (scaleOf ρ) X deal) s.inner x k set (fun _ => rfl) st
    refine (Classical.em _).elim (fun ⟨S, j, a, b⟩ => ?_) fun c => ⟨_, no c⟩
    obtain ⟨r, e, -⟩ := spec_imp_exists (yes S j a b)
    exact ⟨r, e⟩
  have := h2 s set r hr
  rw [hy, spec_ok] at this
  rcases r with k' | _
  swap; · exact this.elim
  obtain ⟨rfl, f, b⟩ := this
  obtain ⟨g, S, j, a1, a2, O, live, a3, a4, ⟨O₀, T, rfl, rot⟩, -⟩ := from_store hp hm hq hw st h X deal set _ hr
  refine ⟨f ▸ hf, b.trans hb, by rw [g, st.1.did]; exact loaded_did _ _ _ _ _ _ _ e, S, j, a1, a2, O₀, T, live, rot, a3, a4, ?_⟩
  have ky := (stores hw (coded ρ h (scaleOf ρ) X deal) s.inner x k set (fun _ => rfl) st).2 S j a1 a2
  rw [hr, spec_ok] at ky
  split at ky
  · obtain ⟨_, ⟨⟩, eg, -, sh⟩ := ky
    exact Late.joined hw _ ρ O₀ T _ _ a3.row.1 rot fun n t q => ⟨hq, eg ▸ st.1.group, sh n t q⟩
  · cases ky

end BoundKeys
end Refine.Pingo
