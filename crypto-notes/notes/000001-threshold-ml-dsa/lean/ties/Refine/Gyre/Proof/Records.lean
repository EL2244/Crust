import Refine.Gyre.Proof.Border
import Refine.Gyre.Proof.Chosen
import Refine.Gyre.Proof.Step
import Refine.Gyre.Proof.Transport
import Refine.Mldsa.Proof.Listed
/-! # The claims on newcomers and on records -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre
variable [gyre.Ext] {O : Party.Oracles}

theorem newcomers (hW : Words64) (hA : Answers O) : Newcomers O := fun task m hx =>
  ⟨fun me i link held h b fresh hh => spec_mono ((receive_heldAs ..).symm ▸ newcomer_receive_spec hW hA me task m hx i link held h hh b fresh)
      fun r ⟨s, h1, h2⟩ => ⟨s, h1, by cases r <;> cases s <;> exact h2⟩,
    fun share s b hs => may_erase_spec hW hA share s hs task m hx b,
    fun share s c b hs hc => may_erase_abandoned_spec hW hA share s hs c hc task m hx b, fun sh s b hs => certified_spec hA task m hx sh s hs b,
    fun _ _ _ _ _ => (spec_ok _).2 rfl, fun b => moved_spec hW hA task m hx b⟩
theorem nameable_iff (c : task.Committee) : Nameable (committee c) ↔ Keyed c := by
  have lk : (committee c).keys.length = c.keys.val.length := by simp [committee, strings]
  have ll : (committee c).links.length = c.links.val.length := by simp [committee, strings]
  unfold Nameable Sized
  rw [lk, ll]
  exact ⟨fun ⟨⟨a, b, d, e, f⟩, g, h⟩ => ⟨g, e, forall_strings.1 f, forall_strings.1 h, a, b, d⟩,
    fun k => ⟨⟨k.range.1, k.range.2.1, k.range.2.2, k.few, forall_strings.2 k.keys⟩, k.size, forall_strings.2 k.links⟩⟩
theorem committee_purpose_spec (c : task.Committee) (hA : Answers O) : task.Committee.purpose c ⦃ r =>
    (r.isSome ↔ Sized (committee c) ∧ ∀ k ∈ (committee c).keys, Mldsa.Filled Fips204.ml87 k) ∧
      ∀ d ∈ r, bytes d.val = (committee c).purpose O ⦄ := by
  unfold task.Committee.purpose task.Committee.purpose_loop
  refine spec_bind (committee_sized_spec c hA) fun o ⟨ho, eo⟩ => ?_
  have ho : o.isSome ↔ Sized (committee c) := ho
  rcases o with _ | a
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    exact (spec_ok _).2 ⟨⟨nofun, fun g => ho.2 g.1⟩, nofun⟩
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  refine spec_bind (all_loop _ (fun i => Mldsa.Filled Fips204.ml87 ((strings c.keys).getD i [])) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e
    have hi : i.val < c.keys.val.length := by simpa using hi
    simp only [task.Committee.purpose_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    refine spec_bind (Mldsa.filled_spec .MlDsa87 _) fun b eb => ?_
    rw [deref_val] at eb
    have eb : b = true ↔ Mldsa.Filled Fips204.ml87 (bytes v.val) := by rw [eb]; exact decide_eq_true_iff
    rw [strings_getD _ hi, ← ev]
    split <;> rename_i q
    · exact (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, eb.1 q⟩, fun h => h.1⟩
    · exact (spec_ok _).2 ⟨_, rfl, nofun, fun h => absurd (eb.2 h.2) q⟩
  · intro it it' x e
    simp [task.Committee.purpose_loop.body, e]
  have lk : (strings c.keys).length = c.keys.val.length := by simp [strings]
  have all : r = true ↔ ∀ k ∈ strings c.keys, Mldsa.Filled Fips204.ml87 k := by
    rw [h]
    refine ⟨fun g k hk => ?_, fun g => ⟨rfl, fun j _ hj => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hk
      have := g.2 j (by simp) (by simpa [lk] using hj)
      rwa [List.getD_eq_getElem _ _ hj] at this
    · have hj : j < (strings c.keys).length := by simpa [lk] using hj
      rw [List.getD_eq_getElem _ _ hj]; exact g _ (List.getElem_mem hj)
  split <;> rename_i q
  · exact (spec_ok _).2 ⟨⟨fun _ => ⟨ho.1 rfl, all.1 q⟩, fun _ => rfl⟩, eo⟩
  · exact (spec_ok _).2 ⟨⟨nofun, fun g => absurd (all.2 g.2) q⟩, nofun⟩
theorem records (hW : Words64) (hA : Answers O) : Records O := by
  refine ⟨fun seed => spec_mono (identity_new_spec seed) fun r ⟨h1, h2⟩ => ?_,
    fun me context what fresh s hs => ⟨spec_mono (identity_sign_spec me context what fresh hA) fun r hr => ?_,
      spec_mono (host_sign_spec me context what fresh hA) fun r hr => ?_⟩,
    fun me link purpose fresh => link_record_spec me link purpose fresh hA,
    fun c hc => ⟨committee_purpose_spec c hA, committee_valid_spec c hc hA, fun v => committee_name_spec c (.of_valid v) hA⟩, share_to_bytes_spec hA,
    fun b => spec_mono (share_from_bytes_spec hA b) fun r ⟨h1, h2⟩ => ?_, fun context m hm => request_is hW context m hm,
    fun key rho t context m hk => ⟨mu_of_spec hk m, spec_mono (mu_spec hk context m) fun r ⟨h1, h2⟩ => ?_⟩,
    fun me record key rho t context m fresh hk hm => spec_mono (approval_spec hW hA me record key rho t hk context m hm fresh) fun r hr => ?_,
    ⟨(spec_ok _).2 rfl, fun b => ?_, fun h => by cases h <;> exact (spec_ok _).2 rfl⟩,
    fun k => ⟨(spec_ok _).2 rfl, (spec_ok _).2 (deref_val _), (spec_ok _).2 (deref_val _), (spec_ok _).2 rfl⟩,
    fun c => ⟨by rw [nameable_iff]; exact committee_name_total c hA, fun i => link_key_total c i hA⟩⟩
  · cases r with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Option.not_isSome_iff_eq_none] at h1; simp [h1]
    | some id => obtain ⟨e1, e2⟩ := h2 id rfl; simp [e1, e2]
  · rw [hr, hs, identity_sign_eq]
  · rw [hr, hs, identity_sign_eq]
  · cases r with
    | none => intro m e1 e2 e3 e4 e5 he; obtain ⟨s, hs, -⟩ := h2 m e1 e2 he e3 e4 e5; cases hs
    | some s => exact h1 s rfl
  · cases r with
    | none => rw [if_neg fun c => by simpa using h1.2 c]; rfl
    | some mu =>
      have hc := h1.1 rfl
      rw [if_pos hc, Option.map_some, h2 mu rfl]
      simp [Fips204.integerToBytes, Party.formatted, Party.byte, bytes_length]
  · simpa [Party.formatted] using hr
  · obtain ⟨s, e, -⟩ := spec_imp_exists (share_from_bytes_spec hA b)
    simp only [task.HeldShare.read, e, bind_tc_ok, spec_ok]
    cases s <;> exact (spec_ok _).2 rfl
end Refine.Gyre
