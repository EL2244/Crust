import Refine.NunatakCores.Proof.Layout.Batch
/-! # Dealers and panels, on any number of slots -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open Refine.SeedEngine.Batch (listed)
open nunatak_cores.profile (Profile Roles)
variable {p : Profile} {r : Roles}

theorem order_nodup (S P : ℕ) : (order S P).Nodup := by
  refine List.nodup_append.2 ⟨(List.nodup_range.filter _).filter _, List.nodup_range.filter _, fun a ha b hb e => ?_⟩
  subst e
  have := (List.mem_filter.1 ha).2; have := (List.mem_filter.1 hb).2; simp_all
theorem order_len (hr : IsRoles p r) : (order r.signers.val r.preparers.val).length = preparing p := by
  have := hr.length; rwa [← nats_length, hr.2] at this
theorem order_mem (hr : IsRoles p r) {j} (h : j ∈ order r.signers.val r.preparers.val) : j ∈ members r.preparers.val :=
  (List.mem_append.1 h).elim (fun h => mem_listed.1 (List.mem_of_mem_filter h)) fun h => hr.1.2.2.1 (mem_listed.1 h)
theorem preparing_ge (hp : Row p) (s : ℕ) : firstDealer p s + (2 * p.f.val + 1) ≤ preparing p := by
  have := hp.slots
  unfold firstDealer preparing
  split <;> split <;> omega
theorem dealers_le (hp : Row p) : dealers p ≤ 2 * p.f.val + 1 :=
  hp.onChain (P := fun _ e c => (if c.lines.length = 1 then e else c.D) ≤ 2 * e + 1) (by decide)
theorem chain_inner_le (hp : Row p) : (chain p).inner.length ≤ 8 := hp.onChain (P := fun _ _ c => c.inner.length ≤ 8) (by decide)
theorem helpers_card (hr : IsRoles p r) : (members r.preparers.val \ members r.signers.val).card + T p = preparing p := by
  obtain ⟨a, b, d, -⟩ := hr.1
  rw [← a, ← b]; exact Finset.card_sdiff_add_card_eq_card d
/-- A panel has as many members as its size, and they prepare. -/
theorem panel_facts (hr : IsRoles p r) {size : ℕ} (hs : size ≤ preparing p) (v : ℕ) :
    panel r.signers.val r.preparers.val size v ⊆ members r.preparers.val ∧ (panel r.signers.val r.preparers.val size v).card = size := by
  have a := hr.1.1
  have l := order_len hr
  have hh := helpers_card hr
  have t0 : 0 < T p := by unfold T; omega
  unfold panel
  dsimp only
  rw [a]
  generalize (members r.preparers.val \ members r.signers.val).card = h at hh
  have idx : ∀ k, (if k < h then k else h + (k - h + v) % T p) < (order r.signers.val r.preparers.val).length := fun k => by
    have := Nat.mod_lt (k - h + v) t0
    split <;> omega
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    exact order_mem hr (get_mem (idx k))
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy e
  dsimp only at e
  rw [getElem!_pos (order r.signers.val r.preparers.val) _ (idx _), getElem!_pos (order r.signers.val r.preparers.val) _ (idx _)] at e
  have e := (List.Nodup.getElem_inj_iff (order_nodup ..)).1 e
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  split at e <;> split at e <;> try omega
  have := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' v (show _ ≡ _ [MOD T p] from Nat.add_left_cancel e))
    (show _ < T p by omega) (show _ < T p by omega)
  omega
theorem run_le (hp : Cores p) (side : ℕ) {s : ℕ} (hs : s < p.slots.val) : ∀ y ∈ runs p (size p side) s, y.2 ≤ groupsIn p side s := by
  have := (by decide +kernel : ∀ x ∈ shapes, ∀ n ∈ [1280, 1536, 768, 512, 256], ∀ s < x.2, ∀ y ∈ runs' x.1 x.2 n s, y.2 ≤ (runs' x.1 x.2 n s)[0]!.2)
  exact this _ hp.shape _ ((sized p side).mem hp) s hs

end Refine.NunatakCores.Proof.Pass
