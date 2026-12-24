import ValueLanes.LaneEndTheorem
import FreeLane.FixedLaneInterface
import FreeLane.IsolationTreeSound
/-! okL meets all premises of the soundness theorems for an image with a lane. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher Rows SliceQuantum TL
section
open ReferenceVerifier SlotProgramsModel Vk Rgs IndexMaps
/-- the reference tree behind any lane with this interface; the extractor is the reference's -/
noncomputable def _root_.TowerProofs.SliceQuantum.TL.Rf.iso {k : Vk} {q l p s J} (h : k.GoodU q l p s) (j : k.lnOk J = true) : Rf k := ⟨_, k.refI J, _, fun T o J => (clK 1024 k q l p s (fun _ => ()) T o J).ln, fun tv ρ y => runI_ok (C := cx0 1024 tv ρ y) h,
  IOP.Safe.mono le_rfl (fun T o _ y J m => by
    have a : J / 8 < 2 ^ k.f.gg := by rw [pow_add] at m; omega
    have c := brev_lt 3 (J % 8)
    have := y.2 (J / 8 + 2 ^ k.f.gg * IndexMaps.brev 3 (J % 8)) (by rw [pow_add]; have := Nat.mul_le_mul_left (2 ^ k.f.gg) (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; omega)
    rwa [show k.nat _ = J by rw [Vk.nat, (dm a _).1, (dm a _).2, brev_brev (by omega)]; omega] at this) (safeI dK0 h (by show 4096 ≤ 1 + 4 * 1024; omega) j)⟩
end
attribute [local irreducible] fdW cdP SliceQuantum.nlOf ky asc OP.calls fdR E KeccakPerm.kL in
theorem setW_ok (I : Im) (h : setW I = true) : (∀ π hJ, ∃ D0, (∃ ω, ω ∈ (ideal π hJ).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero π e) ∧ ¬ (sig π).Col (· ∈ D0) ∧ ∃ y, (fdW I).Runs (prim π (· ∈ D0)) y ∧ fdR I = (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)) ∧
    ∀ π hK, π.kf = false → ∃ D0, (∃ ω, ω ∈ (FamilyFormats.ideal π hK).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ FamilyFormats.Wf π e.1) ∧ (cdP I 0).Runs (KeccakPrograms.ByteWires.onL (FamilyFormats.prim π (· ∈ D0))) ((cdP I 0).run KeccakPerm.kL) := by
  simp only [setW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, OP.callT_eq, List.append_nil] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, n1, n2, n3, n4⟩ := h
  have fn := fun c m => OP.calls_fn E (fdW I) c (List.mem_reverse.mp m)
  refine ⟨fun π hJ => ?_, fun π hK k => ?_⟩
  · obtain ⟨D, x1, x2, x3, x4, x⟩ := setH (π := π) (hJ := hJ) (((fdW I).calls E).reverse.map (·.1)) (List.forall_mem_map.mpr fun c m => by obtain ⟨p, q, r⟩ := a c m; rw [← fn c m]; exact ⟨p, by simpa using q, fun z => r (by rw [z])⟩)
      (by rw [List.map_map, List.map_congr_left (g := fun c => low c.2) fun c m => by rw [fn c m]; rfl]; exact asc_nd (fun d : Rows.D => d.a.toNat <<< 64 + d.b.toNat) b)
    refine ⟨D, x1, x2.trans (by rwa [List.length_map]), x3, x4, _, OP.runs_of_calls E _ fun c m => ?_, n4⟩
    have := x _ (List.mem_map_of_mem (List.mem_reverse.mpr m)); rwa [← fn c (List.mem_reverse.mpr m)] at this
  · obtain ⟨D, x1, x2, x3, x⟩ := setK (π := π) (hJ := hK) (((cdP I 0).calls KeccakPerm.kL).reverse.map fun c => (fun i => c.1.getD i 0, fun i => c.2.getD i 0))
      (List.forall_mem_map.mpr fun y m => by rw [FamilyFormats.kind, FamilyFormats.TL, k]; exact c y m) (by rw [List.map_map, List.map_map]; exact ⟨asc_nd ky d, asc_nd ky e⟩)
    exact ⟨D, x1, x2.trans (by rwa [List.length_map]), x3, OP.runs_of_calls KeccakPerm.kL _ fun c m => x _ (List.mem_map_of_mem (by simp [m]))⟩
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
attribute [local irreducible] opn okW okA setW hdW hw Im.disj t1 pinF ReferenceVerifier.Vk.lnOk ReferenceVerifier.Vk.refI ReferenceVerifier.Vk.ref in
theorem okL_all {m} {aL : AdL τ ρ} {row GC J pin} (o : okL (opn m) (adv m).1 (adv m).2 aL row GC J pin = true) : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ setW (opn m) = true ∧ (opn m).disj = true ∧
    ∃ i : (fam1 adv).ι, i.1 = m ∧ ∃ (r : Rf ((tH i).vk 0)) (g : _), okA (opn i.1) (adv i.1).1 (adv i.1).2 g = true ∧ g ((tH i).vk 0) = r.ref := by
  have k := tasks_iff.1 (Bool.and_eq_true_iff.1 o).2
  obtain ⟨p, i, rfl⟩ := (OneFin (adv := adv)).1 _ _ _ _ _ (k _ (.head _))
  refine ⟨p, k _ (.tail _ (.tail _ (.head _))), k _ (.tail _ (.tail _ (.tail _ (.head _)))), i, rfl, ?_⟩
  have u := k _ (.tail _ (.head _))
  cases J with
  | none => exact ⟨.plain (okA_el u).1, _, u, rfl⟩
  | some J => have u := Bool.and_eq_true_iff.1 u; exact ⟨.iso (okA_el u.2).1 u.1, _, u.2, rfl⟩
theorem okM_all {m} {aL : AdL τ ρ} {row GC pin} (o : okM (opn m) (adv m).1 (adv m).2 aL row GC pin = true) : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ setW (opn m) = true ∧ (opn m).disj = true ∧
    ∃ i : (fam1 adv).ι, i.1 = m ∧ ∃ (r : Rf ((tH i).vk 0)) (g : _), okA (opn i.1) (adv i.1).1 (adv i.1).2 g = true ∧ g ((tH i).vk 0) = r.ref := okL_all (J := lane _ _ _ GC) o
#print axioms okM_all
#print axioms setW_ok
#print axioms okL_all
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
