import MoulinTables.Witness.Engine.HonestMail
import MoulinTables.Witness.Engine.Sizes
import MoulinTables.Witness.Engine.Chained

/-! # Full batches pass on deployments, a run signs on one, and the row at the widths of its chains has stated sizes -/
noncomputable section
namespace MoulinTables.Run.Passes
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame

open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
theorem residues_K : residues F.R.K = Fintype.card F.R.K := by
  rw [residues, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue F.R.K) ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩).toEquiv.symm

open MoulinTables.Run.Witness MoulinCores in
/-- With the sizes stated and at most 13 levels, the chance of a node is at most 390 / 2^256. -/
theorem node_small (z : Sized F) (top : F.top = 13) (D : F.Deployment) {k ε} (ok : D.Ok k ε) (o : F.Order) (fits : o.Fits) :
    (o.program ((D.rules C C').layout o)).nodeChance ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  have b := (ok.plans o fits).blocks
  have s (f : (F.setting C C').Rg → ℝ≥0∞) : ∑ c, f c = f .two + f (.more false) + f (.more true) := by
    rw [← sum_subset (subset_univ {.two, .more false, .more true}) (by rintro (_ | m | _ | _) _ h <;> first | exact m.elim | simp at h),
      sum_insert (by simp), sum_pair (by simp), add_assoc]
  have r₁ : residues ((F.setting C C').ring .two).Λ = 2 ^ 256 := (residues_K (F := F)).trans z.fields.1
  have r₂ : residues ((F.setting C C').ring (.more false)).Λ = 2 ^ 256 := z.fields.2.1
  have r₃ : residues ((F.setting C C').ring (.more true)).Λ = 2 ^ 256 := z.fields.2.2.2
  have l₁ : (((o.program ((D.rules C C').layout o)).blocks .two).length : ℝ≥0∞) ≤ 13 := by exact_mod_cast (b false).1.trans top.le
  have l₂ : (((o.program ((D.rules C C').layout o)).blocks (.more false)).length : ℝ≥0∞) +
      ((o.program ((D.rules C C').layout o)).blocks (.more true)).length ≤ 13 := by
    have := (b true).1.trans top.le
    have : ((o.program ((D.rules C C').layout o)).blocks (.more false)).length + ((o.program ((D.rules C C').layout o)).blocks (.more true)).length ≤ 13 := by
      cases e : (D.plan o).small <;> simpa [Order.program, Deployment.rules, Plan.at, e] using this
    exact_mod_cast this
  rw [Program.nodeChance, s, r₁, r₂, r₃, show (26 : ℝ≥0∞) = 13 + 13 by norm_num, add_mul, add_assoc, ← add_mul]
  gcongr

open MoulinTables.Run.Witness MoulinCores in
/-- Nine slots, counted circuits, at most 13 levels, one deployment: a full batch passes for each pair of sets, but for `390/2^256`. -/
theorem row_passes_sized : ∃ F : Frame MoulinTables.Witness.large, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
    Fintype.card F.R.Slot = 9 ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧ (∀ o x, o.Has x.item → ((D.plan o).bundle x).isSome) ∧
    ∀ C C', C ⊆ C'.1 → ∃ write, ∀ g, ∃ back, ∀ s ring known lead, let X := D.rules C C'; let u := Honest.plan X ⟨128, 128, 128, fun _ => g⟩ s ring known write lead back
      mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  let g := counted
  have sz := Sizes.sizes (resize (frame 8 g) 13 5900) rfl ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have room : Roomy (resize (frame 8 g) 13 5900) := ⟨sz.1.trans (by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul sz.1 sz.2.1
      _ < 8 ^ 13 := by norm_num⟩
  let F := resize (frame 8 g) 13 5900
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (nine g 13 5900 n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := Plain.exists_pairs room'
  have z := sized 8 g 13 5900
  have z' : Sized (nine g 13 5900 n) := ⟨z.most, z.hash, z.fields, z.strings⟩
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset MoulinTables.Witness.large.Party)) (n := MoulinTables.Witness.large.f) (by decide)
  obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨s, hs⟩
  obtain ⟨read, rd⟩ := deployed_reads (nine g 13 5900 n) (.refl ℕ)
  have ok : Deployment.Ok (F := nine g 13 5900 n) ⟨fun o => Plain.plan e (bundles o), read⟩ (2 ^ 256) (bits 256) :=
    ⟨MoulinTables.Witness.rows_ok.1, rings_ok 8, nine_ok g 13 5900 n, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok (nine_ok g 13 5900 n).preparers room' e _ o fun x b h =>
      ⟨spare g 13 5900 n (full e' o) rfl, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
      Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
  refine ⟨nine g 13 5900 n, ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩,
    z', Fintype.card_fin 9, rfl, Fintype.card_fin _, _, ok,
    fun o x h => all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h),
    fun C C' h => ?_⟩
  obtain ⟨write, hw⟩ := rd (fun o => Plain.plan e (bundles o)) C C'
  obtain ⟨e''⟩ := exists_pairs room' C C'
  refine ⟨fun _ => write, fun d => ?_⟩
  obtain ⟨back, hb⟩ := reads_back (F := F) (K := packer g 13 5900) (e := e'') (o := ⟨128, 128, 128, fun _ => d⟩) (bits_packs g 13 5900).choose_spec
    fun m => (tower.packs (small 8) MoulinCores.Run.Witness.Nine.fifteen MoulinCores.Run.Witness.Nine.card_small m).choose_spec
  exact ⟨back, fun s ring known lead => (Honest.batch_passes_on_engine _ _ C C' _ _ _ _ s ring known _ lead back ((deploys _ _ _ _ _ ok).1 C C' h)
    ⟨le_rfl, le_rfl, le_rfl⟩ (fun _ => rfl) (fun P r m hm => hw P r m hm) hb).trans (node_small z' rfl _ ok _ ⟨le_rfl, le_rfl, le_rfl⟩)⟩

open MoulinTables.Run.Witness MoulinCores in
/-- One slot, at most 13 levels, 5,900 weights a side, no bundle, one deployment: a full batch of 128 passes for each pair of sets. -/
theorem sized_passes : ∃ F : Frame MoulinTables.Witness.large, Sized F ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧ IsEmpty F.Bundle ∧
    ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧
    ∀ C C', C ⊆ C'.1 → ∀ g s ring known lead back, ∃ write, let X := D.rules C C'; let u := Honest.plan X ⟨128, 128, 128, fun _ => g⟩ s ring known write lead back
      mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ u.prog.nodeChance := by
  let g := counted
  have s := Sizes.sizes (resize (frame 0 g) 13 5900) rfl ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have room : Roomy (resize (frame 0 g) 13 5900) := ⟨s.1.trans (by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul s.1 s.2.1
      _ < 8 ^ 13 := by norm_num⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  have z := sized 0 g 13 5900
  obtain ⟨read, rd⟩ := deployed_reads (resize (frame 0 g) 13 5900) (.refl ℕ)
  have ok : Deployment.Ok (F := resize (frame 0 g) 13 5900) ⟨fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _), read⟩ (2 ^ 256) (bits 256) :=
    ⟨MoulinTables.Witness.rows_ok.1, rings_ok 0, frame_ok 0 g 13 5900,
    (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok (frame_ok 0 g 13 5900).preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
  refine ⟨resize (frame 0 g) 13 5900, z, rfl, Fintype.card_fin _, Fintype.card_fin _, inferInstanceAs (IsEmpty Empty), _, ok, fun C C' h d s ring known lead back => ?_⟩
  obtain ⟨write, hw⟩ := rd (fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _)) C C'
  exact ⟨fun _ => write, Honest.batch_passes_on_engine _ _ C C' _ _ _ _ s ring known _ lead back ((deploys _ _ _ _ _ ok).1 C C' h)
    ⟨le_rfl, le_rfl, le_rfl⟩ (fun _ => rfl) (fun P r m hm => hw P r m hm) fun _ b => Empty.elim b⟩

open MoulinTables.Run.Witness MoulinCores in
/-- On a deployment of these sizes an honest run with all steps on messages can sign. -/
theorem sized_signs : ∃ F : Frame MoulinTables.Witness.large, Sized F ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧ IsEmpty F.Bundle ∧
    ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧ ∀ C', ∃ write, ∀ S : Finset MoulinTables.Witness.large.Party, #S = 17 → ∀ d lead back msg,
      0 < (real (D.rules ∅ C').profile).Pr (Honest.signingOn 1 (F.mailPorts ∅ C') (Honest.mailCoordinator (D.rules ∅ C') write lead back 1 11 S d msg) msg) := by
  let g := counted
  have s := Sizes.sizes (resize (frame 0 g) 13 5900) rfl ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have room : Roomy (resize (frame 0 g) 13 5900) := ⟨s.1.trans (by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul s.1 s.2.1
      _ < 8 ^ 13 := by norm_num⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  have z := sized 0 g 13 5900
  obtain ⟨read, rd⟩ := deployed_reads (resize (frame 0 g) 13 5900) (.refl ℕ)
  have ok : Deployment.Ok (F := resize (frame 0 g) 13 5900) ⟨fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _), read⟩ (2 ^ 256) (bits 256) :=
    ⟨MoulinTables.Witness.rows_ok.1, rings_ok 0, frame_ok 0 g 13 5900,
    (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok (frame_ok 0 g 13 5900).preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
  refine ⟨resize (frame 0 g) 13 5900, z, rfl, Fintype.card_fin _, Fintype.card_fin _, inferInstanceAs (IsEmpty Empty), _, ok, fun C' => ?_⟩
  obtain ⟨write, hw⟩ := rd (fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _)) ∅ C'
  have one : Subsingleton (resize (frame 0 g) 13 5900).R.Slot := Fintype.card_le_one_iff_subsingleton.1 (Fintype.card_fin 1).le
  exact ⟨fun _ => write, fun S hS d lead back msg => Honest.run_signs_on_engine _ _ C' _ _ 1 11 _ S d msg _ lead back
    ((deploys _ _ _ _ _ ok).1 ∅ C' (empty_subset _)) (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 4 ≤ 256 by norm_num)))
    (z.most ▸ by norm_num) (Subsingleton.elim ..) (Subsingleton.elim ..) (subset_univ _) hS le_rfl
    (by rw [MoulinTables.Witness.large, MoulinTables.Witness.row]) le_rfl (by decide) (fun _ => rfl) (fun P r m hm => hw P r m hm)
    fun _ b => Empty.elim b⟩

open MoulinTables.Run.Witness MoulinCores in
/-- The row at the widths of its chains, with its sizes stated. -/
theorem chained_sized : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { MoulinTables.Witness.large with dev := devs 17 d }
    ∃ F : Frame p, Sized F ∧ Fintype.card F.R.Slot = 1 ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ IsEmpty F.Bundle ∧
      ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ read, ∃ layout,
        Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (2 ^ 256) (bits 256) := by
  obtain ⟨d, fit, ok⟩ := MoulinTables.Witness.chains_met MoulinTables.Witness.large (by simp)
  have s := Sizes.sizes (resize (frame 0 counted) 13 5900) rfl ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have room₀ : Roomy (resize (frame 0 counted) 13 5900) := ⟨s.1.trans (by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul s.1 s.2.1
      _ < 8 ^ 13 := by norm_num⟩
  have room : Roomy (resize (frameAt (frame 0 counted) (devs 17 d)) 13 5900) := ⟨room₀.pairs, room₀.levels⟩
  have z := sized 0 counted 13 5900
  refine ⟨d, fit, resize (frameAt (frame 0 counted) (devs 17 d)) 13 5900, ⟨z.most, z.hash, z.fields, z.strings⟩, Fintype.card_fin 1, rfl, Fintype.card_fin _,
    inferInstanceAs (IsEmpty Empty), fun C C' h read => ?_⟩
  have f := frame_ok 0 counted 13 5900
  have r := rings_ok 0
  have F : (resize (frameAt (frame 0 counted) (devs 17 d)) 13 5900).Ok := ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7⟩
  obtain ⟨layout, l⟩ := layouts_exist F.preparers room C C' read
  exact ⟨layout, ok, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, F, l, ⟨(by decide : 1 ≤ 8), h⟩, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩

open MoulinTables.Run.Witness MoulinCores in
/-- One deployment at the widths of fitting chains meets all premises of `DeployedBound`, reads what was written, passes full batches and signs (exact noise). -/
theorem chained_deployed : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { MoulinTables.Witness.large with dev := devs 17 d }
    p.dev = devs 17 d ∧ ∃ F : Frame p, Sized F ∧ Fintype.card F.R.Slot = 1 ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧ IsEmpty F.Bundle ∧
      ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧ (∀ o c, ((D.plan o).blocks c).length = 13) ∧
        (∀ C C', C ⊆ C'.1 → ∃ write, (∀ P r y, (∀ b, y (.coin b) = 0) → (D.rules C C').read P r (write r y) = some y) ∧ ∀ g s ring known lead back,
          let X := D.rules C C'; let u := Honest.plan X ⟨128, 128, 128, fun _ => g⟩ s ring known write lead back
          mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞))) ∧
        ∀ C', ∃ write, ∀ S : Finset p.Party, #S = 17 → ∀ g lead back msg,
          0 < (real (D.rules ∅ C').profile).Pr (Honest.signingOn 1 (F.mailPorts ∅ C') (Honest.mailCoordinator (D.rules ∅ C') write lead back 1 11 S g msg) msg) := by
  obtain ⟨d, fit, pok⟩ := MoulinTables.Witness.chains_met MoulinTables.Witness.large (by simp)
  have s := Sizes.sizes (resize (frame 0 counted) 13 5900) rfl ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have room₀ : Roomy (resize (frame 0 counted) 13 5900) := ⟨s.1.trans (by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul s.1 s.2.1
      _ < 8 ^ 13 := by norm_num⟩
  let G := resize (frameAt (frame 0 counted) (devs 17 d)) 13 5900
  have room : Roomy G := ⟨room₀.pairs, room₀.levels⟩
  have z₀ := sized 0 counted 13 5900
  have z : Sized G := ⟨z₀.most, z₀.hash, z₀.fields, z₀.strings⟩
  have f := frame_ok 0 counted 13 5900
  have r := rings_ok 0
  have fo : G.Ok := ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  obtain ⟨read, rd⟩ := deployed_reads G (.refl ℕ)
  have ok : Deployment.Ok (F := G) ⟨fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _), read⟩ (2 ^ 256) (bits 256) :=
    ⟨pok, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, fo, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room e _ o nofun,
      Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
  refine ⟨d, fit, rfl, G, z, Fintype.card_fin 1, rfl, Fintype.card_fin _, Fintype.card_fin _, inferInstanceAs (IsEmpty Empty), _, ok,
    fun _ _ => List.length_replicate, fun C C' h => ?_, fun C' => ?_⟩
  · obtain ⟨write, hw⟩ := rd (fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _)) C C'
    exact ⟨fun _ => write, hw, fun g s ring known lead back => (Honest.batch_passes_on_engine _ _ C C' _ _ _ _ s ring known _ lead back ((deploys _ _ _ _ _ ok).1 C C' h)
      ⟨le_rfl, le_rfl, le_rfl⟩ (fun _ => rfl) (fun P r m hm => hw P r m hm) fun _ b => Empty.elim b).trans (node_small z rfl _ ok _ ⟨le_rfl, le_rfl, le_rfl⟩)⟩
  · obtain ⟨write, hw⟩ := rd (fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _)) ∅ C'
    have one : Subsingleton G.R.Slot := Fintype.card_le_one_iff_subsingleton.1 (Fintype.card_fin 1).le
    exact ⟨fun _ => write, fun S hS g lead back msg => Honest.run_signs_on_engine _ _ C' _ _ 1 11 _ S g msg _ lead back
      ((deploys _ _ _ _ _ ok).1 ∅ C' (empty_subset _)) (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 4 ≤ 256 by norm_num)))
      (z.most ▸ by norm_num) (Subsingleton.elim ..) (Subsingleton.elim ..) (subset_univ _) hS le_rfl
      (show MoulinTables.Witness.large.rank = _ by rw [MoulinTables.Witness.large, MoulinTables.Witness.row]) le_rfl (show 17 ≤ 25 by decide) (fun _ => rfl) (fun P r m hm => hw P r m hm)
      fun _ b => Empty.elim b⟩

end MoulinTables.Run.Passes
