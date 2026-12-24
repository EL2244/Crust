import MoulinTables.Witness.Engine.Specified

/-! # Nine slots with no fold, in three rounds

Bundles, panels and readers are chosen to meet the rules. They are not those of the specification. -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinCores.Run.Witness.Nine (card_big)
open MoulinTables.Witness (large rows_ok chains_met)

/-- Among `3f + 1` preparers a plan in bounds stays in bounds with no fold. -/
theorem unfold_plan {p : Profile} {F : Frame p} (L : F.Plan) (o : F.Order) (h : L.Ok o) (big : 3 * p.f + 1 ≤ #p.preparers) :
    ({ L with blocks := fun _ => [] } : F.Plan).Ok o :=
  ⟨h.panels, h.rows, fun _ => ⟨by simp, by simp⟩, fun c s => by simp [big], h.groups, h.bundles, h.fair, h.sizes⟩
/-- The frame on nine slots with the check ring modulo `2^17`. -/
@[reducible] def pagedLow (σ : ℝ × ℝ) (n : ℕ) : Frame { large with dev := σ } := { paged 8 σ n with small := lower 8 }
/-- The ways into bundles on this frame. -/
def packingLow (σ : ℝ × ℝ) (n : ℕ) : ∀ s, MoulinCores.Run.Witness.Packer ((pagedLow σ n).kind s) 8 := let K := packer counted 13 5900
  fun | .bit => K .bit | .ring m => K (.ring m) | .zero => K .zero | .lane s => K (.lane s) | .wide => K .wide | .key => K .key | .toss => K .toss | .guard => K .guard
theorem low_bits : Bits (Low tower.high 17) 5632 := by
  have ι : Fintype.card tower.high.ι = 256 := Nat.pow_right_injective le_rfl ((card_basis tower.high).trans card_big)
  exact ⟨inferInstance, (card_low tower.high (m := 17) (by norm_num)).trans_le (by rw [ι, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by norm_num))⟩

/-- **The premises hold on nine slots with no fold.** On the row 17 of 25 beside 8, at the widths of chains that fit, a deployment with builds exists with counted circuits, each place in use packed,
no check that folds, and the ring modulo `2^17` for exactly the batches with no kit. Batches hold up to 128, the frame names over `2^48` bundles, and no batch is run. -/
theorem nine_unfolded (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    ∃ F : Frame p, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧ F.small.size = 16 ∧ Fintype.card F.R.Slot = 9 ∧ #F.family ≤ 2 ^ 16 ∧
      ∃ D : F.Deployment, Built D n ∧ ∀ o, (∀ c, (D.plan o).blocks c = []) ∧ ((D.plan o).small ↔ o.kits = 0) ∧ ∀ x, o.Has x.item → ((D.plan o).bundle x).isSome := by
  obtain ⟨d, fit, pok⟩ := chains_met large (by simp)
  let g := counted
  have cnt : g.wide.Counted 55 70 60 ∧ g.narrow.Counted 63 95 70 ∧ g.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have s := Sizes.sizes (resize (frame 8 g) 13 5900) rfl cnt
  have z := sized 8 g 13 5900
  have fo := frame_ok 8 g 13 5900
  have r := rings_ok 8
  refine ⟨d, fit, ?_⟩
  let F := pagedLow (devs 17 d) n
  let m := Fintype.card (Tag F) + F.depth + 1
  let G := repack F (packingLow _ n) m
  have room : Roomy G := ⟨s.1.trans (by simp [G, F]), (Nat.mul_le_mul s.1 s.2.1).trans_lt (by norm_num : 34000000 * 3456 < 8 ^ 13)⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  obtain ⟨u, -, hu⟩ := exists_subset_card_eq (s := (univ : Finset large.Party)) (n := large.f) (by decide)
  obtain ⟨e'⟩ := exists_pairs room ∅ ⟨u, hu⟩
  obtain ⟨e₀⟩ := exists_pairs (F := nine g 13 5900 m) ⟨room.pairs, room.levels⟩ ∅ ⟨u, hu⟩
  have sp : G.Spare := spare g 13 5900 m (full e₀ ⟨0, 0, 0, 0⟩) rfl
  have z' : Sized G := ⟨z.most, z.hash, ⟨z.fields.1, z.fields.2.1, z.fields.2.2.1, (residues_low tower.high 16).trans card_big⟩, z.strings⟩
  let plan (o : G.Order) : G.Plan := { Plain.plan e (bundles o) with small := decide (o.kits = 0), coins := fun _ => Prod.fst }
  have ok (o : G.Order) : (plan o).Ok o := Plain.plan_with (p := { large with dev := devs 17 d }) (F := G) fo.preparers room e (bundles o) o (fun x b h =>
    ⟨sp, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩) (decide (o.kits = 0)) (fun _ => Prod.fst)
    (fun _ => ext_mean fun _ => by simp [mean_unif_prod]) fun h => short_sizes (of_decide_eq_true h)
  obtain ⟨D, a, pk, φ, b⟩ := built (F := G) hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z' ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans
      s.1)) le_rfl (Fintype.card_fin 9).le (Fintype.card_fin _).le (Fintype.card_fin _).le
      (by rintro (_ | _ | _); exacts [(Bits.of_card cardK.le).mono (by norm_num), high_bits, low_bits]) covers_few.2
      (plan := fun o => { plan o with blocks := fun _ => [] }) fun read =>
      ⟨pok, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7⟩, (by decide : 1 ≤ 8),
        fun o _ => unfold_plan (plan o) o (ok o) (by change 3 * 8 + 1 ≤ #large.preparers; decide +kernel),
        Nat.one_le_two_pow, z'.fields.1.ge, z'.fields.2.1.ge, z'.fields.2.2.2.ge⟩
  refine ⟨G, cnt, z', rfl, Fintype.card_fin 9, covers_few.1, D, a, fun o => ⟨fun c => by rw [b], by rw [b]; exact decide_eq_true_iff, fun x h => ?_⟩⟩
  rw [pk]
  exact all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h)

/-- **One cap serves nonces, kits and coins.** A frame that admits 512 kits also admits 512 nonces, so its plans and readers must serve them. -/
theorem one_cap {p : Profile} (F : Frame p) (n c : ℕ) (g : p.Party → F.Dg) (h : (⟨n, 512, c, g⟩ : F.Order).Fits) : (⟨512, 512, 512, g⟩ : F.Order).Fits :=
  ⟨h.2.1, h.2.1, h.2.1⟩

end MoulinTables.Run.Witness
