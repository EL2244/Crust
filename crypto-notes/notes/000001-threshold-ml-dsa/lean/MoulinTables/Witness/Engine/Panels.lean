import MoulinTables.Witness.Engine.Met

/-! # The row 17 of 25 with any panels and widths in bounds -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (large)
variable (w : Name → Fin (5 * 256) → Finset (Fin 25)) (v : Name → Fin (6 * 256) → Finset (Fin 25)) (σ : ℝ × ℝ)

/-- The row with other panels and widths, and the same rings and frame on it. -/
@[reducible] def shaped : Profile := { large with wide := w, narrow := v, dev := σ }
@[inherit_doc shaped, reducible] def ringsOn (R : Wire.Rings large) : Wire.Rings (shaped w v σ) := { R with }
@[inherit_doc shaped, reducible] def frameOn (F : Frame large) : Frame (shaped w v σ) := { F with R := ringsOn w v σ F.R }
/-- The frame with 13 levels, 5,900 weights a side and `n` pages in an answer of the hash. -/
@[reducible] def pagedOn (κ : ℕ) [Fact (κ ≤ 8)] (n : ℕ) : Frame (shaped w v σ) :=
  { resize (frameOn w v σ (frame κ counted)) 13 5900 with Tail := (reach 1 n).Pages Page, tail := inferInstance, tail' := inferInstance }
/-- The ways into bundles on nine slots. -/
def packingOn (n : ℕ) : ∀ s, MoulinCores.Run.Witness.Packer ((pagedOn w v σ 8 n).kind s) 8 := let K := packer counted 13 5900
  fun | .bit => K .bit | .ring m => K (.ring m) | .zero => K .zero | .lane s => K (.lane s) | .wide => K .wide | .key => K .key | .toss => K .toss | .guard => K .guard

/-- **The deployments of `row_as_specified` serve all panels and widths in bounds.** -/
theorem any_panels (pok : (shaped w v σ).Ok) (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∀ κ ∈ [1, 9], ∃ F : Frame (shaped w v σ),
    (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
      Fintype.card F.R.Slot = κ ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧ ∀ o x, o.Has x.item → (((D.plan o).bundle x).isSome ↔ κ = 9) := by
  let g := counted
  have cnt : g.wide.Counted 55 70 60 ∧ g.narrow.Counted 63 95 70 ∧ g.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have base (κ : ℕ) [Fact (κ ≤ 8)] : let F := pagedOn w v σ κ n
      Roomy F ∧ Sized F ∧ F.Ok ∧ F.R.Ok (bits 256) ∧ Fintype.card F.Spot ≤ 34000000 ∧ ∀ c, Bits (F.check c).Λ 5632 := by
    have s := Sizes.sizes (resize (frame κ g) 13 5900) rfl cnt
    have z := sized κ g 13 5900
    have f := frame_ok κ g 13 5900
    have r := rings_ok κ
    refine ⟨⟨s.1.trans (by simp), (Nat.mul_le_mul s.1 s.2.1).trans_lt (by norm_num : 34000000 * 3456 < 8 ^ 13)⟩, ⟨z.most, z.hash, z.fields, z.strings⟩,
      ⟨f.1, f.2, f.3, fun _ => ⟨fun _ => subset_univ _, fun _ => subset_univ _⟩, f.5, f.6, f.7⟩, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, (card_spots _).trans ((Nat.le_add_right ..).trans s.1), ?_⟩
    rintro (_ | _ | _)
    exacts [(Bits.of_card cardK.le).mono (by norm_num), high_bits, high_bits]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨room, z, fo, r, s, ring⟩ := base 0
    obtain ⟨e⟩ := Plain.exists_pairs room
    obtain ⟨D, a, b, -⟩ := built hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ s le_rfl ((Fintype.card_fin 1).trans_le (by norm_num))
      (Fintype.card_fin _).le (Fintype.card_fin _).le ring covers_few.2 (plan := fun _ => Plain.plan e (bare _)) fun read =>
      ⟨pok, r, fo, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
    exact ⟨_, cnt, z, Fintype.card_fin 1, covers_few.1, D, a, fun o x _ => by rw [b]; exact iff_of_false nofun (by norm_num)⟩
  · obtain ⟨room, z, fo, r, s, ring⟩ := base 8
    let F := pagedOn w v σ 8 n
    let m := Fintype.card (Tag F) + F.depth + 1
    let G := repack F (packingOn w v σ n) m
    have room' : Roomy G := ⟨room.pairs, room.levels⟩
    obtain ⟨e⟩ := Plain.exists_pairs room'
    obtain ⟨u, -, hu⟩ := exists_subset_card_eq (s := (univ : Finset large.Party)) (n := large.f) (by decide)
    obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨u, hu⟩
    obtain ⟨e₀⟩ := exists_pairs (F := nine g 13 5900 m) ⟨room.pairs, room.levels⟩ ∅ ⟨u, hu⟩
    have sp : G.Spare := spare g 13 5900 m (full e₀ ⟨0, 0, 0, 0⟩) rfl
    have z' : Sized G := ⟨z.most, z.hash, z.fields, z.strings⟩
    obtain ⟨D, a, b, -⟩ := built (F := G) hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z' ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans
      (Sizes.sizes (resize (frame 8 g) 13 5900) rfl cnt).1)) le_rfl (Fintype.card_fin 9).le (Fintype.card_fin _).le (Fintype.card_fin _).le
      (by rintro (_ | _ | _); exacts [ring none, ring (some false), ring (some true)]) covers_few.2 (plan := fun o => Plain.plan e (bundles o)) fun read =>
      ⟨pok, r, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7⟩, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room' e _ o fun x b h =>
        ⟨sp, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
        Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
    exact ⟨G, cnt, z', Fintype.card_fin 9, covers_few.1, D, a, fun o x h => by
      rw [b]
      exact iff_of_true (all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h)) trivial⟩

/-- **The topmost bound holds with its figure, is under `2^-93` on blank outputs, and the premises of the whole bound are met,** for all panels in bounds and all chains that fit and are wide enough. -/
theorem any_topmost {d : Chains} (fit : ChainsFit d) (pok : (shaped w v (devs 17 d)).Ok) : ∀ κ ∈ [1, 9], ∃ F : Frame (shaped w v (devs 17 d)),
    Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, Topmost D d ∧ Below D d ∧ Met D d := fun κ hκ => by
  obtain ⟨F, -, z, sl, fam, D, B, -⟩ := any_panels w v _ pok (2 ^ 17) le_rfl κ hκ
  have T := B.topmost fit rfl le_rfl z fam
  exact ⟨F, sl, z.most, D, T, T.below le_rfl (z.most.trans_le (by norm_num)), B.met fit ⟨(by decide : 0 < 25), le_rfl⟩ z fam⟩

end MoulinTables.Run.Witness
