import MoulinTables.Witness.Engine.Specified
import MoulinTables.Witness.Engine.Passes
import MoulinTables.Witness.Engine.KeyedRun

/-! # A full batch passes on the engine as specified -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (large rows_ok)

/-- On some build of each kind for each pair of sets, a first batch of 128 nonces, kits and coins passes under each function `F`, but for `2^-216`. It follows a deal, where corrupt parties follow the code, or a set-up
on the KEM with no corrupt party. The run is the engine's own, and no play of the signer's game. -/
def FirstPasses {p : Profile} {F : Frame p} (D : F.Deployment) (n : ℕ) : Prop := ∀ C C', C ⊆ C'.1 → ∀ kem : Bool, (kem → C = ∅) → let X := D.rules C C'
  ∃ V : Build (F.setting C C'), onKem V.O = kem ∧ AsSpecified V ∧ V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * n) ∧
    ∃ write τ run, ∀ g s ring known lead back f,
      1 - 1 / 2 ^ 216 ≤ passing V X.profile (Honest.plan X ⟨128, 128, 128, fun _ => g⟩ s ring known write lead back) τ run f
theorem Built.passes {p : Profile} {F : Frame p} {D : F.Deployment} {n : ℕ} (h : Built D n) (z : Sized F) (N : p.N ≤ 25) (top : F.top = 13) (depth : F.depth ≤ 72)
    (spots : Fintype.card F.Spot ≤ 34000000) (slots : Fintype.card F.R.Slot ≤ 9) [IsEmpty F.Bundle] (same : ∀ o o', D.plan o = D.plan o') : FirstPasses D n := fun C C' sub kem hon => by
  obtain ⟨J, ⟨write, rd⟩, b⟩ := h.2 C C' sub
  obtain ⟨V, e, a, ok⟩ := b kem
  obtain ⟨τ, fit⟩ := a.runs.terms
  obtain ⟨run, inj⟩ := a.runs.ids
  refine ⟨V, e, a, ok, fun _ => write, τ, run, fun g s ring known lead back f => ?_⟩
  let o : F.Order := ⟨128, 128, 128, fun _ => g⟩
  have fits : o.Fits := ⟨z.most.ge, z.most.ge, z.most.ge⟩
  have good := programGood p F C C' _ J.frame J.rules
  have gd := (good.1.good (.inl o) _ (if_pos fits)).1
  have las : Nat.card ((s : (F.setting C C').S) × (F.setting C C').Las s) ≤ 2 ^ 20 := by
    refine (Nat.card_le_card_of_surjective (α := Fin 22 × F.R.Slot × Entry) (β := (s : Sort' p) × F.Las s) (fun y => ⟨.ring y.1, y.2⟩) ?_).trans ?_
    · rintro ⟨_ | m | _ | _ | _ | _ | _ | _, l⟩ <;> first | exact l.elim | exact ⟨(m, l), rfl⟩
    · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega
  have H : Fintype.card (F.setting C C').H ≤ 25 := (Fintype.card_fin _).trans_le N
  refine le_trans ?_ (build_passes V (setting_ok F J.sets.1 J.sets.2) ok.setup gd
    (Honest.plan_fits fits (fun ν => congrArg (Plan.at C C') (same ..)) (good.2 o).2 rd fun _ b => isEmptyElim b) (Honest.plan_accepts programGood J)
    Honest.plan_tight a.runs.plain ok.suffices' fit inj (fun k => hon (e ▸ k)) (by positivity)
    (small_enough (calls_le _ H las spots rfl depth rfl fun c => (gd.shape.blocks c).1.trans top.le) (Passes.node_small z top D h.1 o fits)) f)
  have : (Fintype.card (F.setting C C').H : ℝ) ^ 2 / 2 ^ 512 ≤ 25 ^ 2 / 2 ^ 512 := by gcongr; exact_mod_cast H
  have := a.runs.loss.trans this
  set_option exponentiation.threshold 512 in have : (25 : ℝ) ^ 2 / 2 ^ 512 + 1 / 2 ^ 217 ≤ 1 / 2 ^ 216 := by norm_num
  linarith

/-- **A full batch passes** on the row 17 of 25 beside 8, on one slot with counted circuits, for each number of pages from `2^17` on. -/
theorem row_passes_keyed (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∃ F : Frame large, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
    Fintype.card F.R.Slot = 1 ∧ ∃ D : F.Deployment, Built D n ∧ FirstPasses D n := by
  let g := counted
  let F := paged 0 large.dev n
  have cnt : g.wide.Counted 55 70 60 ∧ g.narrow.Counted 63 95 70 ∧ g.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have s := Sizes.sizes F rfl cnt
  have z₀ := sized 0 g 13 5900
  have z : Sized F := ⟨z₀.most, z₀.hash, z₀.fields, z₀.strings⟩
  have f := frame_ok 0 g 13 5900
  have fo : F.Ok := ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7⟩
  have r := rings_ok 0
  have room : Roomy F := ⟨s.1.trans (by simp [F]), (Nat.mul_le_mul s.1 s.2.1).trans_lt (by norm_num : 34000000 * 3456 < 8 ^ 13)⟩
  have spots := (card_spots F).trans ((Nat.le_add_right ..).trans s.1)
  have one : Fintype.card F.R.Slot ≤ 9 := (Fintype.card_fin 1).trans_le (by norm_num)
  obtain ⟨e⟩ := Plain.exists_pairs room
  obtain ⟨D, a, -, φ, b⟩ := built (F := F) hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ spots le_rfl one
    (Fintype.card_fin _).le (Fintype.card_fin _).le (by rintro (_ | _ | _); exacts [(Bits.of_card cardK.le).mono (by norm_num), high_bits, high_bits]) covers_few.2
    (plan := fun _ => Plain.plan e (bare _)) fun read => ⟨rows_ok.1, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, fo, (by decide : 1 ≤ 8),
      fun o _ => Plain.plan_ok fo.preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
  have : IsEmpty F.Bundle := inferInstanceAs (IsEmpty Empty)
  exact ⟨F, cnt, z, Fintype.card_fin 1, D, a, a.passes z le_rfl rfl s.2.2 spots one fun _ _ => by rw [b]⟩

end MoulinTables.Run.Witness
