import MoulinTables.Witness.Two.Engine.Specified
import MoulinTables.Witness.Two.Engine.Passes
import MoulinTables.Witness.Engine.KeyedRun
import MoulinTables.Witness.Two.Engine.Honest.OnEngine
import MoulinTables.Proof.Two.Engine.Rules

/-! # A full batch passes on the engine as specified, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinTables.Two.Witness (large middle rows_ok)

/-- On some build of each kind for each pair of sets, a first batch of 128 attempts and 128 coins passes under each function `F`, but for `2^-216`. It follows a deal, where corrupt parties follow the code, or a set-up
on the KEM with no corrupt party. The run is the engine's own, and no play of the signer's game. -/
def FirstPasses {p : Profile} {F : Frame p} (D : F.Deployment) (n : ℕ) : Prop := ∀ C C', C ⊆ C'.1 → ∀ kem : Bool, (kem → C = ∅) → let X := D.rules C C'
  ∃ V : Build (F.setting C C'), onKem V.O = kem ∧ AsSpecified V ∧ V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * n) ∧
    ∃ write τ run, ∀ g s ring gram known lead back f,
      1 - 1 / 2 ^ 216 ≤ passing V X.profile (Honest.plan X ⟨128, 128, fun _ => g⟩ s ring gram known write lead back) τ run f
theorem Built.passes {p : Profile} {F : Frame p} {D : F.Deployment} {n : ℕ} (h : Built D n) {κ} (z : Sized F κ) (N : p.N ≤ 25) (top : F.top = 13) (depth : F.depth ≤ 72)
    (spots : Fintype.card F.Spot ≤ 34000000) (slots : Fintype.card F.R.Slot ≤ 9) [IsEmpty F.Bundle] (same : ∀ o o', D.plan o = D.plan o')
    (fold : ∀ o, (D.plan o).blocks (some true) = []) : FirstPasses D n := fun C C' sub kem hon => by
  obtain ⟨J, ⟨write, rd⟩, b⟩ := h.2 C C' sub
  obtain ⟨V, e, a, ok⟩ := b kem
  obtain ⟨τ, fit⟩ := a.runs.terms
  obtain ⟨run, inj⟩ := a.runs.ids
  refine ⟨V, e, a, ok, fun _ => write, τ, run, fun g s ring gram known lead back f => ?_⟩
  let o : F.Order := ⟨128, 128, fun _ => g⟩
  have fits : o.Fits := ⟨z.most.ge, z.most.ge⟩
  have good := programGood p F C C' _ J.frame J.rules
  have gd := (good.1.good (.inl o) _ (if_pos fits)).1
  have las : Nat.card ((s : (F.setting C C').S) × (F.setting C C').Las s) ≤ 2 ^ 20 := by
    refine (Nat.card_le_card_of_surjective (α := Fin 22 × F.R.Slot × Entry ⊕ Fin 128) (β := (s : Sort' p) × F.Las s)
      (fun | .inl y => ⟨.ring y.1, y.2⟩ | .inr i => ⟨.wide, i⟩) ?_).trans ?_
    · rintro ⟨_ | m | _ | _ | _ | _ | _ | _, l⟩ <;> first | exact l.elim | exact ⟨.inl (m, l), rfl⟩ | exact ⟨.inr l, rfl⟩
    · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega
  have H : Fintype.card (F.setting C C').H ≤ 25 := (Fintype.card_fin _).trans_le N
  refine le_trans ?_ (build_passes V (setting_ok F J.sets.1 J.sets.2) ok.setup gd
    (Honest.plan_fits fits (fun ν => congrArg (Plan.at C C') (same ..)) (good.2 o).2 rd fun _ b => isEmptyElim b) (Honest.plan_accepts programGood J)
    Honest.plan_tight a.runs.plain ok.suffices' fit inj (fun k => hon (e ▸ k)) (by positivity)
    (small_enough (calls_le _ H las spots rfl depth rfl fun c => (gd.shape.blocks c).1.trans top.le) (Passes.node_small z top D h.1 o fits (fold o))) f)
  have : (Fintype.card (F.setting C C').H : ℝ) ^ 2 / 2 ^ 512 ≤ 25 ^ 2 / 2 ^ 512 := by gcongr; exact_mod_cast H
  have := a.runs.loss.trans this
  set_option exponentiation.threshold 512 in have : (25 : ℝ) ^ 2 / 2 ^ 512 + 1 / 2 ^ 217 ≤ 1 / 2 ^ 216 := by norm_num
  linarith

/-- **A full batch passes** on the rows 17 of 25 beside 8 and 7 of 10 beside 3, on one slot with counted circuits, for each number of pages from `2^17` on. -/
theorem rows_pass_keyed (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∀ p ∈ [large, middle], ∃ F : Frame p, Capped F ∧ Sized F 1 ∧ ∃ D : F.Deployment, Built D n ∧ FirstPasses D n := by
  have one {p : Profile} (h : Site p 0) (r : p.row ≠ .three) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) :
      ∃ F : Frame p, Capped F ∧ Sized F 1 ∧ ∃ D : F.Deployment, Built D n ∧ FirstPasses D n := by
    obtain ⟨room, z, fo, c, s, ring⟩ := base h ∅ r n
    obtain ⟨e⟩ := exists_pairs room
    obtain ⟨D, a, -, φ, b⟩ := built hn (.refl _) N z ⟨c.1.1, c.2.1.1, c.2.2.1⟩ s le_rfl (by norm_num) (Fintype.card_fin _).le (Fintype.card_fin _).le ring
      (fun _ x => (notMem_empty _ x).elim) (plan := fun _ => plan e (bare _)) fun read => ⟨h.ok, rings_ok h, fo, h.one, fun o _ => plan_ok h.many room e _ o nofun, z.large⟩
    have : IsEmpty (paged h ∅ r n).Bundle := inferInstanceAs (IsEmpty Empty)
    exact ⟨_, c, z, D, a, a.passes z N.2 rfl (Sizes.sizes _ rfl c).2.2 s (z.slots.1.trans_le (by norm_num)) (fun _ _ => by rw [b]) fun _ => by rw [b]; simp [plan]⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨one (site_large _ rows_ok.1 (Nat.zero_le _)) nofun ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩,
    one (site_middle _ rows_ok.2.1 (Nat.zero_le _)) nofun ⟨(by decide : 3 + 2 ≤ 10), (by decide : 10 ≤ 25)⟩⟩

end MoulinTables.Two.Run.Witness
