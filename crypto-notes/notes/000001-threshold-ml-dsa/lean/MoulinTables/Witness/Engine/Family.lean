import MoulinTables.Witness.Engine.Passes
import MoulinTables.Statement.Engine.Family
import SeedEngine.OnFamily.Witness

/-! # The premises of the bound on one family are met at 21 of 25, at degree 10

All 25 holders prepare on five slots, with the keys for covers of four groups. Panels of 14 and 19 give each sender the widths of the row 17 of 25. The
specified row has panels of 12 and 17 at these widths. -/
noncomputable section
namespace MoulinTables.Run.Witness.Ten
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame
open scoped ENNReal
open MoulinCores (bits)
open MoulinCores.Run.Witness (Packer)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinCores.Wire.Witness (first first_up)
open MoulinTables.Witness (large row row_ok)
open MoulinTables.Wire.Witness (inv_card)
open SeedEngine.OnFamily.Witness (crews mem_crews card_more insert_same)

/-- 21 of 25 at degree 10. -/
def wider : Profile := row 24 10 21 14 19
theorem wider_ok : wider.Ok :=
  row_ok (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

instance : Fact (4 ≤ 8) := ⟨by norm_num⟩
def spotsQ : Spots (Fin 25) (Fin 12) Fq := primeSpots Common.q 25 12 (by norm_num)
theorem zeroQ : spotsQ.slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
@[reducible] def rings : Wire.Rings wider :=
  { Witness.rings 4 with
    ptsQ := spotsQ.points
    lanes := ⟨fun t : Fin 11 => spotsQ.slots.a t.succ, fun _ _ h => spotsQ.slots.apart _ _ ((Fin.succ_injective _).ne h)⟩ }
theorem rings_ok : rings.Ok (bits 256) :=
  { Witness.rings_ok 4 with
    majority := (by decide : 2 * 10 + 1 ≤ 21)
    zero := ⟨(Witness.rings_ok 4).zero.1, (Witness.rings_ok 4).zero.2.1, zeroQ ▸ spotsQ.slots.slot 0⟩
    lanes := fun t : Fin 11 => spotsQ.slots.slot t.succ }
/-- The frame. All sets of six serve the rules. -/
@[reducible] def frame (g : Gates) : Frame wider :=
  { Witness.frame 4 g with
    R := rings
    apart := ⟨rings_ok.zero, fun s => (rings_ok.slots s).1, rings_ok.lanes⟩
    small := .all (words 4)
    family := powersetCard 6 univ }

variable (g : Gates) (t a n : ℕ)
theorem bits_packs : ∃ P : Packer (resize (frame g) t a).bits 8, P.Reads := by
  let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
  refine ⟨⟨⟨Small, (small 4).points, (small 4).slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
    fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_⟩
  · rintro _ ⟨v, rfl⟩ h
    rw [show v = 0 from ((frame g).bits.pr_up v).symm.trans h, map_zero]
    rfl
  · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
    rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
      θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
def packer : ∀ s, Packer ((resize (frame g) t a).kind s) 8
  | .bit => (bits_packs g t a).choose
  | .ring m => (tower.packs (small 4) fifteen card_small m).choose
  | .zero | .lane _ | .wide | .key | .toss | .guard => ⟨⟨Small, (small 4).points, (small 4).slots⟩, fun _ => default, 0⟩
abbrev five := repack (resize (frame g) t a) (packer g t a) n
theorem five_ok : (five g t a n).Ok where
  circuits := g.ok
  preparers := (by decide : 2 * 10 + 1 ≤ #(univ : Finset (Fin 25)))
  seeds := (by decide +kernel : Nat.choose 25 10 - 1 + 1 = Nat.choose 25 10)
  panels _ := ⟨fun _ => subset_univ _, fun _ => subset_univ _⟩
  down₁ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  down₂ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  coin := enc.bijective
theorem six (B : Finset (Fin 25)) : B ∈ (five g t a n).family ↔ #B = 6 := mem_powersetCard.trans (and_iff_right (subset_univ _))
theorem spare {C C'} (P : ((five g t a n).setting C C').Program) (h : P.preparers = (univ : Finset (Fin 25))) : P.Spare := by
  refine ⟨by rw [h]; exact (by decide : 2 * 10 + Fintype.card (Fin 5) ≤ #(univ : Finset (Fin 25))), (by decide : Fintype.card (Fin 5) ≤ 10 + 1),
    fun B hB => (six g t a n B).1 hB, fun A _ hA => ?_⟩
  rw [h] at hA
  have hA : 25 ≤ #A + 10 := hA
  obtain ⟨O, o₁, o₂⟩ := exists_subset_card_eq (s := A) (n := 5) (by omega)
  exact ⟨O, o₁, o₂, fun j _ hj => (six g t a n _).2 (card_more _ hj o₂)⟩

/-- The keys for covers of four groups. -/
abbrev keys : Finset (Finset (Fin 25)) := crews 5 fun j : Fin 25 => Fin.ofNat 4 j

theorem anchored {C C'} (few : #C ≤ 8) (X : (five g t a n).Rules C C') : Anchored (G := (five g t a n).setting C C') keys X.profile := by
  obtain ⟨O, o₁, o₂, i, o₃⟩ := SeedEngine.anchors (Fin 25) 4 5 #C univ {l | l ∉ C} (fun j => Fin.ofNat 4 j)
    (card_le_card fun l hl => by simp at hl; exact hl) (by simp; omega)
  refine .inr ⟨fun B hB => ?_, fun B hB => (six g t a n B).1 hB, fun x y e => ?_, O, o₁,
    disjoint_left.2 fun l hl => show l ∉ C by simpa using o₂ hl, fun j hj => mem_crews.2 ⟨O, j, i, o₁, o₃, hj, insert_same _ _ _ _⟩⟩
  · obtain ⟨O, j, -, e, -, hj, rfl⟩ := mem_crews.1 hB
    exact (six g t a n _).2 (card_more _ hj e)
  · rcases x with o | _
    · simp only [Rules.profile] at e
      split at e <;> cases e
      rfl
    · cases e

/-- **The premises hold together, and a full batch passes on each family with a member over the cheaters.** One deployment on five slots packs each
place in use, and serves each set of at most eight cheaters inside a set of ten holders. -/
theorem met : wider.dev = large.dev ∧ ∃ F : Frame wider, Sized F ∧ Fintype.card F.R.Slot = 5 ∧ F.top = 13 ∧ ∃ D : F.Deployment,
    (∀ o x, o.Has x.item → ((D.plan o).bundle x).isSome) ∧ ∀ (C : Finset wider.Party) (C' : Sets wider.Party wider.f), #C ≤ 8 → C ⊆ C'.1 →
      let X := D.rules C C'
      Joined X (2 ^ 256) (bits 256) ∧ Anchored (G := F.setting C C') keys X.profile ∧ ∀ 𝒰, C' ∈ 𝒰 → ∃ write, ∀ d, ∃ back, ∀ s ring known lead,
        let u := Honest.plan X ⟨128, 128, 128, fun _ => d⟩ s ring (Table.on (G := F.setting C C') 𝒰 nought keys known) write lead back
        mean ((realOn (G := F.setting C C') 𝒰 nought keys X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤
          26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  let g := counted
  have sz : rows (resize (frame g) 13 5900) ≤ 34000000 ∧ products (resize (frame g) 13 5900) ≤ 3456 ∧ _ :=
    Sizes.sizes (resize (Witness.frame 4 g) 13 5900) rfl ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have room : Roomy (resize (frame g) 13 5900) := ⟨sz.1.trans (by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul sz.1 sz.2.1
      _ < 8 ^ 13 := by norm_num⟩
  let F := resize (frame g) 13 5900
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (five g 13 5900 n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := Plain.exists_pairs room'
  have z := sized 4 g 13 5900
  have z' : Sized (five g 13 5900 n) := ⟨z.most, z.hash, z.fields, z.strings⟩
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset wider.Party)) (n := wider.f) (by decide)
  obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨s, hs⟩
  obtain ⟨read, rd⟩ := deployed_reads (five g 13 5900 n) (.refl ℕ)
  have ok : Deployment.Ok (F := five g 13 5900 n) ⟨fun o => Plain.plan e (bundles o), read⟩ (2 ^ 256) (bits 256) :=
    ⟨wider_ok, rings_ok, five_ok g 13 5900 n, (by decide : 1 ≤ 10), fun o _ => Plain.plan_ok (five_ok g 13 5900 n).preparers room' e _ o fun x b h =>
      ⟨spare g 13 5900 n (full e' o) rfl, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
      Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
  refine ⟨rfl, five g 13 5900 n, z', Fintype.card_fin 5, rfl, ⟨fun o => Plain.plan e (bundles o), read⟩,
    fun o x h => all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h),
    fun C C' few h => ⟨(deploys _ _ _ _ _ ok).1 C C' h, anchored _ _ _ _ few _, fun 𝒰 hU => ?_⟩⟩
  obtain ⟨write, hw⟩ := rd (fun o => Plain.plan e (bundles o)) C C'
  obtain ⟨e''⟩ := exists_pairs room' C C'
  refine ⟨fun _ => write, fun d => ?_⟩
  obtain ⟨back, hb⟩ := reads_back (F := F) (K := packer g 13 5900) (e := e'') (o := ⟨128, 128, 128, fun _ => d⟩) (bits_packs g 13 5900).choose_spec
    fun m => (tower.packs (small 4) fifteen card_small m).choose_spec
  refine ⟨back, fun s ring known lead => ?_⟩
  intro u
  rw [@SeedEngine.OnFamily.passes _ ⟨C'⟩ 𝒰 nought keys hU _ (anchored _ _ _ _ few _) u (@SeedEngine.OnFamily.Proof.on_on _ ⟨C'⟩ _ _ _ _)]
  exact (Honest.batch_passes_on_engine _ _ C C' _ _ _ _ s ring _ _ lead back ((deploys _ _ _ _ _ ok).1 C C' h)
    ⟨le_rfl, le_rfl, le_rfl⟩ (fun _ => rfl) (fun P r m hm => hw P r m hm) hb).trans (Passes.node_small z' rfl _ ok _ ⟨le_rfl, le_rfl, le_rfl⟩)

theorem choose_mono {N e d : ℕ} (h : e ≤ d) (hd : 2 * d + 1 ≤ N) : N.choose e ≤ N.choose d := by
  induction d, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- **Limit: the premises count all sets of `d` holders, whatever the family.** So they hold only up to 5,200,300 such sets, which caps the degree from 26 holders on.
The margin at 21 of 25 is that of 3,268,760 seeds. -/
theorem reach : wider.seeds + 1 = 3268760 ∧ ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (k : ℕ) (ε : ℝ),
    Joined X k ε → p.seeds + 1 = p.N.choose p.f ∧ p.N.choose p.f ≤ 5200300 ∧
      (26 ≤ p.N → p.f ≤ 9) ∧ (28 ≤ p.N → p.f ≤ 8) ∧ (30 ≤ p.N → p.f ≤ 7) ∧ (34 ≤ p.N → p.f ≤ 6) := by
  refine ⟨by decide +kernel, fun p F C C' X k ε J => ?_⟩
  have cap : p.N.choose p.f ≤ 5200300 := J.frame.seeds ▸ J.profile.sizes.2.1
  have room : 2 * p.f + 1 ≤ p.N := J.frame.preparers.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have past (n e : ℕ) (big : 5200300 < n.choose (e + 1)) (h : n ≤ p.N) : p.f ≤ e := by
    by_contra c
    exact absurd ((Nat.choose_le_choose _ h).trans ((choose_mono (by omega) room).trans cap)) (not_le.2 big)
  exact ⟨J.frame.seeds, cap, past 26 9 (by decide +kernel), past 28 8 (by decide +kernel), past 30 7 (by decide +kernel), past 34 6 (by decide +kernel)⟩

end MoulinTables.Run.Witness.Ten
