import MoulinTables.Witness.Engine.Specified
import MoulinTables.Witness.Engine.Laid
import MoulinTables.Witness.Engine.Packs

/-! # Three rounds on the engine as specified, with the samplers of the specifications

Bits, values modulo powers of 2 and elements of `K` are read from their bits, residues modulo `q` from strings of four bytes with 32 spares, and residues modulo `P` from strings of
eight bytes with 16 spares. Pads and coins are read in turn. The maps from numbers to elements of rings, the places of strings and the order of reading are taken by choice. -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness Opened.Lanes
open _root_.MoulinTables.Run.Frame
open SeedEngine.Specified.Witness.Size (Coded)
open SeedEngine.Witness (packOfHom)
open MoulinCores (bits)
open MoulinCores.Run.Witness (Packer)
open MoulinCores.Run.Witness.Nine (Small card_small card_big fifteen)
open MoulinTables.Witness (large rows_ok chains_met)
variable {p : Profile} (F : Frame p)

/-- The rings as tuples of numbers: `K` as 256 bits, `L` as six residues modulo `P`, each check ring for words as 22 numbers of 256 bits, and the ring of a bundle as bits. -/
structure Atoms where
  (k : ZMod (2 ^ 256) ≃ F.R.K) (l : (Fin 6 → Fp) ≃ F.R.L) (ring : ∀ b, (Fin 22 → ZMod (2 ^ 256)) ≃ (F.more b).Λ)
  (carrier : ∀ b, Σ w, (Fin w → ZMod 2) ≃ (F.carrier b).T) (mac : (Fin 32 → Fin 256) ≃ F.Mac)
namespace Atoms
variable {F} (a : Atoms F)
@[reducible] def field : Laned F.R.K := .one element a.k
@[reducible] def check : (c : Option Bool) → Laned (F.check c).Λ | none => a.field | some b => .many element 22 (a.ring b)
/-- The values that circuits read. -/
@[reducible] def circuit (F : Frame p) := (Coded.pi fun r : F.Root => word r.size).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : Fin (5 * 256) => Coded.many Lane.bit F.wide.drawn (.refl _)).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : Fin (6 * 256) => Coded.many Lane.bit F.narrow.drawn (.refl _)).prod
  (Coded.pi fun _ : F.Index => Coded.many Lane.bit F.kit.drawn (.refl _))
/-- The pieces: `r`, `μ`, `r̂` with `υ`, seeds, guards and the values of coins. -/
@[reducible] def pieces := (Coded.pi fun _ : F.Index => Coded.pi fun _ : Fin 256 => word 16).prod <|
  (Coded.pi fun _ : F.Index => Coded.many Lane.big (5 * 256) (.refl _)).prod <| (Coded.many Lane.wide F.most (.refl _)).prod <| (Coded.many Lane.wide F.most (.refl _)).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : p.Party => Coded.pi fun _ : Bool => a.field).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : p.Party => Coded.pi fun _ : Bool => Coded.many Lane.wide 6 a.l).prod
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : Part p => a.field)
@[reducible] def sources : Laned F.Sources := .via ((circuit F).prod a.pieces)
  ⟨fun x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩,
    fun s => ((s.root, s.wide, s.narrow, s.coin), s.r, s.μ, s.mask, s.round, s.seed, s.guard, s.toss), fun _ => rfl, fun _ => rfl⟩
/-- The value at a place. -/
@[reducible] def value (F : Frame p) : (x : F.Spot) → Laned (F.kind x.sort).V
  | .square r => word r.size | .cover .. => word 16 | .difference _ => word 21
  | .wide .. | .narrow .. | .toss .. | .cells .. | .lifted _ => .one .bit (.refl _)
/-- The coins of a round. -/
@[reducible] def coins : Laned F.Coins := .pi fun c => ((Coded.pi fun _ => a.check c).prod (.pi fun _ => a.check c)).prod (a.check c)
instance (C C') : IsEmpty (F.setting C C').Mod := inferInstanceAs (IsEmpty Empty)
instance (C C') : IsEmpty (Fin (parts (F.setting C C').deep)) := ⟨fun i => absurd (i.2.trans_eq (by decide : parts 0 = 0)) (Nat.not_lt_zero _)⟩
/-- All entries, with sources, masks and pieces under their keys. -/
@[reducible] def codes (C C') : Codes (F.setting C C') where
  stream := a.sources.prod (.pi (value F))
  home | .inl (.inl _) => 0 | .inl (.inr _) => 3 | .inr _ => 1
  ring | .two => a.check none | .more b => a.check (some b) | .odd m => m.elim
  value := value F
  carrier b := .many .bit (a.carrier b).1 (a.carrier b).2
  mac := a.mac

theorem check_within (c) : Within (a.check c) 5632 0 := by
  cases c
  exacts [(Within.one ..).mono (by decide) le_rfl, (Within.many ..).mono (by decide) (by decide)]
theorem seeded_within (n : p.N ≤ 25) (z : Sized F) (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000)
    (top : F.top ≤ 13) (slots : Fintype.card F.R.Slot ≤ 9) (C C') : Within (a.codes C C').seeded (2 ^ 31) (2 ^ 40) := by
  have most := z.most
  have i : Fintype.card F.Index ≤ 128 := (Fintype.card_fin _).trans_le most.le
  have j : Fintype.card p.Party ≤ 25 := (Fintype.card_fin _).trans_le n
  have fin (k : ℕ) : Fintype.card (Fin k) ≤ k := (Fintype.card_fin _).le
  have bit {k m : ℕ} (h : k ≤ m) : Within (Coded.many Lane.bit k (.refl _)) m 0 := (Within.many ..).mono ((mul_one k).trans_le h) le_rfl
  have K : Within a.field 256 0 := Within.one ..
  have P : Within (Coded.many Lane.wide F.most (.refl _)) (128 * 1088) (128 * 12000000) := (Within.many ..).mono (by rw [most]; decide) (by rw [most]; decide)
  have roots : Fintype.card F.Root ≤ 34000000 := (Fintype.card_le_of_injective Spot.square fun _ _ e => by cases e; rfl).trans r
  have part : Fintype.card (Part p) ≤ 77 := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  have d : Within (circuit F) _ _ := (Within.pi (fun r : F.Root => word_within r.size) roots).prod <|
    (Within.pi (fun _ => .pi (fun _ => bit c.1) (fin _)) i).prod <| (Within.pi (fun _ => .pi (fun _ => bit c.2.1) (fin _)) i).prod (.pi (fun _ => bit c.2.2) i)
  have e : Within a.pieces _ _ := (Within.pi (fun _ => .pi (fun _ => word_within 16) (fin _)) i).prod <|
    (Within.pi (fun _ => (Within.many Lane.big (5 * 256) (.refl _)).mono (le_refl (1280 * 1056)) (le_refl 1280)) i).prod <| P.prod <| P.prod <|
    (Within.pi (fun _ => .pi (fun _ => .pi (fun _ => K) Fintype.card_bool.le) j) i).prod <|
    (Within.pi (fun _ => .pi (fun _ => .pi (fun _ => (Within.many Lane.wide 6 a.l).mono (le_refl 6528) (le_refl 72000000)) Fintype.card_bool.le) j) i).prod
    (.pi (fun _ => .pi (fun _ => K) part) i)
  have one (x : F.Spot) : Within (value F x) 22 0 := by
    have b : Within (.one .bit (.refl _) : Laned (ZMod 2)) 22 0 := (Within.one ..).mono (by decide) le_rfl
    cases x
    exacts [word_within _, b, b, b, b, b, word_within 16, word_within 21]
  refine ((a.codes C C').seeded_within (((d.prod e).via _).prod (.pi one r)) (u := 5632) (v := 0) ?_ top ?_ slots j).mono (by norm_num) (by norm_num)
  · rintro (_ | m | b); exacts [a.check_within none, m.elim, a.check_within (some b)]
  · exact (Fintype.card_le_of_surjective (ringAt C C') (by rintro (_ | m | b); exacts [⟨none, rfl⟩, m.elim, ⟨some b, rfl⟩])).trans (by simp)
theorem card_coins (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) : Fintype.card a.coins.ι ≤ 3 * (11801 * 22) := by
  have one (c) : Fintype.card (a.check c).ι ≤ 22 := by cases c; exacts [Fintype.card_unit.trans_le (by norm_num), (Fintype.card_fin _).le]
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ (11801 * 22) fun c _ => ?_).trans (by simp)
  have := one c
  simp only [Fintype.card_sum, Fintype.card_sigma, sum_const, card_univ, smul_eq_mul]
  nlinarith
end Atoms

variable {F}
/-- What is shown of a deployment: it is in bounds, reads each reply that was written, reads all coins in turn from the `n` pages in an answer of the hash, and under each pair of
sets the build of `Witness/Engine/Laid` on these entries meets the premises, also those on time, at `δ = 2^-250` and `η = 2^-260`, on a KEM and from a dealer. -/
def Sampled (D : F.Deployment) (n : ℕ) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∃ (a : Atoms F) (join : (reach 1 n).Pages Page ≃ F.Tail),
  (∀ o r, (D.plan o).coins r = (turn a.coins (tailBytes join)).read (Lanes.value a.coins)) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
    Joined X (2 ^ 256) (bits 256) ∧ (∃ write : _ → F.Str, ∀ P r m, (∀ b, m (.coin b) = 0) → X.read P r (write m) = some m) ∧
    (∀ x y, X.profile.parse x = some y → Specified.Follows (G := F.setting C C') (courses join a.coins) y.prog) ∧
    ∃ (_ : Nonempty (F.setting C C').H) (place : _), ∀ kem, let V := (a.codes C C').build n join place kem
      onKem V.O = kem ∧ AsSpecified V ∧ V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 250, 1 / 2 ^ 260⟩ (4 * n)
theorem sampled {n : ℕ} (hn : 2 ^ 18 ≤ n) (join : (reach 1 n).Pages Page ≃ F.Tail) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) (z : Sized F)
    (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000) (top : F.top ≤ 13) (slots : Fintype.card F.R.Slot ≤ 9)
    (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) (ring : ∀ b, Nat.card (F.more b).Λ = (2 ^ 256) ^ 22)
    (carrier : ∀ b, ∃ w, Nat.card (F.carrier b).T = 2 ^ w) (family : ∀ B ∈ F.family, 2 ≤ #B)
    {plan : F.Order → F.Plan} (ok : ∀ read, Deployment.Ok ⟨plan, read⟩ (2 ^ 256) (bits 256)) :
    ∃ D : F.Deployment, Sampled D n ∧ ∃ φ, D.plan = fun o => { plan o with coins := φ } := by
  have : NeZero (2 ^ 256) := ⟨(Nat.two_pow_pos _).ne'⟩
  let a : Atoms F := ⟨(Fintype.card_eq.1 ((ZMod.card _).trans z.fields.1.symm)).some, (exists_many prime 6 (Nat.card_eq_fintype_card.trans z.fields.2.2.1)).some,
    fun b => (exists_many _ 22 (ring b)).some, fun b => (exists_bits (carrier b)).some,
    (Fintype.card_eq.1 ((card_bytes 32).trans z.hash.2.symm)).some⟩
  let φ := (turn a.coins (tailBytes join)).read (Lanes.value a.coins)
  obtain ⟨read, rd⟩ := deployed_reads F z.strings.some
  have h := ok read
  have fair := Specified.Proof.even _ F.Coins _ _ (turn_fits a.coins (tailBytes join))
  have ok : Deployment.Ok (F := F) ⟨fun o => { plan o with coins := fun _ => φ }, read⟩ (2 ^ 256) (bits 256) :=
    ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, fun _ => fair, q.sizes⟩, h.fields⟩
  refine ⟨_, ⟨ok, a, join, fun _ _ => rfl, fun C C' h => ?_⟩, _, rfl⟩
  have one : Subsingleton (F.setting C C').Expansion := ⟨fun _ _ => Prod.ext (funext fun t => t.1.elim) (funext fun t => t.1.elim)⟩
  have w := a.seeded_within N.2 z c r top slots C C'
  obtain ⟨place⟩ := (a.codes C C').exists_place n w (by omega)
  have follows : ∀ x y, (Deployment.rules (F := F) C C' ⟨fun o => { plan o with coins := fun _ => φ }, read⟩).profile.parse x = some y →
      Specified.Follows (G := F.setting C C') (courses join a.coins) y.prog := by
    rintro (o | x) y hy
    · simp only [Rules.profile] at hy
      split_ifs at hy; cases hy
      exact ⟨fun r => ⟨true, _, Fits.map (turn_fits a.coins (tailBytes join)) (Deploy.coinsEquiv C C').symm, funext fun u =>
        (apply_ite (Coins.at C C') ..).trans (if_congr Iff.rfl ((Deploy.coinsEquiv C C').left_inv u.1) rfl)⟩,
        fun b => ⟨false, _, still_fits _ 0, funext fun _ => Subsingleton.elim ..⟩⟩
    · cases hy
  have some : Nonempty (F.setting C C').H := ⟨⟨0, by omega⟩⟩
  refine ⟨(deploys _ _ _ _ _ ok).1 C C' h, rd _ C C', follows, some, place, fun kem => ?_⟩
  obtain ⟨x, y, v⟩ := (a.codes C C').build_ok n join place w (N.1.trans_eq (Fintype.card_fin _).symm) family kem
  exact ⟨x, y, v _ _ _ _ (suffices_of _ join a.coins (a.card_coins A B) (by omega) _ follows)⟩

/-- Ways into bundles on nine slots that read back, in rings whose sizes are powers of 2. -/
theorem exists_packing (σ : ℝ × ℝ) (n : ℕ) : ∃ K : ∀ s, Packer ((paged 8 σ n).kind s) 8, ((K .bit).Reads ∧ ∀ m, (K (.ring m)).Reads) ∧
    ∀ s, ∃ w, Nat.card (K s).carrier.T = 2 ^ w := by
  obtain ⟨bit, b₁, b₂⟩ : ∃ P : Packer (paged 8 σ n).bits 8, P.Reads ∧ Nat.card P.carrier.T = 2 ^ 8 := by
    let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
    refine ⟨⟨⟨Small, (small 8).points, (small 8).slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
      fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_, card_small⟩
    · rintro _ ⟨v, rfl⟩ h
      rw [show v = 0 from ((frame 8 counted).bits.pr_up v).symm.trans h, map_zero]
      rfl
    · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
      rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
        θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases z : c = c'
      · simp [z]
      · simp [z, Ne.symm z]
  choose ring r₁ r₂ using words_pack tower (small 8) fifteen card_small
  refine ⟨fun | .bit => bit | .ring m => ring m | .zero | .lane _ | .wide | .key | .toss | .guard => ⟨⟨Small, (small 8).points, (small 8).slots⟩, fun _ => default, 0⟩,
    ⟨b₁, r₁⟩, fun s => ?_⟩
  cases s with
  | bit => exact ⟨8, b₂⟩
  | ring m => exact r₂ m
  | _ => exact ⟨8, card_small⟩

/-- **The samplers of the specifications meet the premises.** On the row 17 of 25 beside 8, at the widths of chains that fit, such a deployment exists with counted circuits on one
slot with no bundle, and on nine slots with each place in use packed and read back, for each number of pages from `2^18` on. -/
theorem row_sampled (n : ℕ) (hn : 2 ^ 18 ≤ n) : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    p.dev = devs 17 d ∧ p.N = 25 ∧ ∀ κ ∈ [1, 9], ∃ F : Frame p, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
      Fintype.card F.R.Slot = κ ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Sampled D n ∧ ∀ o, (∀ x, o.Has x.item → (((D.plan o).bundle x).isSome ↔ κ = 9)) ∧
        ∀ C C', let P := o.program ((D.plan o).at C C')
          ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V, ∀ x b, P.bundle x = some b →
            ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x := by
  obtain ⟨d, fit, pok⟩ := chains_met large (by simp)
  let g := counted
  have cnt : g.wide.Counted 55 70 60 ∧ g.narrow.Counted 63 95 70 ∧ g.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have high : Nat.card tower.high.R = (2 ^ 256) ^ 22 := by
    have ι : Fintype.card tower.high.ι = 256 := Nat.pow_right_injective le_rfl ((card_basis tower.high).trans card_big)
    rw [card_ring, ι, ← pow_mul, ← pow_mul]
  have base (κ : ℕ) [Fact (κ ≤ 8)] : let F := paged κ (devs 17 d) n
      Roomy F ∧ Sized F ∧ F.Ok ∧ F.R.Ok (bits 256) ∧ Fintype.card F.Spot ≤ 34000000 := by
    have s := Sizes.sizes (resize (frame κ g) 13 5900) rfl cnt
    have z := sized κ g 13 5900
    have f := frame_ok κ g 13 5900
    have r := rings_ok κ
    exact ⟨⟨s.1.trans (by simp), (Nat.mul_le_mul s.1 s.2.1).trans_lt (by norm_num : 34000000 * 3456 < 8 ^ 13)⟩, ⟨z.most, z.hash, z.fields, z.strings⟩,
      ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7⟩, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, (card_spots _).trans ((Nat.le_add_right ..).trans s.1)⟩
  refine ⟨d, fit, rfl, rfl, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨room, z, fo, r, s⟩ := base 0
    obtain ⟨e⟩ := Plain.exists_pairs room
    obtain ⟨D, a, φ, b⟩ := sampled hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ s le_rfl ((Fintype.card_fin 1).trans_le (by norm_num))
      (Fintype.card_fin _).le (Fintype.card_fin _).le (by rintro (_ | _) <;> exact high) nofun covers_few.2 (plan := fun _ => Plain.plan e (bare _)) fun read =>
      ⟨pok, r, fo, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
    exact ⟨_, cnt, z, Fintype.card_fin 1, covers_few.1, D, a, fun o => ⟨fun x _ => by rw [b]; exact iff_of_false nofun (by norm_num),
      fun _ _ => ⟨fun _ b => b.elim, fun _ b => b.elim⟩⟩⟩
  · obtain ⟨room, z, fo, r, s⟩ := base 8
    obtain ⟨K, rd, two⟩ := exists_packing (devs 17 d) n
    let F := paged 8 (devs 17 d) n
    let m := Fintype.card (Tag F) + F.depth + 1
    let G := repack F K m
    have room' : Roomy G := ⟨room.pairs, room.levels⟩
    obtain ⟨e⟩ := Plain.exists_pairs room'
    obtain ⟨u, -, hu⟩ := exists_subset_card_eq (s := (univ : Finset large.Party)) (n := large.f) (by decide)
    obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨u, hu⟩
    obtain ⟨e₀⟩ := exists_pairs (F := nine g 13 5900 m) ⟨room.pairs, room.levels⟩ ∅ ⟨u, hu⟩
    have sp : G.Spare := spare g 13 5900 m (full e₀ ⟨0, 0, 0, 0⟩) rfl
    have z' : Sized G := ⟨z.most, z.hash, z.fields, z.strings⟩
    obtain ⟨D, a, φ, b⟩ := sampled (F := G) hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z' ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans
      (Sizes.sizes (resize (frame 8 g) 13 5900) rfl cnt).1)) le_rfl (Fintype.card_fin 9).le (Fintype.card_fin _).le (Fintype.card_fin _).le
      (by rintro (_ | _) <;> exact high) (fun b => two b.1) covers_few.2 (plan := fun o => Plain.plan e (bundles o)) fun read =>
      ⟨pok, r, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7⟩, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room' e _ o fun x b h =>
        ⟨sp, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
        Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
    refine ⟨G, cnt, z', Fintype.card_fin 9, covers_few.1, D, a, fun o => ⟨fun x h => ?_, fun C C' => ?_⟩⟩ <;> rw [b]
    · exact iff_of_true (all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h)) trivial
    · obtain ⟨e₁⟩ := exists_pairs room' C C'
      exact reads_back (e := e₁) (o := o) rd.1 rd.2

end MoulinTables.Run.Witness
