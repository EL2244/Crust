import MoulinTables.Witness.Two.Engine.Specified
import MoulinTables.Witness.Engine.Laid
import MoulinTables.Witness.Engine.Packs

/-! # Two rounds on the engine as specified, with the samplers of the specifications

As in `Witness/Engine/Sampled`. Values modulo `M₀` and modulo its primes are read from strings of eight bytes with 16 spares too. Each entry of a label has strings of its own for each
prime, where the specification reads one value modulo `M₀` for all five. Pads and coins modulo `P` are read in turn, eight bytes at a time. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness Opened.Lanes
open _root_.MoulinTables.Two.Run.Frame
open SeedEngine.Specified.Witness.Size (Coded)
open SeedEngine.Witness (packOfHom)
open MoulinCores (bits)
open MoulinCores.Run.Witness (Packer)
open MoulinCores.Run.Witness.Nine (Small card_small card_big fifteen)
open MoulinTables.Witness (chains_serve)
open MoulinTables.Two.Witness (large middle rows_ok)
open MoulinTables.Run.Witness (card_ring card_basis)
variable {p : Profile} (F : Frame p)

/-- The rings as tuples of numbers: `K` as 256 bits, `L` as six residues modulo `P`, the check ring for words as 22 numbers of 256 bits, and the ring of a bundle as bits. -/
structure Atoms where
  (k : ZMod (2 ^ 256) ≃ F.R.K) (l : (Fin 6 → Fp) ≃ F.L) (ring : (Fin 22 → ZMod (2 ^ 256)) ≃ F.words.check.Λ)
  (carrier : ∀ b, Σ w, (Fin w → ZMod 2) ≃ (F.carrier b).T) (mac : (Fin 32 → Fin 256) ≃ F.Mac)
namespace Atoms
variable {F} (a : Atoms F)
@[reducible] def field : Laned F.R.K := .one element a.k
@[reducible] def check : (c : Option Bool) → Laned (F.check c).Λ 
  | none => a.field | some false => .many element 22 a.ring | some true => .many .wide 6 a.l
/-- The values that circuits read. -/
@[reducible] def circuit (F : Frame p) := (Coded.pi fun r : F.Root => word r.size).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : Fin (5 * 256) => Coded.many Lane.bit F.wide.drawn (.refl _)).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : Fin (6 * 256) => Coded.many Lane.bit F.narrow.drawn (.refl _)).prod
  (Coded.pi fun _ : F.Index => Coded.many Lane.bit F.kit.drawn (.refl _))
theorem modulus_le (m : ℕ) : 0 < modulus m ∧ modulus m ≤ 2 ^ 29 := by unfold modulus primes; split <;> decide
theorem prime_le (m : ℕ) (i : Fin 5) : 0 < primes m i ∧ primes m i ≤ 2 ^ 29 := by unfold primes; split <;> fin_cases i <;> norm_num
theorem row_le (r : Row) : 0 < r.n ∧ r.n ≤ 256 := by cases r <;> decide
/-- The pieces of `r`, `γ` and `r̂`. -/
@[reducible] def piece (p : Profile) : Laned (Piece p.row p.seeds) := (Coded.many (Lane.bits ⟨p.row.n, row_le _⟩) 256 (.refl _)).prod <|
  (Coded.many Lane.wide 128 (.refl _)).prod (.one (.small ⟨_, modulus_le p.seeds⟩) (.refl _))
/-- The labels of a holder. -/
@[reducible] def labels (F : Frame p) : Laned (Wire.Labels F.R) := .pi fun i => .many (.small ⟨_, prime_le p.seeds i⟩) (F.R.len i) (.refl _)
/-- The pieces: these with their `υ`, `μ`, seeds, labels and the values of coins. -/
@[reducible] def pieces := (Coded.pi fun _ : F.Index => piece p).prod <| (Coded.pi fun _ : F.Index => piece p).prod <|
  (Coded.pi fun _ : F.Index => Coded.many Lane.big (5 * 256) (.refl _)).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : p.Party => Coded.pi fun _ : Bool => a.field).prod <|
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : p.Party => labels F).prod <| (Coded.pi fun _ : p.Party => labels F).prod
  (Coded.pi fun _ : F.Index => Coded.pi fun _ : Part p => a.field)
@[reducible] def sources : Laned F.Sources := .via ((circuit F).prod a.pieces)
  ⟨fun x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩,
    fun s => ((s.root, s.wide, s.narrow, s.coin), s.piece, s.round, s.μ, s.seed, s.label, s.delta, s.toss), fun _ => rfl, fun _ => rfl⟩
/-- The value at a place. -/
@[reducible] def value (F : Frame p) : (x : F.Spot) → Laned (F.kind x.sort).V
  | .square r => word r.size | .cover .. => word p.row.wideTop | .difference _ => word 21 | .gram .. => .one .wide (.refl _)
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

theorem check_within (c) : Within (a.check c) 6528 72000000 := by
  rcases c with _ | _ | _
  exacts [(Within.one ..).mono (by decide) (by decide), (Within.many ..).mono (by decide) (by decide), (Within.many ..).mono (by decide) (by decide)]
set_option exponentiation.threshold 300 in
theorem seeded_within (n : p.N ≤ 25) {κ} (z : Sized F κ) (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000)
    (top : F.top ≤ 13) (slots : Fintype.card F.R.Slot ≤ 9) (C C') : Within (a.codes C C').seeded (2 ^ 32) (2 ^ 40) := by
  have most := z.most
  have i : Fintype.card F.Index ≤ 128 := (Fintype.card_fin _).trans_le most.le
  have j : Fintype.card p.Party ≤ 25 := (Fintype.card_fin _).trans_le n
  have fin (k : ℕ) : Fintype.card (Fin k) ≤ k := (Fintype.card_fin _).le
  have bit {k m : ℕ} (h : k ≤ m) : Within (Coded.many Lane.bit k (.refl _)) m 0 := (Within.many ..).mono ((mul_one k).trans_le h) le_rfl
  have K : Within a.field 256 0 := Within.one ..
  have small (m) (k : ℕ) : Within (Coded.many (Lane.small m) k (.refl _)) (k * 1088) (k * 1) := Within.many ..
  have len (i : Fin 5) : F.R.len i ≤ 52 := by
    rw [z.text.labels.1 i]
    exact (Nat.clog_anti_left (by norm_num) (Wire.Witness.primes_facts _ i).2).trans ((Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num))
  have L : Within (labels F) (5 * (52 * 1088)) (5 * (52 * 1)) :=
    .pi (fun i => (small _ _).mono (Nat.mul_le_mul_right _ (len i)) (Nat.mul_le_mul_right _ (len i))) (fin _)
  have P : Within (piece p) (256 * 22 + (128 * 1088 + 1088)) (0 + (128 * 12000000 + 1)) :=
    ((Within.many ..).mono (Nat.mul_le_mul_left _ ((one_mul _).trans_le (n_le p.row))) le_rfl).prod ((Within.many ..).prod (Within.one ..))
  have roots : Fintype.card F.Root ≤ 34000000 := (Fintype.card_le_of_injective Spot.square fun _ _ e => by cases e; rfl).trans r
  have part : Fintype.card (Part p) ≤ 77 := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  have d : Within (circuit F) _ _ := (Within.pi (fun r : F.Root => word_within r.size) roots).prod <|
    (Within.pi (fun _ => .pi (fun _ => bit c.1) (fin _)) i).prod <| (Within.pi (fun _ => .pi (fun _ => bit c.2.1) (fin _)) i).prod (.pi (fun _ => bit c.2.2) i)
  have e : Within a.pieces _ _ := (Within.pi (fun _ => P) i).prod <| (Within.pi (fun _ => P) i).prod <|
    (Within.pi (fun _ => (Within.many Lane.big (5 * 256) (.refl _)).mono (le_refl (1280 * 1056)) (le_refl 1280)) i).prod <|
    (Within.pi (fun _ => .pi (fun _ => .pi (fun _ => K) Fintype.card_bool.le) j) i).prod <| (Within.pi (fun _ => .pi (fun _ => L) j) i).prod <|
    (Within.pi (fun _ => L) j).prod (.pi (fun _ => .pi (fun _ => K) part) i)
  have v : Within (.pi (value F)) (128 * 128 * 1088 + 34000000 * 22) (128 * 128 * 12000000 + 34000000 * 0) := by
    refine .pi_two (w := 22) (t := 0) (w' := 1088) (t' := 12000000) (n' := 128 * 128) (fun x => ∃ y : F.Index × Fin 128, .gram y.1 y.2 = x) (fun x h => ?_) ?_ r ?_
    · have b : Within (.one .bit (.refl _) : Laned (ZMod 2)) 22 0 := (Within.one ..).mono (by decide) le_rfl
      cases x
      exacts [word_within _, b, b, b, b, b, word_within _, word_within 21, absurd ⟨(_, _), rfl⟩ h]
    · rintro _ ⟨y, rfl⟩
      exact Within.one ..
    · refine (card_le_card (t := univ.image fun y : F.Index × Fin 128 => Spot.gram y.1 y.2) fun x h => ?_).trans (card_image_le.trans ?_)
      · simpa only [mem_filter, mem_image, mem_univ, true_and] using h
      rw [card_univ, Fintype.card_prod]
      exact Nat.mul_le_mul i (fin _)
  refine ((a.codes C C').seeded_within (((d.prod e).via _).prod v) (u := 6528) (v := 72000000) ?_ top ?_ slots j).mono (by norm_num) (by norm_num)
  · rintro (_ | m | b); exacts [a.check_within none, m.elim, a.check_within (some b)]
  · exact (Fintype.card_le_of_surjective (ringAt C C') (by rintro (_ | m | b); exacts [⟨none, rfl⟩, m.elim, ⟨some b, rfl⟩])).trans (by simp)
theorem card_coins (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) : Fintype.card a.coins.ι ≤ 3 * (11801 * 22) := by
  have one (c) : Fintype.card (a.check c).ι ≤ 22 := by
    rcases c with _ | _ | _
    exacts [Fintype.card_unit.trans_le (by norm_num), (Fintype.card_fin _).le, (Fintype.card_fin _).trans_le (by norm_num)]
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
theorem sampled {n : ℕ} (hn : 2 ^ 19 ≤ n) (join : (reach 1 n).Pages Page ≃ F.Tail) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) {κ} (z : Sized F κ)
    (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000) (top : F.top ≤ 13) (slots : Fintype.card F.R.Slot ≤ 9)
    (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) (ring : Nat.card F.words.check.Λ = (2 ^ 256) ^ 22)
    (carrier : ∀ b, ∃ w, Nat.card (F.carrier b).T = 2 ^ w) (family : ∀ B ∈ F.family, 2 ≤ #B)
    {plan : F.Order → F.Plan} (ok : ∀ read, Deployment.Ok ⟨plan, read⟩ (2 ^ 256) (bits 256)) :
    ∃ D : F.Deployment, Sampled D n ∧ ∃ φ, D.plan = fun o => { plan o with coins := φ } := by
  have : NeZero (2 ^ 256) := ⟨(Nat.two_pow_pos _).ne'⟩
  let a : Atoms F := ⟨(Fintype.card_eq.1 ((ZMod.card _).trans z.fields.1.symm)).some, (exists_many prime 6 (Nat.card_eq_fintype_card.trans z.fields.2.2)).some,
    (exists_many _ 22 ring).some, fun b => (exists_bits (carrier b)).some,
    (Fintype.card_eq.1 ((card_bytes 32).trans z.hash.2.symm)).some⟩
  let φ := (turn a.coins (tailBytes join)).read (Lanes.value a.coins)
  obtain ⟨read, rd⟩ := deployed_reads F z.strings.some
  have h := ok read
  have fair := Specified.Proof.even _ F.Coins _ _ (turn_fits a.coins (tailBytes join))
  have ok : Deployment.Ok (F := F) ⟨fun o => { plan o with coins := fun _ => φ }, read⟩ (2 ^ 256) (bits 256) :=
    ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, fun _ => fair⟩, h.fields⟩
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

variable {κ : ℕ} (h : Site p κ) (Φ : Finset (Finset p.Party)) (r : p.row ≠ .three) {n : ℕ}
/-- Ways into bundles that read back, in rings whose sizes are powers of 2. -/
theorem exists_packing : ∃ K : ∀ s, Packer ((paged h Φ r n).kind s) 8, ((K .bit).Reads ∧ ∀ m, (K (.ring m)).Reads) ∧
    ∀ s, ∃ w, Nat.card (K s).carrier.T = 2 ^ w := by
  obtain ⟨bit, b₁, b₂⟩ : ∃ P : Packer (paged h Φ r n).bits 8, P.Reads ∧ Nat.card P.carrier.T = 2 ^ 8 := by
    let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
    refine ⟨⟨⟨Small, (small h).points, (small h).slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
      fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_, card_small⟩
    · rintro _ ⟨v, rfl⟩ e
      rw [show v = 0 from ((frame h Φ (counted r)).bits.pr_up v).symm.trans e, map_zero]
      rfl
    · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
      rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
        θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases z : c = c'
      · simp [z]
      · simp [z, Ne.symm z]
  choose ring r₁ r₂ using words_pack tower (small h) fifteen card_small
  refine ⟨fun | .bit => bit | .ring m => ring m | .zero | .lane _ | .wide | .small _ | .key | .toss => ⟨⟨Small, (small h).points, (small h).slots⟩, fun _ => default, 0⟩,
    ⟨b₁, r₁⟩, fun s => ?_⟩
  cases s with
  | bit => exact ⟨8, b₂⟩
  | ring m => exact r₂ m
  | _ => exact ⟨8, card_small⟩
theorem card_high : Nat.card tower.high.R = (2 ^ 256) ^ 22 := by
  have ι : Fintype.card tower.high.ι = 256 := Nat.pow_right_injective le_rfl ((card_basis tower.high).trans card_big)
  rw [card_ring, ι, ← pow_mul, ← pow_mul]
variable (hn : 2 ^ 19 ≤ n) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25)
include h r hn N
theorem plain_sampled : ∃ F : Frame p, Capped F ∧ Sized F (κ + 1) ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Sampled D n ∧ ∀ o x, (D.plan o).bundle x = none := by
  obtain ⟨room, z, fo, c, s, -⟩ := base h ∅ r n
  obtain ⟨e⟩ := exists_pairs room
  obtain ⟨D, a, φ, b⟩ := sampled hn (.refl _) N z ⟨c.1.1, c.2.1.1, c.2.2.1⟩ s le_rfl (z.slots.1.trans_le (Nat.succ_le_succ h.sizes.2.2)) (Fintype.card_fin _).le
    (Fintype.card_fin _).le card_high nofun (fun _ x => (notMem_empty _ x).elim) (plan := fun _ => plan e (bare _))
    fun read => ⟨h.ok, rings_ok h, fo, h.one, fun o _ => plan_ok h.many room e _ o nofun, z.large⟩
  exact ⟨_, c, z, Nat.zero_le _, D, a, fun o x => by rw [b]; rfl⟩
theorem packed_sampled (spare : (frame h Φ (counted r)).Spare) (few : #Φ ≤ 2 ^ 16 ∧ ∀ B ∈ Φ, 2 ≤ #B) : ∃ F : Frame p, Capped F ∧ Sized F (κ + 1) ∧
    #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Sampled D n ∧ ∀ o, Packs (D.plan o) o := by
  obtain ⟨room, z, fo, c, -, -⟩ := base h Φ r n
  obtain ⟨K, rd, two⟩ := exists_packing h Φ r (n := n)
  let g := counted r
  let F := paged h Φ r n
  let m := Fintype.card (Tag F) + F.depth + 1
  let G := repack F K m
  have room' : Roomy G := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := exists_pairs room'
  have z' : Sized G (κ + 1) := ⟨z.most, z.hash, z.fields, z.strings, z.text, z.slots⟩
  obtain ⟨D, a, φ, b⟩ := sampled (F := G) hn (.refl _) N z' ⟨c.1.1, c.2.1.1, c.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans (Sizes.sizes G rfl c).1)) le_rfl
    (z.slots.1.trans_le (Nat.succ_le_succ h.sizes.2.2)) (Fintype.card_fin _).le (Fintype.card_fin _).le card_high (fun b => two b.1)
    few.2 (plan := fun o => plan e (bundles o)) fun read => ⟨h.ok, rings_ok h, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7, fo.8⟩, h.one,
      fun o _ => plan_ok (F := G) h.many room' e _ o (bundles_ok spare), z'.large⟩
  exact ⟨G, c, z', few.1, D, a, fun o => by
    rw [b]
    exact ⟨all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega), reads_back rd.1 rd.2 e⟩⟩
omit h r N

/-- **The samplers of the specifications meet the premises.** On the rows 17 of 25 beside 8 and 7 of 10 beside 3, at the widths of chains that fit, such a deployment exists with
counted circuits on one slot with no bundle, and on nine or four slots with each place in use packed and read back but the residues modulo `P`, for each number of pages from
`2^19` on. -/
theorem rows_sampled : ∀ x ∈ [(large, 9), (middle, 4)], ∃ d : Chains, ChainsFit d ∧ let p : Profile := { x.1 with dev := devs x.1.row.n d }
    p.dev = devs p.row.n d ∧ p.N ≤ 25 ∧
    (∃ F : Frame p, Capped F ∧ Sized F 1 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Sampled D n ∧ ∀ o x, (D.plan o).bundle x = none) ∧
    ∃ F : Frame p, Capped F ∧ Sized F x.2 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Sampled D n ∧ ∀ o, Packs (D.plan o) o := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 large rows_ok.1
    have h := site_large _ ok le_rfl
    have N : large.f + 2 ≤ large.N ∧ large.N ≤ 25 := ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩
    exact ⟨d, fit, trivial, N.2, plain_sampled (site_large _ ok (Nat.zero_le _)) nofun hn N, packed_sampled h _ nofun hn N (spare_large h _) covers_few⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 middle rows_ok.2.1
    have h := site_middle _ ok (by norm_num : 3 ≤ 8)
    have N : middle.f + 2 ≤ middle.N ∧ middle.N ≤ 25 := ⟨(by decide : 3 + 2 ≤ 10), (by decide : 10 ≤ 25)⟩
    refine ⟨d, fit, trivial, N.2, plain_sampled (site_middle _ ok (Nat.zero_le _)) nofun hn N,
      packed_sampled h _ nofun hn N (spare_all h _ (by decide : 2 * 3 + (3 + 1) ≤ 10) le_rfl) ⟨?_, fun B b => (mem_powersetCard.1 b).2 ▸ by norm_num⟩⟩
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact (by decide : Nat.choose 10 5 ≤ 2 ^ 16)

end MoulinTables.Two.Run.Witness
