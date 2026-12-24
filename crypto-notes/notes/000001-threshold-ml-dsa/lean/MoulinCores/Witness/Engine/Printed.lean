import MoulinCores.MainEnds
import MoulinCores.Witness.Engine.Together
import MoulinCores.Witness.Engine.Runs
import MoulinCores.Witness.Engine.When
import MoulinCores.Witness.Beside
import MoulinCores.Witness.Engine.When.Misses

/-! # The row 17 of 25 of the specification

The profile has the numbers of section 2 of specs/serac.md at 17 of 25 beside 8 in two stages: the chain with five lines on 20 dealers, `b' = 19`, cells of 11 and 10 bits,
the scale 480, the blocks with their openers, the window of each place, and the chains of the noise. The frame has nine slots with the slot of each place, checks in degree
256, the order of dealers with its 17 turns, and the first nine signers as holders of dithers and as keepers. A group of the specification crosses blocks, which the
model does not allow, so here each place has a group of its own and reads its line of the chain. -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinCores.Run.Printed
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness Run.Witness Honest

/-! ## The chain -/
/-- The chain on 20 dealers. Place `l` of a stage reads the line `⌊l/154⌋`. -/
@[reducible] def twenty : Engine where
  f := 8
  b := 19
  dealers := 20
  lines := 5
  groups := 6 * 256
  inner := [[(2, 1), (3, 1)], [(4, 1), (5, 1)], [(6, 1), (7, 1), (8, 1)], [(9, 1), (10, 1)], [(11, 1), (12, 1)], [(13, 1), (14, 1)],
    [(17, 1), (18, 1), (19, 1)], [(21, 1), (24, -1)], [(16, 1), (26, 1)], [(25, 1), (15, 1)], [(0, 1), (27, 1)]]
  last := ![[(24, 1), (28, 1), (29, 1)], [(22, 1), (23, 1), (27, 1)], [(20, 1), (21, -1), (25, -1), (28, 1)], [(1, 1), (26, 1), (30, 1)],
    [(23, 1), (29, -1), (30, -1)]]
  seat := ⟨fun i => (i, ⟨i.val % 768 / 154, by omega⟩), fun _ _ h => congrArg Prod.fst h⟩
  cuts := [3, 3]
/-- The columns by kind, the kind of each dealer's column, and minors by kinds. -/
def columns : List (List ℤ) := [[0, 0, 0, 1, -1], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, -1, 1, -1], [0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [1, -1, 0, -1, 1],
    [1, 0, -1, 0, -1], [1, 0, 0, 0, -1], [1, 0, 1, 0, 0], [1, 0, 1, 1, 0]]
def kinds : List ℕ := [0, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 10, 10]
def minors : List (List ℕ) := [[0, 1, 2, 3, 8], [0, 1, 5, 6, 9], [2, 3, 5, 6, 7], [0, 2, 3, 9, 10], [0, 2, 4, 7, 9], [0, 5, 6, 8, 10], [1, 2, 4, 8, 9], [0, 1, 4, 7, 8],
    [0, 3, 4, 5, 9], [1, 3, 7, 8, 10], [0, 1, 3, 4, 10], [0, 2, 5, 7, 10], [0, 3, 7, 9, 10], [0, 4, 6, 8, 9], [1, 2, 6, 7, 10], [1, 3, 4, 6, 9],
    [1, 4, 5, 8, 10], [0, 2, 4, 8, 10], [0, 4, 6, 9, 10], [1, 5, 6, 8, 9], [2, 3, 4, 5, 6], [2, 3, 4, 5, 7], [2, 3, 4, 6, 7], [2, 3, 5, 6, 10],
    [2, 4, 5, 6, 7], [2, 4, 8, 9, 10], [3, 5, 6, 7, 10], [0, 1, 2, 4, 10], [0, 3, 4, 8, 10], [0, 4, 5, 7, 10], [1, 2, 3, 8, 10], [1, 4, 6, 7, 10],
    [2, 3, 5, 7, 10], [2, 3, 6, 7, 10], [4, 5, 8, 9, 10], [0, 3, 4, 5, 6], [0, 6, 7, 8, 10], [1, 2, 4, 6, 8], [1, 2, 4, 7, 10], [1, 3, 4, 5, 7],
    [1, 4, 5, 6, 10], [2, 4, 5, 9, 10], [2, 5, 6, 7, 10], [3, 4, 6, 8, 10], [3, 4, 7, 9, 10], [1, 2, 3, 4, 9], [1, 2, 4, 6, 9], [1, 2, 5, 7, 9],
    [1, 3, 4, 5, 9], [1, 4, 5, 7, 9], [2, 3, 4, 5, 10], [2, 3, 4, 6, 10], [2, 3, 4, 7, 10], [2, 4, 5, 6, 10], [2, 4, 5, 7, 10], [2, 4, 6, 7, 10],
    [3, 4, 5, 6, 8], [3, 4, 5, 6, 9], [3, 4, 5, 6, 10], [3, 4, 5, 7, 10], [3, 4, 6, 7, 10], [4, 5, 6, 7, 10], [4, 6, 7, 8, 9]]
theorem short (l) : twenty.below l + twenty.above l ≤ 171 := by revert l; decide +kernel
/-- **The chain of the specification meets the premises,** with the listed ranges `(κ'⁻, κ'⁺)`. Its matrix keeps its rank after any 8 columns are removed. -/
theorem twenty_ok : twenty.Ok 11 10 ∧ (List.ofFn fun l => (twenty.below l, twenty.above l)) = [(25, 129), (40, 114), (55, 116), (40, 114), (101, 70)] :=
  ⟨⟨by decide, Lift.rank_of_check twenty 11 (kinds.getD · 0) (fun κ l => (columns.getD κ []).getD l 0) (kinds.count ·) minors
      (by decide +kernel : Forms twenty columns kinds) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun l => by have := short l; have : Common.q = 8380417 := rfl; omega⟩, by decide +kernel⟩

/-! ## The profile -/
/-- Block `b` of a stage holds its places from `⌊768 b/17⌋` up to `⌊768 (b + 1)/17⌋`. -/
def blockOf (i : Place) : Fin 34 := ⟨i.val / 768 * 17 + (17 * (i.val % 768) + 16) / 768, by have := i.2; omega⟩
/-- Blocks, openers and widths, before the rule for the lift. -/
@[reducible] def base : Profile := { row 8 17 480 34 blockOf (·.val / 17) nine with dev := chains.dev }
theorem opens_many : ∀ m : Fin 17, 768 ≤ #{i : Fin 1536 | ∃ t : Fin 9, (i.val / 768 * 17 + (17 * (i.val % 768) + 16) / 768 + t.val) % 17 = m.val} := by
  decide +kernel
theorem base_ok : base.Ok where
  scale := .inr (.inr rfl)
  sizes := inRuns_ok.sizes
  widths := met.2.widths
  stages := inRuns_ok.stages
  openers := inRuns_ok.openers
  places c j hj := by
    obtain ⟨m, rfl⟩ : j ∈ Set.range (c.1.orderEmbOfFin c.2) := by rw [range_orderEmbOfFin]; exact hj
    refine (opens_many m).trans (card_le_card fun i hi => ?_)
    obtain ⟨t, ht⟩ := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ _, mem_nine.2 ⟨t, congrArg _ (Fin.ext ht)⟩⟩
  range _ _ _ _ _ _ _ := wobble_range _ _
/-- The row, with the engine's rule for the lift. -/
abbrev printed : Profile := ontoLate twenty base
theorem printed_ok : printed.Ok := lateFits _ _ twenty_ok.1 base_ok
theorem inside (i) : ∃ v, printed.Inside i v := ⟨4000000, by
  have v : (4000000 : Fq).val = 4000000 := by decide +kernel
  have := short (twenty.seat i).2
  show twenty.above _ + _ ≤ _ ∧ _ + twenty.below _ + _ < 8380417
  rw [v]; omega⟩

/-- **Over the ideal steps this row signs at a rate,** with noise from the chains and beside up to eight corrupt signers that follow the steps. The dither has one part, as in `RateBeside`. -/
theorem signs_beside (C : Finset printed.Party) (hC : #C ≤ 8) (N : MoulinCores.Counts) (v : Choices printed) (msg : KeyOnly.Public → Bytes) (h₁ : 1 ≤ N.tries)
    (h₂ : 1 ≤ N.tests) (h₀ : ∀ j ∈ C, v.points.unit j = 0) (hu : ∑ j ∈ printed.signers v.crew, v.points.unit j = 1)
    (hb : ∑ j ∈ printed.signers v.crew, v.points.base j = 0) : 0.083 ≤ Common.Pr (signsWith chains.draw C N v msg) := by
  have prod : 0.6 * 0.87 ≤ keyShare * challengeShare := mul_le_mul shares.1 shares.2 (by norm_num) (by linarith [shares.1])
  have small : bits 20 ≤ 1e-6 := by rw [Join.bits_ofNat]; norm_num
  have := (Main.rateBeside printed C N v msg _ printed_ok ⟨rfl, rfl, (chains_priced (inRuns, chains) (by simp)).2.2.1, fun i => (short _).trans (by norm_num)⟩
    hC h₁ h₂ h₀ hu hb (.inr ⟨_, met.1, rfl, rfl⟩)).1 ⟨rfl, rfl, rfl⟩
  nlinarith

/-! ## The frame -/
theorem helpers (S : printed.Crew) : #S.1ᶜ = 8 := by rw [card_compl, S.2]; rfl
/-- The order of a batch: the helpers, and then the signers from number `τ` on in a cycle. -/
def order' (S : printed.Crew) (τ : Fin 17) (d : Fin 25) : Fin 25 :=
  if h : d.val < 8 then S.1ᶜ.orderEmbOfFin (helpers S) ⟨d, h⟩ else S.1.orderEmbOfFin S.2 ⟨(d.val - 8 + τ.val) % 17, Nat.mod_lt _ (by norm_num)⟩
theorem order_injective (S τ) : Injective (order' S τ) := fun d d' e => by
  have out (i j) : S.1ᶜ.orderEmbOfFin (helpers S) i ≠ S.1.orderEmbOfFin S.2 j := fun z =>
    mem_compl.1 (S.1ᶜ.orderEmbOfFin_mem (helpers S) i) (z ▸ S.1.orderEmbOfFin_mem S.2 j)
  unfold order' at e
  split_ifs at e with a b b
  · exact Fin.ext (congrArg Fin.val ((S.1ᶜ.orderEmbOfFin (helpers S)).injective e) :)
  · exact (out _ _ e).elim
  · exact (out _ _ e.symm).elim
  · have : (d.val - 8 + τ.val) % 17 = (d'.val - 8 + τ.val) % 17 := congrArg Fin.val ((S.1.orderEmbOfFin S.2).injective e)
    exact Fin.ext (by omega)
theorem exists_core : ∃ c : CoreCircuit twenty, c.holders = 9 ∧ c.Ok 11 10 ∧ c.Counted := circuitsCounted.2.2 twenty 11 10 9 twenty_ok.1 (by decide)
def core : CoreCircuit twenty := exists_core.choose
theorem core_holders : core.holders = 9 := exists_core.choose_spec.1
/-- The frame, before bundles, levels and pairs are sized. Rings, points and the circuits for nonces and kits are those of `Nine`. A batch has up to 256 items. -/
@[reducible] def frame : Frame printed := { Nine.frame with
  e := twenty
  core := core
  turns := 16
  named := id
  coins := id
  home := blockOf
  dealer S τ _ _ := (Fin.castLEEmb (by decide : 20 ≤ 25)).trans ⟨order' S τ, order_injective S τ⟩
  holder c _ := (Fin.castLEEmb core_holders.le).trans (firstSigners printed_ok c)
  groupSlot _ g := ⟨g.val % 768 % 154 / 18, by omega⟩
  keeper := firstSigners printed_ok
  most := 256, deep := 24 }
variable (t a n : ℕ)
def packer : ∀ s, Packer ((resize frame t a).kind s) 8
  | .bit => Nine.packer t a .bit | .short m => Nine.packer t a (.short m) | .long m => Nine.packer t a (.long m) | .residue => Nine.packer t a .residue
  | .terms => Nine.packer t a .terms | .wide => Nine.packer t a .wide | .low => Nine.packer t a .low | .high => Nine.packer t a .high
/-- The frame with `t` levels, two vectors of `a` weights and names for bundles under `n`. -/
abbrev sized := repack (resize frame t a) (packer t a) n

theorem packer_reads (s) : s ≠ .terms → s ≠ .residue → s ≠ .wide → s ≠ .low → s ≠ .high → (packer t a s).Reads := by
  have := Nine.packer_reads t a s
  cases s <;> exact this
theorem frame_ok : (sized t a n).Ok where
  engine := ⟨twenty_ok.1, le_rfl, fun _ => rfl⟩
  circuits := ⟨exists_core.choose_spec.2.1, (Nine.frame_ok t a n).circuits.2⟩
  coins v ξ := (PMF.map_id _).symm
  lift := ontoLate_lift twenty base
  roles c := ⟨subset_univ _, (by decide : 2 * 8 + 1 ≤ #(univ : Finset (Fin 25))), fun _ _ _ _ => mem_univ _,
    fun _ _ => (printed.signers c).orderEmbOfFin_mem (printed_ok.sizes.2.2 c) _⟩
  holders := core_holders.ge
  points := ⟨fun _ => rfl, fun _ => rfl⟩
  slots := ⟨fun _ => rfl, fun _ => rfl⟩
  sizes := ⟨seeds, (by norm_num : 256 * (6 * 256) ≤ 2 ^ 20)⟩
theorem rings_ok : (sized t a n).rings.Ok (bits 252) :=
  have h := Nine.rings_ok t a n
  ⟨h.majority, fun c _ => (printed.signers c).orderEmbOfFin_mem (printed_ok.sizes.2.2 c) _, h.slots, h.split, h.back, h.large, h.one, h.top, h.low⟩
theorem roomy {t a : ℕ} (h : Roomy (resize frame t a)) : Roomy (sized t a n) := by
  have c : Nat.card (sized t a n).Spot = Nat.card (resize frame t a).Spot :=
    (Nat.card_congr (proxy_equiv% (sized t a n).Spot).symm).trans (Nat.card_congr (proxy_equiv% (resize frame t a).Spot))
  have r : Run.Witness.rows (sized t a n) = Run.Witness.rows (resize frame t a) := by simp only [Run.Witness.rows, ← Nat.card_eq_fintype_card, c]
  exact ⟨h.layers, r.le.trans h.pairs, (congrArg (· * products (resize frame t a)) r).trans_lt h.levels⟩
theorem spare (o : (sized t a n).Order) : o.Spare := by
  have same {d d' : DecidableEq (Fin 25)} {j O} {S : Finset (Finset (Fin 25))} (z : @insert _ _ (@instInsert _ d) j O ∈ S) :
      @insert _ _ (@instInsert _ d') j O ∈ S := Subsingleton.elim d d' ▸ z
  refine ⟨(by decide : 2 * 8 + Fintype.card (Fin 9) ≤ #(univ : Finset (Fin 25))), (by decide : Fintype.card (Fin 9) ≤ 8 + 1),
    (wide_ok ∅ (by simp)).2.2.2.2.1, fun A _ (hA : #(univ : Finset (Fin 25)) ≤ #A + 8) => ?_⟩
  have low (A : Finset (Fin 25)) (hA : 25 ≤ #A + 8) : #Aᶜ ≤ 8 := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨O, o₁, o₂, o₃⟩ := (wide_ok _ (low A hA)).2.2.2.2.2
  exact ⟨O, fun j hj => by_contra fun z => disjoint_left.1 o₂ hj (mem_compl.2 z), o₁, fun j _ hj => same (o₃ j hj)⟩

/-! ## The claims -/
/-- A deployment that is in bounds, packs each kept or open place and reads each message, and on which a written coordinator with no corrupt
party can sign for each set of signers. The premises of `SignsWhenOnEngine` hold too, so this coordinator signs on each path on which the tests pass. -/
structure Runs {p : Profile} {F : Frame p} (D : F.Deployment) : Prop where
  ok : D.Ok (Common.q ^ 11)
  packs : ∀ o x, (o.products x).isSome → ((D.plan o).bundle x).isSome
  reads : ∀ C C', ∃ write : (F.setting C C').Msg → F.Str, ∀ P r m, (D.rules C C').read P r (write m) = some m
  signs : ∀ C' c, ∃ write back a₀ g, ∀ lead msg, 0 < (real (D.rules ∅ C').profile).Pr
    (signingOn ⟨1, 1⟩ (F.mailPorts ∅ C') (mailCoordinator (D.rules ∅ C') c write lead back a₀ g msg) msg [msg])
  whenever : ∀ C' c lead, ∃ write back a₀ hash, let X := D.rules ∅ C'; (∀ key, GoodKey key → Honest.Fit X (Common.q ^ 11) (bits 252) ⟨1, 1⟩ key a₀) ∧
    (∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) ∧ (∀ P r y, X.read P r (write r y) = some y) ∧ ReadsBack X c write lead back ∧
    ∀ k g d, Misses X c hash k g d
/-- **The premises hold on this row, and honest runs can sign.** As in `SignsOnEngine` the chance is positive and no more, with exact noise at the widths of the chains. -/
theorem runs : ∃ (t a n : ℕ) (D : (sized t a n).Deployment), Runs D := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize frame t a) := ⟨_, _, roomy_resize frame (by norm_num : 256 * (6 * 256) * 23 + 9 * 66 ≤ 2 ^ 24)⟩
  let F := resize frame t a
  let n := Fintype.card F.Spot + (F.core.make.depth + F.core.carry.depth + F.nonce.gates.depth + F.kit.toss.depth + F.kit.add.depth + 3) + 1
  obtain ⟨e⟩ : Nonempty ((sized t a n).Row ↪ _ × _) :=
    Embedding.nonempty_of_card_le (Plain.card_rows.trans ((roomy n room).pairs.trans_eq (Fintype.card_prod _ _).symm))
  obtain ⟨C₀, hC⟩ : ∃ C' : Finset printed.Party, #C' = printed.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := Nine.setting_ok t a n (C := ∅) (C' := ⟨C₀, hC⟩) (empty_subset _)
  have z := Nine.sizes t a n ∅ ⟨C₀, hC⟩
  obtain ⟨e'⟩ := exists_pairs (roomy n room) ∅ ⟨C₀, hC⟩
  obtain ⟨read, rd⟩ := deployed_reads (sized t a n) (.refl _)
  obtain ⟨g⟩ : Nonempty (Fin 3 ↪ (sized t a n).Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card (sized t a n).Dg = _ from z.1.digest]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  let plain (o : (sized t a n).Order) : (sized t a n).Order := { o with salt := fun _ => g 0, nonce := fun a => (g 0, a), pool := some (g 0) }
  have same (o : (sized t a n).Order) (x) : (full e' o).Checked x ↔ (o.products x).isSome := by
    rw [← Deploy.checked_iff (C := ∅) (C' := ⟨C₀, hC⟩) (L := { Plain.plan e (bundles e' o) o with panel := fun _ => univ })]
    have : (full e' o).role x = (o.program' (Plan.at ∅ ⟨C₀, hC⟩ { Plain.plan e (bundles e' o) o with panel := fun _ => univ })).role x := by cases x <;> rfl
    simp only [Program.Checked, Program.Opens, this]
  have ok := frame_ok t a n
  have good (o : (sized t a n).Order) : (Plain.plan e (bundles e' o) o).Ok o := Plain.plan_ok ok (roomy n room) e _ o fun x b h =>
    ⟨spare t a n o, (same o x).1 (bundle_spec h).1, fun y hy => (bundle_spec hy).2.2.1.trans (bundle_spec h).2.2.1.symm⟩
  let D : (sized t a n).Deployment := ⟨fun o => Plain.plan e (bundles e' (plain o)) (plain o), read⟩
  have small : Common.q ^ 11 ≤ 2 ^ 256 := by norm_num
  have fine : D.Ok (Common.q ^ 11) := by
    refine ⟨printed_ok, ok, ⟨s.one, by decide⟩, ⟨s.field, s.char, s.order, s.free ()⟩, fun o _ => ?_, by norm_num, fun c => ?_⟩
    · have h := good (plain o)
      exact ⟨h.panels, h.wide, h.narrow, h.trees, h.rows, h.blocks, h.folds, h.groups, h.bundles, h.tags, h.rings, h.fair⟩
    · rcases c with _ | _ | b
      · exact le_of_le_of_eq small z.1.two.symm
      · obtain ⟨m, ⟨-, h⟩, -⟩ := z.1.odd
        exact le_of_eq h.symm
      · exact le_of_le_of_eq small (z.2 b).symm
  refine ⟨t, a, n, D, fine, fun o x h => all_packed (F := F) ⟨ok.engine, ok.circuits, ok.coins, ok.lift, ok.roles, ok.holders, ok.points, ok.slots,
    ok.sizes, nofun⟩ (by omega) (by omega) Bool.toNat_le ((same (plain o) x).2 h), rd _, fun C' c => ?_, fun C' c lead => ?_⟩
  all_goals
    obtain ⟨write, wr⟩ := rd D.plan ∅ C'
    choose back bk using fun k => reads_back (e := e') (o := plain (order c k (g 0) fun _ => g 0)) (packer_reads t a)
  swap
  · have J := (deploys _ _ D _ fine).1 ∅ C' (empty_subset _)
    obtain ⟨hash, hh⟩ := misses_met c J (by norm_num) (by norm_num : 0 < 256) fun _ _ => rfl
    exact ⟨fun _ => write, back, ⟨0, (by norm_num : 0 < 256)⟩, hash, fun key gk => ⟨J, rfl, rings_ok t a n, rfl, le_rfl, le_rfl, (by norm_num : 5 ≤ 11), gk.2.2.1,
      gk.2.2.2⟩, fun _ _ _ => rfl, wr, fun k _ => bk k, hh⟩
  exact ⟨fun _ => write, back, ⟨0, (by norm_num : 0 < 256)⟩, g 1, fun lead msg => signsOnEngine _ _ C' _ c _ _ _ _ lead back _ g msg
    ((deploys _ _ D _ fine).1 ∅ C' (empty_subset _)) rfl (by norm_num) (rings_ok t a n) rfl le_rfl le_rfl inside (fun _ _ _ => rfl) wr fun k _ => bk k⟩

/-- The premises of `TestsMet` on the window and the error hold on this row, so the tests can pass together. -/
theorem tests_fit : let x := 16 * ((Common.q - 1) / 2 ^ printed.r * (Honest.flat printed * 2 ^ (printed.r - printed.r₂)))
    x < Common.q ∧ (∀ i, printed.Inside i x) ∧ 2 * (49 * 4096 + 196) + printed.cellError + 2 * core.holders < 2 * 261888 := by
  have x : 16 * ((Common.q - 1) / 2 ^ printed.r * (Honest.flat printed * 2 ^ (printed.r - printed.r₂))) = 4713984 := by decide +kernel
  have v : ((4713984 : ℕ) : Fq).val = 4713984 := by decide +kernel
  refine ⟨by rw [x]; norm_num, fun i => ?_, by rw [core_holders]; decide +kernel⟩
  have := short (twenty.seat i).2
  rw [x, Profile.Inside, v]
  change twenty.above _ + _ ≤ _ ∧ _ + twenty.below _ + _ < 8380417
  omega

theorem small {W : ℝ} (w0 : 0 ≤ W) (w : W ≤ 2 ^ 192) {c d : ℝ} (c0 : 0 ≤ c) (hc : c ≤ 2 ^ 14) (d0 : 0 ≤ d) (hd : d ≤ 2 ^ 141) :
    (c * W + d) ^ 2 / 2 ^ 510 ≤ W / 2 ^ 258 + 1 / 2 ^ 200 := by
  have a : (c * W + d) ^ 2 ≤ 2 * (c * W) ^ 2 + 2 * d ^ 2 := by nlinarith [sq_nonneg (c * W - d)]
  have b : (c * W) ^ 2 ≤ (2 ^ 14) ^ 2 * (W * 2 ^ 192) := by rw [mul_pow, pow_two W]; gcongr
  have e : d ^ 2 ≤ (2 ^ 141) ^ 2 := by gcongr
  rw [div_le_iff₀ (by positivity)]
  norm_num at a b e ⊢
  linarith
theorem per_move : (sized t a n).perMove = 9218 := by
  rw [perMove, show (sized t a n).most = 256 from rfl, show printed.slots = 34 from rfl]
/-- The engine's error on this frame, for `W` calls of its hash, `2^114` other moves and `2^62` requests. -/
theorem error_le {W : ℕ} (hW : W ≤ 2 ^ 192) : (sized t a n).error (Common.q ^ 11) W (2 ^ 114) (2 ^ 62) ≤ 1.4 / 2 ^ 124 + W * (43 / 2 ^ 256) := by
  obtain ⟨C₀, hC⟩ : ∃ C' : Finset printed.Party, #C' = printed.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have z := Nine.sizes t a n ∅ ⟨C₀, hC⟩
  have form (F : Frame printed) (e₁ : Fintype.card F.Dg = 2 ^ 512) (e₂ : Fintype.card F.Mac = 2 ^ 256) (e₃ : residues F.K.Λ = 2 ^ 256)
      (e₄ : residues F.short.check.Λ = 2 ^ 256) (e₅ : residues F.long.check.Λ = 2 ^ 256) (e₆ : F.star = 2 ^ 256 - 1) (e₇ : F.most = 256) (e₈ : F.deep = 24)
      (e₉ : F.sums = 9) : F.error (Common.q ^ 11) W (2 ^ 114) (2 ^ 62) ≤ 1.4 / 2 ^ 124 + W * (43 / 2 ^ 256) := by
    have s := small (W := W) (Nat.cast_nonneg _) (by exact_mod_cast hW) (c := 8732) (d := 8732 * (7802 * 2 ^ 114) + 2 ^ 114) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have s0 := sq_nonneg ((8732 : ℝ) * W + (8732 * (7802 * 2 ^ 114) + 2 ^ 114))
    have w0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have e : ((((25 + 256 * 34 + 3) * (W + (2 + (25 + 1) * parts 24) * 2 ^ 114) + 2 ^ 114 : ℕ) : ℝ)) = 8732 * W + (8732 * (7802 * 2 ^ 114) + 2 ^ 114) := by
      rw [show parts 24 = 300 from rfl]; push_cast; ring
    rw [Frame.error, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, show printed.N = 25 from rfl, show printed.slots = 34 from rfl, e, show parts 24 = 300 from rfl]
    generalize ((8732 : ℝ) * W + (8732 * (7802 * 2 ^ 114) + 2 ^ 114)) ^ 2 = y at s s0
    norm_num [Common.q] at s ⊢
    linarith
  exact form _ z.1.digest z.1.mac z.1.two (z.2 false) (z.2 true) z.1.star rfl rfl rfl
/-- **The bound on this row, in numbers.** Take a deployment in bounds, a corrupt set of at most eight holders, up to `2^67` attempts and `2^65` tests, and an adversary with `W` calls
of each of the three hashes for some `W ≤ 2^192`, `2^114` other moves, `2^62` requests and any number of questions on the end of a run. It forges with a chance of at most 1.315 times the advantage at either end, plus
`2^-250` for each call, `2^-165.99` for each test and `2^-123`. -/
theorem bound (D : (sized t a n).Deployment) (hD : D.Ok (Common.q ^ 11)) (C : Finset printed.Party) (C' : Sets printed.Party printed.f) (hC : #C ≤ 8)
    (e : C'.1 = Run.widen printed C) (N : MoulinCores.Counts) (P : Opened → (sized t a n).MailHearer C C' (Bytes × Sig)) (W : ℕ) (E : End)
    (hQ : N.tries ≤ 2 ^ 67) (hT : N.tests ≤ 2 ^ 65) (hW : W ≤ 2 ^ 192) (hP : ∀ w, HeardCalls (P w) W W W (2 ^ 114) (2 ^ 62)) (hE : E.Ok) :
    onMessagesHeard chains.draw N (D.rules C C') P ≤
      bits 123 + W * bits 250 + 1.005 * N.tests * bits 166 + 1.315 * E.advantage (forger N C (heardAdversary N (D.rules C C') P)) := by
  obtain ⟨x, y⟩ := deploys _ _ D _ hD
  refine ((Main.heardOnEngine _ _ C C' _ N chains).2 P _ _ _ _ _ _ _ 204 ⟨printed_ok, met.1, rfl, hQ, hT⟩ (x C C' (e ▸ (y C hC).1)) (rings_ok t a n) hP).1.trans
    ((add_le_add (error_le t a n hW) (Main.ends _ _ _ _ _ _ _ E printed_ok hQ (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Join.bits_pos _).le) hE)).trans ?_)
  have s := small (W := W) (Nat.cast_nonneg _) (by exact_mod_cast hW) (c := 1) (d := 4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have s0 := sq_nonneg ((1 : ℝ) * W + (4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64))
  have w0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have e : ((W + 4 * 2 ^ 114 + 4 * (9218 * 2 ^ 114) + 64 * (2 * (9218 * 2 ^ 114) + 1) : ℕ) : ℝ) = 1 * W + (4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64) := by
    push_cast; ring
  rw [endBound, per_move, e, Join.bits_ofNat 123, Join.bits_ofNat 250, Join.bits_ofNat 252, Join.bits_ofNat 198,
    Join.bits_ofNat 511, mul_assoc 1.005]
  generalize (N.tests : ℝ) * bits 166 = x, E.advantage _ = y, ((1 : ℝ) * W + (4 * 2 ^ 114 + 132 * (9218 * 2 ^ 114) + 64)) ^ 2 = u at s s0 ⊢
  norm_num at s ⊢
  linarith

end MoulinCores.Run.Printed
