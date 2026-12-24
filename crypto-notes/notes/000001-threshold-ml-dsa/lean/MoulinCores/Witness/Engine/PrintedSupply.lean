import MoulinCores.Witness.Engine.PrintedFirst
import MoulinCores.Witness.Engine.Supply.Bound

/-! # The premises on the engine as specified are met at the profiles of the specification

The profiles, chains and dealers are those of `Printed` and `PrintedFirst`. The frames have one slot, no packed place and checks in degree 260, and batches of up to 29 and 64. The other limits are those of
`Supply/Rows`: the KEM is a toy, positions in streams are any, and the streams are too long to run. -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinCores.Run.PrintedSupply
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Run.Frame MoulinCores.Witness Wire.Witness Run.Witness Bytewise
attribute [local instance 10000] Lift.instFactPrimeQ_moulinCores

/-- Counted circuits leave room at 13 levels and two vectors of `2^13` weights. -/
theorem room {p : Profile} (F : Frame p) {g c : ℕ} (core : F.core.Counted) (nonce : F.nonce.Counted) (kit : F.kit.Counted)
    (hg : Fintype.card F.core.make.Gate ≤ g) (hc : Fintype.card F.core.carry.Gate ≤ c) (few : F.core.holders ≤ 9)
    (layers : F.most * F.e.groups * 23 + F.sums * 66 ≤ 2 ^ F.deep)
    (all : F.most * (F.e.groups * (F.e.dealers * 29 + g) + 258 + 3 * p.N + 1536 * c + 1280 * (86 + 11) + 678 + 41 + 137) + (2 + p.N * (parts F.deep + 1)) ≤ 2 ^ 26) :
    Roomy (resize F 13 (2 ^ 13)) := by
  have rows : Run.Witness.rows F ≤ 2 ^ 26 := by
    obtain ⟨-, ⟨c, -⟩, -⟩ := nonce
    obtain ⟨-, ⟨d, -⟩, -, ⟨e, -⟩, -⟩ := kit
    rw [rows_eq]
    exact le_trans (by gcongr) all
  have prod : products F ≤ 1300 := by
    have up {ι : Type} [Fintype ι] {g : ι → ℕ} {n} (h : ∀ i, g i ≤ n) : univ.sup g ≤ n := Finset.sup_le fun i _ => h i
    obtain ⟨-, u, ⟨-, -, a⟩, -, ⟨-, -, b⟩, -⟩ := core
    obtain ⟨-, ⟨-, -, c⟩, c'⟩ := nonce
    obtain ⟨-, ⟨-, -, d⟩, -, ⟨-, -, e⟩, -⟩ := kit
    have := up fun i => (a i).1; have := up fun i => (b i).1.trans (Nat.succ_le_succ few); have := up fun i => (u i).1
    have := up fun i => (c i).1; have := up fun i => (c' i).1; have := up fun i => (d i).1; have := up fun i => (e i).1
    exact le_trans (by unfold products; gcongr) (by norm_num : 1280 + 1 + 10 + 2 + 1 + 1 + 1 + 1 ≤ 1300)
  have fits (t a : ℕ) (h₁ : 2 ^ 26 ≤ a * a) (h₂ : 2 ^ 26 * 1300 < 8 ^ t) : Roomy (resize F t a) := by
    refine ⟨layers, ?_, ?_⟩ <;> rw [rows_resize]
    · have : Fintype.card (resize F t a).A = a := Fintype.card_fin _
      exact rows.trans (h₁.trans_eq (congrArg₂ (· * ·) this this).symm)
    · exact (Nat.mul_le_mul rows prod).trans_lt h₂
  exact fits 13 (2 ^ 13) (by norm_num) (by norm_num)
theorem spots {p : Profile} {F : Frame p} (h : Roomy (resize F 13 (2 ^ 13))) (s l) : Fintype.card (refit (resize F 13 (2 ^ 13)) s l).Spot ≤ 2 ^ 27 := by
  have a : Fintype.card (resize F 13 (2 ^ 13)).A = 2 ^ 13 := Fintype.card_fin _
  exact (spots_refit ..).trans_le ((Nat.le_add_right ..).trans (h.pairs.trans ((congrArg₂ (· * ·) a a).trans_le (by norm_num))))

theorem card_bits (n : ℕ) (i : Fintype (Fin n → ZMod 2)) : @Fintype.card _ i = 2 ^ n := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-! ## 17 of 25 -/
namespace Second
open Printed
@[reducible] def base : Frame printed := { Witness.frame with
  e := twenty
  core := Printed.core
  most := 29
  turns := 16
  named := id
  coins := id
  home := blockOf
  dealer S τ _ g := Printed.frame.dealer S τ ⟨0, by norm_num⟩ g
  holder := Printed.frame.holder
  groupSlot _ _ := 0
  nonceSlot _ := 0
  kitSlot _ := 0
  carrier := nofun
  keeper := firstSigners printed_ok }
abbrev frame : Frame printed := refit (resize base 13 (2 ^ 13)) (listed 16) (listed 40)
theorem base_ok : (resize base 13 (2 ^ 13)).Ok :=
  have h := Printed.frame_ok 0 0 0
  { engine := h.engine, circuits := h.circuits, coins := h.coins, lift := h.lift
    roles c := ⟨subset_univ _, (h.roles c).2.1, fun _ _ _ _ => mem_univ _, (h.roles c).2.2.2⟩
    holders := h.holders, points := ⟨fun _ => rfl, fun _ => rfl⟩, slots := ⟨fun _ => rfl, fun _ => rfl⟩, sizes := ⟨seeds, (by norm_num : 29 * (6 * 256) ≤ 2 ^ 20)⟩ }
theorem roomy : Roomy (resize base 13 (2 ^ 13)) := by
  have c := Printed.exists_core.choose_spec.2.2
  have h : Printed.exists_core.choose.holders = 9 := Printed.core_holders
  exact room base (g := 568) (c := 14) c nonceCircuit_small.choose_spec.2 (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.2
    (c.2.2.1.1.trans_eq (by decide +kernel)) (c.2.2.2.2.1.1.trans_eq (by rw [h]; rfl)) h.le
    (by norm_num : 29 * (6 * 256) * 23 + 9 * 66 ≤ 2 ^ 20)
    (by norm_num : 29 * (6 * 256 * (20 * 29 + 568) + 258 + 3 * 25 + 1536 * 14 + 1280 * (86 + 11) + 678 + 41 + 137) + (2 + 25 * (210 + 1)) ≤ 2 ^ 26)
theorem narrow : Narrow frame :=
  have a := (Fintype.card_fin (2 ^ 13)).trans_le (by norm_num : 2 ^ 13 ≤ 2 ^ 14)
  ⟨has_big, has_odd, has_listed 16 (by norm_num), has_listed 40 (by norm_num), has_wide, rfl, (by norm_num : 25 ≤ 31), (by norm_num : 29 ≤ 128),
    Printed.core_holders.trans_le (by norm_num), spots roomy _ _,
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (by norm_num : 29 * (6 * 256 * 20) ≤ 2 ^ 20)),
    ⟨nonceCircuit_small.choose_spec.2.1.trans_le (by norm_num), (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.2.1.trans_le (by norm_num)⟩,
    ⟨a, a⟩, ⟨(by norm_num : 13 ≤ 16), le_rfl, le_rfl⟩, (Fintype.card_fin 1).trans_le (by norm_num), inferInstanceAs (IsEmpty Empty), rfl⟩
theorem sized (C C') : (frame.setting C C').Sized 260 ∧ ∀ b, residues ((frame.setting C C').more b).Λ = 2 ^ 260 :=
  ⟨⟨residues_galoisField 2 260, ⟨(), ⟨rfl, residues_galoisField Common.q 11⟩, fun _ => rfl⟩, rfl, card_bits 512 _, card_bits 256 _⟩,
    fun b => by cases b; exacts [listed_residues 16, listed_residues 40]⟩
end Second
/-- **The second kind on the engine as specified, at the profile 17 of 25 of the specification.** -/
theorem second : Witness.chains.Serve Printed.printed ⟨2 ^ 67, 2 ^ 65⟩ ∧ Second.frame.rings.Ok (bits 252) ∧ Supplied Second.frame := by
  have h := Witness.rings_ok 13 (2 ^ 13)
  refine ⟨⟨Printed.printed_ok, Witness.met.1, rfl, le_rfl, le_rfl⟩,
    ⟨h.majority, (Printed.rings_ok 0 0 0).keepers, h.slots, h.split, h.back, h.large, h.one, h.top, h.low⟩, Second.narrow, fun read => ?_⟩
  have := Second.narrow.plain.1
  have s := Witness.setting_ok 13 (2 ^ 13) (C := ∅) (C' := Tagged.eightOf) (empty_subset _)
  obtain ⟨plan, ok⟩ := deployed Printed.printed_ok (refit_ok (listed 16) (listed 40) Second.base_ok) (roomy_refit _ _ Second.roomy) ⟨s.one, (by norm_num : 8 ≤ 25)⟩
    ⟨s.field, s.char, s.order, s.free ()⟩ (Second.sized ∅ Tagged.eightOf) (residues_galoisField Common.q 11) read
  obtain ⟨D, a, -, b⟩ := Bytewise.met Second.narrow (.refl _) macBits _ ok Second.sized (by norm_num : 34 ≤ 2 ^ 10) (by norm_num : 2 * 8 + 1 ≤ 25)
  exact ⟨D, a, b⟩

/-! ## 5 of 9 -/
namespace First
open PrintedFirst
def embed : PrintedFirst.Small →+* Witness.Big := (exists_embedding 2 4 260 (by norm_num)).some
def tower (n : ℕ) : Tower n PrintedFirst.Small Witness.Big := (exists_tower embed n).some
@[reducible] def listed (n : ℕ) : Words (Fin 9) (Fin 1) n := (tower n).words small Witness.fifteen
theorem has_listed (n : ℕ) (h : n < 260) : Has (listed n).check.Λ 260 0 :=
  (Has.pi ((Nat.pow_le_pow_iff_right one_lt_two).1 ((rank_le (tower n).high).trans_eq Witness.card_big)) fun _ => .bits n h).via
    (tower n).high.basis.equivFun.symm.toEquiv
theorem listed_residues (n : ℕ) : residues (listed n).check.Λ = 2 ^ 260 := (tower n).high.residues_eq.trans Witness.card_big
@[reducible] def base : Frame printed := { PrintedFirst.frame with
  most := 64
  dealer S τ _ g := PrintedFirst.frame.dealer S τ ⟨0, by norm_num⟩ g
  groupSlot _ _ := 0
  nonceSlot _ := 0
  kitSlot _ := 0
  carrier := nofun
  K := checkOf (small.map embed) (Witness.fifteen.trans (Witness.card_big.trans (residues_galoisField 2 260).symm).le)
  embE := embed
  prK := first 2 260
  proper := inferInstanceAs (Nontrivial Witness.Big)
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  short := listed 16
  long := listed 40
  Weights := Tagged.Keys
  weights := inferInstance
  weights' := inferInstance
  weighTop := Tagged.topWeight
  weighLow := Tagged.lowWeight
  keyLow := (·.2)
  keyTop := (·.1)
  sumTop := bitGroups 260 (by norm_num)
  w := (exists_generator 260).choose
  star := units 260
  starPos := inferInstance
  deep := 20 }
abbrev frame : Frame printed := refit (resize base 13 (2 ^ 13)) (listed 16) (listed 40)
theorem base_ok : (resize base 13 (2 ^ 13)).Ok :=
  have h := PrintedFirst.frame_ok 0 0
  { engine := h.engine, circuits := h.circuits, coins := h.coins, lift := h.lift
    roles c := ⟨subset_univ _, (h.roles c).2.1, fun _ _ _ _ => mem_univ _, (h.roles c).2.2.2⟩
    holders := h.holders, points := ⟨fun _ => rfl, fun _ => rfl⟩, slots := ⟨fun _ => rfl, fun _ => rfl⟩
    sizes := ⟨h.sizes.1, (by norm_num : 64 * 512 ≤ 2 ^ 20)⟩, tags := fun _ => ⟨fun χ i => show Tagged.lowWeight χ i = ∑ g : Fin 256, χ.2 g * Tagged.lowSum g i from rfl,
      fun χ e => show Tagged.topWeight χ e = ∑ g : Fin 24, χ.1 g * bitGroups 260 (by norm_num) g e from rfl⟩ }
theorem roomy : Roomy (resize base 13 (2 ^ 13)) := by
  have c := PrintedFirst.exists_core.choose_spec.2.2
  have h : PrintedFirst.exists_core.choose.holders = 5 := PrintedFirst.core_holders
  exact room base (g := 213) (c := 14) c nonceCircuit_small.choose_spec.2 (kitCircuit_small (k := 384) (.inr (.inl rfl))).choose_spec.2
    (c.2.2.1.1.trans_eq (by decide +kernel)) (c.2.2.2.2.1.1.trans (by rw [h]; decide)) (h.trans_le (by norm_num))
    (by norm_num : 64 * 512 * 23 + 9 * 66 ≤ 2 ^ 20)
    (by norm_num : 64 * (512 * (9 * 29 + 213) + 258 + 3 * 9 + 1536 * 14 + 1280 * (86 + 11) + 678 + 41 + 137) + (2 + 9 * (210 + 1)) ≤ 2 ^ 26)
theorem narrow : Narrow frame :=
  have a := (Fintype.card_fin (2 ^ 13)).trans_le (by norm_num : 2 ^ 13 ≤ 2 ^ 14)
  ⟨has_big, has_odd, has_listed 16 (by norm_num), has_listed 40 (by norm_num), has_wide, rfl, (by norm_num : 9 ≤ 31), (by norm_num : 64 ≤ 128),
    PrintedFirst.core_holders.trans_le (by norm_num), spots roomy _ _,
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (by norm_num : 64 * (512 * 9) ≤ 2 ^ 20)),
    ⟨nonceCircuit_small.choose_spec.2.1.trans_le (by norm_num), (kitCircuit_small (k := 384) (.inr (.inl rfl))).choose_spec.2.1.trans_le (by norm_num)⟩,
    ⟨a, a⟩, ⟨(by norm_num : 13 ≤ 16), le_rfl, le_rfl⟩, (Fintype.card_fin 1).trans_le (by norm_num), inferInstanceAs (IsEmpty Empty), rfl⟩
theorem sized (C C') : (frame.setting C C').Sized 260 ∧ ∀ b, residues ((frame.setting C C').more b).Λ = 2 ^ 260 :=
  ⟨⟨residues_galoisField 2 260, ⟨(), ⟨rfl, residues_galoisField Common.q 11⟩, fun _ => rfl⟩, rfl, card_bits 512 _, card_bits 256 _⟩,
    fun b => by cases b; exacts [listed_residues 16, listed_residues 40]⟩
theorem rings_ok : Wire.First.Ok frame.rings (fun _ => univ) (bits 252) := by
  have big := large_field 2 260 (Nat.pow_le_pow_right two_pos (by norm_num))
  have up (d : ZMod 2) : (d.val : Witness.Big) = algebraMap _ _ d := by rw [← map_natCast (algebraMap (ZMod 2) Witness.Big), ZMod.natCast_zmod_val]
  have wide : 1 / (Fintype.card Witness.Big : ℝ) ≤ bits 252 := one_div_le ((Witness.pow_le (by norm_num)).trans_eq (card_field 2 260).symm)
  have tags := regroup_tags (R := frame.rings) big (large_field Common.q 11 (by norm_num))
    (a := bitGroups 260 (by norm_num)) (b := Tagged.lowSum) ⟨fun d d' ne => (bitGroups_parts 260 (by norm_num) d d' ne).imp fun g h => by
      simpa only [← up] using h, Tagged.lowSum_parts⟩
  exact {
    panels := fun _ => ⟨subset_univ _, (by decide : 2 * 4 + 1 ≤ #(univ : Finset (Fin 9)))⟩
    slots := fun
      | .top | .pass => base.K.isSlot | .low => base.F.isSlot
      | .mask => ((PrintedFirst.counted prime (by norm_num)).map (algebraMap _ (GaloisField prime 6))).slots.slot
    split := (Witness.rings_ok 0 0).split
    back := ⟨fun d => by rw [show frame.rings.upTop d = algebraMap _ Witness.Big d from up d]; exact first_up 2 260 d, first_up Common.q 11, first_up prime 6⟩
    fields := ⟨Field.toIsField (GaloisField prime 6), Field.toIsField Witness.Big⟩
    large := fun
      | .top | .pass => wide
      | .low => one_div_le (le_of_le_of_eq (by norm_num) (card_field Common.q 11).symm)
      | .mask => one_div_le (le_of_le_of_eq (by norm_num) (card_field prime 6).symm)
    top := tags.1
    low := tags.2 }
theorem free (d : Fin 9 → Fq) (h : ∑ t, basisQ (t.castLE (by decide : 9 ≤ 11)) * algebraMap Fq (GaloisField Common.q 11) (d t) = 0) : d = 0 :=
  (Witness.setting_ok 0 0 (C := ∅) (C' := Tagged.eightOf) (empty_subset _)).free () d h
theorem link : IsField frame.K.Λ ∧ CharP frame.K.Λ 2 ∧ orderOf frame.w = frame.star ∧ ∀ d : Fin frame.sums → Fq, ∑ t, frame.θ t * frame.embQ (d t) = 0 → d = 0 :=
  ⟨Field.toIsField Witness.Big, inferInstanceAs (CharP Witness.Big 2), (exists_generator 260).choose_spec, free⟩
end First
/-- **The first kind on the engine as specified, at the profile 5 of 9 of the specification.** -/
theorem first : PrintedFirst.chains.Serve PrintedFirst.printed ⟨2 ^ 67, 2 ^ 65⟩ ∧ First.frame.tagged ∧ (∀ c, (univ : Finset _) ⊆ First.frame.preparers c) ∧
    Wire.First.Ok First.frame.rings (fun _ => univ) (bits 252) ∧ Supplied First.frame := by
  refine ⟨PrintedFirst.runs.1, rfl, fun _ => Subset.rfl, First.rings_ok, First.narrow, fun read => ?_⟩
  have := First.narrow.plain.1
  obtain ⟨C', hC⟩ : ∃ C' : Finset PrintedFirst.printed.Party, #C' = PrintedFirst.printed.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  obtain ⟨plan, ok⟩ := deployed PrintedFirst.printed_ok (refit_ok (First.listed 16) (First.listed 40) First.base_ok) (roomy_refit _ _ First.roomy)
    ⟨(by norm_num : 1 ≤ 4), (by norm_num : 4 ≤ 9)⟩ First.link (First.sized ∅ ⟨C', hC⟩) (First.sized ∅ ⟨C', hC⟩).1.odd.choose_spec.1.2 read
  obtain ⟨D, a, -, b⟩ := Bytewise.met First.narrow (.refl _) macBits _ ok First.sized (by norm_num : 2 ≤ 2 ^ 10) (by norm_num : 2 * 4 + 1 ≤ 9)
  exact ⟨D, a, b⟩

end MoulinCores.Run.PrintedSupply
