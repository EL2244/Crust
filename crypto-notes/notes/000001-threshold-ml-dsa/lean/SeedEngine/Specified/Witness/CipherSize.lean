import SeedEngine.Specified.Witness.CipherSizeForm
import SeedEngine.Specified.Witness.Size
import SeedEngine.Specified.Proof.CipherSpares

/-! # The price of the cipher by the blocks that are read has an instance at the sizes of the specification

The instance is that of `Witness.Size` in the form with AES among up to 31 holders. It has one program of a link alone, with two sum places and no input, output, private reply or cover, and a toy KEM.
Time shows the strings that a sampler refuses. One seed is hidden, where each figure of `code/calc/variants/seed_engine_costs.py` prices two. A stream has `2¹⁵`
main blocks, far under the totals of the figures, and over half of each cap is room
for the whole table of entries (`Witness.CipherLimits`). No environment of this file admits a set-up. `Witness.CipherBatch` runs a batch. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness
open SeedEngine.Setting (Counts)
open Setup.Setting (Serves Look Wire Hedging Derive reorder hedged unhedged freshOpens freshSimulator wiredBound)
open GyreHelped.Links (Key)
open Streaming Dealing

section Met
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {X : E.Profile} {M z K p m}

/-- **Both claims apply together.** From Algorithm 6 and from a dealer, the bound holds with `2⁻¹²⁰ + 2⁻¹²⁸` for the price, and with `β` for each name. -/
theorem Met.wholeBlocks (h : Met S P X M z K p m) (w : WholeBlocks) (c : PriceAtSize) (T : Serves E S.short P) (I : Intake E) (L : Form S P)
    (N : Probes L.counter) {β γ} (s : L.Spares X N β γ) (o : ℕ) (V : ℝ) :
    (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (q q' : ℕ),
      Counted A K p m → L.Brings {E.plus} N γ A K.names o V → A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q →
      A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q' →
      let A' := (above T X I L.fn A).via (reorder D)
      hedged D A' < goal T X I L.fn (freshOpens D) (freshSimulator D) {E.plus} M A + wiredBound (unhedged D A') q +
        (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + (1 / 2 ^ 120 + 1 / 2 ^ 128) +
        |L.blockTerms T X I (freshOpens D) (freshSimulator D) {E.plus} N A (K.names + o)| + (K.names * β + V)) ∧
    ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop) (d q : ℕ), Counted A K p m → L.Brings {E.plus} N γ A K.names o V →
      A.Calls (fun | .inl (.inl c) => c.deals | _ => false) d → A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) q →
      let A' := above T X I L.fn A
      dealtFresh D A' < goal T X I L.fn Post.opens (dealtSimulator D) {E.plus} M A + dealtTerms D A' d + dealtCost D d q +
        (1 / 2 ^ 120 + 1 / 2 ^ 128) + |L.blockTerms T X I Post.opens (dealtSimulator D) {E.plus} N A (K.names + o)| + (K.names * β + V) := by
  have k := w E Y S P h.setup T X M _ z h.premises h.within I L N β γ s K p m o V
  have := h.price c
  simp only [card_singleton, Nat.cast_one, one_mul] at k
  exact ⟨fun W D A q q' a b d e => (k.1 W D A q q' a b d e).trans_lt (by linarith),
    fun D A d q a b e f => (k.2 D A d q a b e f).trans_lt (by linarith)⟩
end Met

variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [few : Fact (Z.N ≤ 31)]

theorem card_block : Fintype.card Block = 2 ^ 128 :=
  (Fintype.card_fun (α := Fin 16) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)

/-- The bound for a label of another step: `2⁻⁹⁹` for the long one, and zero for the short one. -/
def otherPrice : Bool → ℝ
  | true => 1 / 2 ^ 99
  | false => 0

section Rules
variable (P : Setup.Setting) (enc : Key → Equiv.Perm Block) (F₀ : Key → (b : (aesParts Z pick P).B) → Given Z pick b.1.2)

theorem cost_eq (b) (h : (testedForm Z pick P enc F₀).long b) {c : ℕ} (e : (testedRules Z pick P enc F₀).cap b = c) :
    (testedRules Z pick P enc F₀).cost b = c * (c - 1) / 2 / 2 ^ 128 + 1 / 2 ^ 400 := by
  subst e
  refine (if_pos h).trans ?_
  rw [show Fintype.card (testedForm Z pick P enc F₀).Blk = 2 ^ 128 from card_block]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rfl

set_option exponentiation.threshold 500 in
/-- The rules meet the premises, with `2⁻⁹⁹` for each name. -/
theorem tested_spares (X) : (testedForm Z pick P enc F₀).Spares X (testedRules Z pick P enc F₀) (1 / 2 ^ 99) otherPrice := by
  have plain (n l) (h : ∀ i, ¬ (testedForm Z pick P enc F₀).long ((testedForm Z pick P enc F₀).π.part (n, l) i)) (a a')
      (k : (testedForm Z pick P enc F₀).Alike (testedRules Z pick P enc F₀) (n, l) a a') : a = a' :=
    ((testedForm Z pick P enc F₀).π.join (n, l)).symm.injective (funext fun i => (dif_neg (h i)).mp (k i))
  refine ⟨?_, fun x y _ n u a a' k => ?_, ?_, fun n r U => ?_, ?_⟩
  · rintro ⟨⟨⟨n, u | y⟩, i⟩, h⟩
    exacts [seedRule_capped Z pick Proof.spareBlocks i, mainRule_capped]
  · cases u with
    | seed r U =>
      have e (w) := seedRule_reads Z pick Proof.spareBlocks w (a := a.2) (a' := a'.2) fun i => (dif_pos trivial).mp (k i)
      exact ⟨Subsingleton.elim (α := Fin 0 → _) .., fun w => ⟨(e w).1, congrArg Sum.inl (e w).2⟩⟩
    | _ =>
      obtain rfl := plain n _ (fun _ => id) a a' k
      exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rintro n ⟨a, _ | _⟩ b b' - <;> exact Subsingleton.elim (α := Fin 0 → _) ..
  · refine (Fin.sum_univ_three _).trans_le ?_
    refine (add_le_add (add_le_add (cost_eq Z pick P enc F₀ ((n, .inl (.seed r U)), 0) trivial (c := 11512) rfl).le
      (cost_eq Z pick P enc F₀ ((n, .inl (.seed r U)), 1) trivial (c := 20712) rfl).le)
      (cost_eq Z pick P enc F₀ ((n, .inl (.seed r U)), 2) trivial (c := 11812) rfl).le).trans ?_
    norm_num
  · rintro n U (_ | _)
    · exact (Fin.sum_univ_one _).trans_le (if_neg id).le
    · refine (Fin.sum_univ_one _).trans_le ?_
      refine (cost_eq Z pick P enc F₀ ((n, .inr (.inl U, true)), 0) trivial (c := 2 ^ 15) rfl).trans_le ?_
      norm_num [otherPrice]
end Rules

theorem lead_pos {M b n : ℕ} (x : Fin (n + 1) → Fin (2 ^ b)) : 0 < lead M x ↔ M ≤ (x 0).val := by
  rw [lead, List.ofFn_succ, List.takeWhile_cons]
  split_ifs with h <;> simpa using h

/-- A residue modulo `q` among the sources. -/
def residue : (seedCode Z).ι := .inr (.inl (.inl ⟨⟨0, (Nat.succ_pos _).trans_le Z.many⟩, ⟨true, (0 : Fin 9)⟩, ()⟩))

/-- Time shows two streams of a seed unlike. -/
theorem tested_varies (P r U) : ∃ t t', (aesTested Z pick).shown P (.seed r U) t ≠ (aesTested Z pick).shown P (.seed r U) t' := by
  let x := cutAt (seedCode Z) ((Equiv.uniqueProd _ ((idle Z).Pages Page)).trans (allBits blockCount 4)) (places Z pick)
  have one (v : (seedCode Z).Strings) : 0 ∈ (tested Z pick).refused (x.symm (v, fun _ => 0)) (residue Z) ↔ q ≤ (v (residue Z) 0).val := by
    have e : (tested Z pick).refused (x.symm (v, fun _ => 0)) (residue Z) = leading (refusedAt q ((x (x.symm (v, fun _ => 0))).1 (residue Z))) := rfl
    rw [e, x.apply_symm_apply, leading_refusedAt, mem_filter]
    exact (and_iff_right (mem_univ _)).trans (lead_pos _)
  refine ⟨x.symm (fun _ _ => 0, fun _ => 0), x.symm (fun _ _ => ⟨_, Nat.sub_lt (Nat.two_pow_pos _) one_pos⟩, fun _ => 0), fun e => ?_⟩
  have a := (one fun _ _ => ⟨_, Nat.sub_lt (Nat.two_pow_pos _) one_pos⟩).2 (by decide : q ≤ 2 ^ 23 - 1)
  have b := congrFun (Sum.inl.inj e) (residue Z)
  exact absurd ((one fun _ _ => 0).1 ((congrArg (0 ∈ ·) b).mpr a)) (by decide : ¬ q ≤ 0)

/-- On one stream of sources the rule asks for a spare block, and on another for the main blocks alone. -/
theorem spare_asked : ∃ t t', (∃ j ∈ (seedRule Z pick 0).asked t, j ∉ firstBlocks (2 ^ 15)) ∧
    (seedRule Z pick 0).asked t' = firstBlocks (mainBlocks 0) := by
  let w := strung Z pick 0
  refine ⟨w.cut.symm (fun _ _ => ⟨_, Nat.sub_lt (Nat.two_pow_pos _) one_pos⟩, fun _ => 0), w.cut.symm (fun _ _ => 0, fun _ => 0),
    ⟨w.place ⟨residue Z, rfl⟩ (1 : Fin 33), (w.mem_asked_iff _).2 (.inr ⟨_, _, rfl, fun r _ => ?_⟩), ?_⟩,
    Subset.antisymm (fun j hj => ?_) (w.main_subset _)⟩
  · rw [w.cut.apply_symm_apply]
    exact (by decide : 1 * q ≤ 2 ^ 23 - 1)
  · obtain ⟨y, e⟩ := position_spare (seedCode Z).kind (home Z) (front Z pick) (M := 2 ^ 15 * 4) (fun k => (fit Z pick k).trans (by norm_num))
      (residue Z) (1 : Fin 33) ⟨0, bits_pos _⟩ one_ne_zero
    obtain ⟨z, e'⟩ := blockPlace_inr y
    exact fun h => spare_notMem _ z ((congrArg (· ∈ firstBlocks (2 ^ 15)) ((congrArg (fun w => (blockPlace w).1) e).trans e')).mp h)
  · rcases (w.mem_asked_iff _).1 hj with h | ⟨i, s, rfl, h⟩
    · exact h
    · rcases eq_or_ne s 0 with rfl | ne
      · exact w.first i
      · have := h 0 (Fin.pos_iff_ne_zero.2 ne)
        rw [w.cut.apply_symm_apply, Nat.one_mul] at this
        exact absurd (Nat.le_zero.1 this) (NeZero.ne _)

/-- **In the form with AES the premises on blocks hold with all others,** among up to 31 holders. A stream has 6,324,224 blocks of 128 bits. The caps for sources,
masks and blinds are 11,512, 20,712 and 11,812 blocks, and a name costs at most `2⁻⁹⁹`. Time shows two streams of a seed unlike, and a spare block is
asked for on one stream and not on another. A seed has one long label of another step, with no name in it and no spare block in its rule, so the uses `release`, `runmask` and `runblind` are no instance. -/
theorem tested_met (n h₁ h₂ h₃ enc F₀) :
    let S := aesTested Z pick
    let L := testedForm Z pick (setUp S n h₁ h₂ h₃) enc F₀
    let N := testedRules Z pick (setUp S n h₁ h₂ h₃) enc F₀
    Met S (setUp S n h₁ h₂ h₃) (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120) ∧ Ready S n h₁ h₂ h₃ ∧ Shaped Z pick ∧
      L.Spares (profile Z pick) N (1 / 2 ^ 99) otherPrice ∧ L.blocks = 6324224 ∧ Fintype.card L.Blk = 2 ^ 128 ∧
      (∀ x r U, L.π.count (x, .inl (.seed r U)) = 3 ∧ ∀ i : Fin 3, ∃ h : L.long (L.π.part (x, .inl (.seed r U)) i),
        N.probe ⟨_, h⟩ = seedRule Z pick i ∧ N.cap (L.π.part (x, .inl (.seed r U)) i) = ![11512, 20712, 11812] i) ∧
      (∀ P r U, ∃ t t', S.shown P (.seed r U) t ≠ S.shown P (.seed r U) t') ∧
      ∃ t t', (∃ j ∈ (seedRule Z pick 0).asked t, j ∉ firstBlocks (2 ^ 15)) ∧ (seedRule Z pick 0).asked t' = firstBlocks (mainBlocks 0) := by
  obtain ⟨a, b⟩ := ready (aesTested Z pick) n h₁ h₂ h₃ (.refl _)
  refine ⟨met Z pick _ (tested_reads Z pick _) (tested_timed Z pick _) (fun _ => Nat.zero_le _) a, b, shaped Z pick, tested_spares .., rfl,
    card_block, fun _ _ _ => ⟨rfl, fun i => ⟨trivial, rfl, ?_⟩⟩, tested_varies Z pick, spare_asked Z pick⟩
  fin_cases i <;> rfl

/-- **The two prices in this instance.** Under one hidden seed `2⁶⁴` names cost at most `2⁻³⁵`. The price `squares` for a start of each of 13 honest holders on each of
these names passes `2⁻¹⁵`. The terms of solvers stand beside both. By hand, a search for a key at the work of these solvers gives about `2⁻²⁵` at `2¹²⁰` reads. -/
theorem tested_prices (P : Setup.Setting) (enc F₀) : (caps.names : ℝ) * (1 / 2 ^ 99) ≤ 1 / 2 ^ 35 ∧
    1 / 2 ^ 15 < (testedForm Z pick P enc F₀).squares {(G Z).plus} (13 * caps.names) := by
  refine ⟨by norm_num [caps], ?_⟩
  change _ < ((#{(G Z).plus} : ℕ) : ℝ) * ((3 : ℕ) * (13 * 2 ^ 64 : ℕ)) * ((blockCount : ℕ) * ((blockCount : ℕ) - 1) / 2 / (Fintype.card Block : ℕ))
  rw [card_singleton, card_block, show blockCount = 6324224 from rfl]
  norm_num

section Reader
variable {P : Setup.Setting} (enc : Key → Equiv.Perm Block) (F₀ : Key → (b : (aesParts Z pick P).B) → Given Z pick b.1.2)
  {B : Type} {RB : B → Type} (i : (G Z).H) (j : Fin blockCount)

/-- An environment that reads the long stream of another step under the seed of `C⁺` twice, and tests its block `j`. -/
def blockReader : Joint (aesTested Z pick) P B RB Prop :=
  .ask (.inr (.stream i (.inl (G Z).plus) true)) fun r => .ask (.inr (.stream i (.inl (G Z).plus) true)) fun _ =>
    .ret (Option.map (fun a : (aesTested Z pick).long.Out true => a.2 0 j) r = some fun _ => 0)

/-- **An environment that tests a main block meets the counts,** with one label of another step for its two reads. -/
theorem blockReader_brings (h : j ∈ firstBlocks (2 ^ 15)) : (testedForm Z pick P enc F₀).Brings {(G Z).plus} (testedRules Z pick P enc F₀) otherPrice
    (blockReader (RB := RB) Z pick i j) 0 1 (1 / 2 ^ 99) := by
  refine ⟨fun _ _ => le_rfl, fun U hU => ?_, ?_, fun _ => ⟨fun _ _ _ => rfl, fun _ => trivial⟩⟩
  · obtain rfl := mem_singleton.1 hU
    constructor <;> rintro (_ | _) (_ | _) <;> simp [SeedEngine.Setting.Few, Sums, Top.under, otherPrice]
  · rintro (_ | r) (_ | r') k
    iterate 3 exact k.elim
    obtain ⟨-, n, κ, k⟩ := k
    have e : r'.2 0 j = r.2 0 j := (dif_pos trivial).mp (k (0 : Fin 1)) j ((asked_mainRule _).symm ▸ h)
    simp only [Option.map_some, e]

/-- **One that tests a spare block does not,** since the rule for this stream does not ask for it. The specified reading of residues needs such blocks. -/
theorem blockReader_fails (h : j ∉ firstBlocks (2 ^ 15)) :
    ¬ Heeds ((testedForm Z pick P enc F₀).Unread (testedRules Z pick P enc F₀)) (blockReader (RB := RB) Z pick i j) := by
  intro k
  obtain ⟨v, a, b⟩ : ∃ v : Fin blockCount → Block, (v j = fun _ => 1) ∧ ∀ y, y ≠ j → v y = fun _ => 0 :=
    ⟨fun y => if y = j then fun _ => 1 else fun _ => 0, if_pos rfl, fun _ e => if_neg e⟩
  have e := k.1 (some (finZeroElim, fun _ _ _ => 0)) (some (finZeroElim, fun _ => v))
    ⟨rfl, Classical.arbitrary _, finZeroElim, fun x => (dif_pos trivial).mpr fun y hy =>
      b y fun e => h (e ▸ (congrArg (y ∈ ·) (asked_mainRule _)).mp hy)⟩
  have f := Prog.ret.inj (congrFun (eq_of_heq (Prog.ask.inj e).2) none)
  exact absurd (congrFun (a.symm.trans (Option.some.inj (f.mp rfl))) 0) (by decide)
end Reader

/-- **If time shows all strings that do not fit, the rules do not serve.** Two lists of streams agree on all blocks that the rules ask for, and the map of the `blocked`
instance, which also marks spare strings that no sampler tests, tells them apart. -/
theorem all_marks_fail : ∃ a a' : Fin 3 → Fin blockCount → Block, (∀ k, ∀ j ∈ (seedRule Z pick k).asked (a k), a' k j = a k j) ∧
    ∀ w, (blocked Z pick).refused (w, a) ≠ (blocked Z pick).refused (w, a') := by
  let f : (Fin blockCount × Fin 4) × Fin 32 → Fin 2 := fun x => if x.1.1 ∈ firstBlocks (2 ^ 15) then 0 else 1
  have cut (k g i s) : (((strung Z pick k).cut (streamBits.symm g)).1 i s).val =
      ∑ β, (g (homePlaces Z pick k ⟨i, s, β⟩)).val * 2 ^ β.val := by
    rw [← finFunctionFinEquiv_apply]
    exact congrArg (fun g => (finFunctionFinEquiv fun β => g (homePlaces Z pick k ⟨i, s, β⟩)).val) (streamBits.apply_symm_apply g)
  have zero (k i s) : (((strung Z pick k).cut (streamBits.symm fun _ => 0)).1 i s).val = 0 := (cut ..).trans (by simp)
  refine ⟨fun _ => streamBits.symm fun _ => 0, fun _ => streamBits.symm f, fun k j hj => ?_, fun w e => ?_⟩
  · have m : j ∈ (strung Z pick k).main := by
      rcases ((strung Z pick k).mem_asked_iff _).1 hj with h | ⟨i, s, rfl, h⟩
      · exact h
      · rcases eq_or_ne s 0 with rfl | ne
        · exact (strung Z pick k).first i
        · have := h 0 (Fin.pos_iff_ne_zero.2 ne)
          rw [zero, Nat.one_mul] at this
          exact absurd (Nat.le_zero.1 this) (NeZero.ne _)
    obtain ⟨y, -, e⟩ := mem_image.1 m
    have m' : j ∈ firstBlocks (2 ^ 15) := mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, y.2⟩, e⟩
    have k (g) : streamBits.symm g j = (cells 4).symm fun c γ => g ((j, c), γ) := rfl
    refine (k _).trans (.trans ?_ (k _).symm)
    simp only [f, if_pos m']
  · have one (β : Fin 23) : f (homePlaces Z pick 0 ⟨⟨residue Z, rfl⟩, (1 : Fin 33), β⟩) = 1 := by
      obtain ⟨y, e⟩ := position_spare (seedCode Z).kind (home Z) (front Z pick) (M := 2 ^ 15 * 4)
        (fun k => (fit Z pick k).trans (by norm_num)) (residue Z) (1 : Fin 33) β one_ne_zero
      obtain ⟨z, e'⟩ := blockPlace_inr y
      exact if_neg fun h => spare_notMem _ z ((congrArg (· ∈ firstBlocks (2 ^ 15)) ((congrArg (fun w => (blockPlace w).1) e).trans e')).mp h)
    have ones (g : Fin 23 → Fin 2) (h : ∀ β, g β = 1) : q ≤ ∑ β, (g β).val * 2 ^ β.val := by
      simp only [h]
      decide
    have a : q ≤ (((strung Z pick 0).cut (streamBits.symm f)).1 ⟨residue Z, rfl⟩ (1 : Fin 33)).val :=
      (ones _ one).trans_eq (cut 0 f ⟨residue Z, rfl⟩ (1 : Fin 33)).symm
    have marks (t : Fin 3 → Fin blockCount → Block) : (blocked Z pick).refused (w, t) (residue Z) =
        refusedAt q (((strung Z pick 0).cut (t 0)).1 ⟨residue Z, rfl⟩) := congrArg (refusedAt q) (strings_home Z pick (w, t) (residue Z))
    have c := (marks _).symm.trans ((congrFun e (residue Z)).trans (marks _))
    have at' (x : Fin 33 → Fin (2 ^ 23)) : 1 ∈ refusedAt q x ↔ q ≤ (x 1).val := mem_filter.trans (and_iff_right (mem_univ _))
    have b := (at' _).1 ((congrArg ((1 : Fin 33) ∈ ·) c).mpr ((at' _).2 a))
    exact absurd (b.trans_eq (zero 0 ⟨residue Z, rfl⟩ (1 : Fin 33))) (by decide : ¬ q ≤ 0)

/-- **The instance among 25 holders,** of whom twelve are corrupt, with both moduli in use. -/
theorem tested_among25 (n h₁ h₂ h₃ enc F₀) :
    let pick (j : Fin among25.N) : Bool := j.val % 2 = 0
    let P := setUp (aesTested among25 pick) n h₁ h₂ h₃
    card (G among25).corrupt = 12 ∧ (∀ m, .odd m ∈ (profile among25 pick).used) ∧
    Met (aesTested among25 pick) P (profile among25 pick) (matching among25 pick) sizes caps (2 ^ 126) (2 ^ 120) ∧
    (testedForm among25 pick P enc F₀).Spares (profile among25 pick) (testedRules among25 pick P enc F₀) (1 / 2 ^ 99) otherPrice := by
  refine ⟨by decide, fun m => (used_iff _ _ _ _ m).2 ?_, (tested_met _ _ n h₁ h₂ h₃ enc F₀).1, tested_spares ..⟩
  cases m
  exacts [⟨⟨1, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, rfl⟩]

end SeedEngine.Specified.Witness.Size
