import ExactSeeds.Witness.Batch
import ExactSeeds.Witness.LinesFill
import ExactSeeds.Proof.LinesHidden
import ExactSeeds.Proof.LinesSlot
/-! # Controls for one batch: names that would show, and ties and bounds that are needed -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Common ExactSeeds.Lines ExactSeeds.Batch ExactSeeds.Proof
open Finset hiding fold
open ExactSeeds.Proof.Batch
open scoped BigOperators

/-! ## Two lines that share two hidden numbers -/

/-- A line on two hidden numbers and the known number 700. Its neighbour has the residue `x₁ - x₂`. -/
def shared (x : Fp × Fp) : ℕ := x.1.val + x.2.val + 700
theorem neighbour_val (x : Fp × Fp) : ((x.1 - x.2).val + x.2.val) % 1021 = x.1.val := by rw [← ZMod.val_add, sub_add_cancel]

/-- The residues of the two lines are uniform and independent. So values that read the residue of the first line alone, such as
its top four digits, leave the neighbour uniform. -/
theorem sharedResidues : (unif (Fp × Fp)).map (fun x => ((shared x : Fp), x.1 - x.2)) = unif (Fp × Fp) := by
  let φ : Fp × Fp →+ Fp × Fp :=
    { toFun x := (x.1 + x.2, x.1 - x.2), map_zero' := by simp
      map_add' x y := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add]; ring) }
  have half : (511 : Fp) + 511 = 1 := by decide
  have hφ : Function.Surjective φ := fun y => ⟨(511 * (y.1 + y.2), 511 * (y.1 - y.2)), Prod.ext
    (by show 511 * (y.1 + y.2) + 511 * (y.1 - y.2) = y.1; linear_combination y.1 * half)
    (by show 511 * (y.1 + y.2) - 511 * (y.1 - y.2) = y.2; linear_combination y.2 * half)⟩
  refine .trans (congrArg (PMF.map · _) (funext fun x => ?_)) (unif_map_surjective φ hφ (700, 0))
  exact Prod.ext (by show ((shared x : ℕ) : Fp) = 700 + (x.1 + x.2); simp [shared, add_comm]) (zero_add _).symm

/-- Control: the first line is dropped, and all its ten digits open. If they show 3 while the neighbour shows the top 1, the
digit of the neighbour is not uniform, since it cannot be odd. -/
theorem droppedDigitMovesNeighbour :
    (given (unif (Fp × Fp)) fun x => fold 10 3 (shared x) % 2 ^ 10 = 3 ∧ Lines.shown 6 ((x.1 - x.2).val + 3) = some 1).map
      (fun x => ((x.1 - x.2).val + 3) % 2 ^ 6) ≠ (unif (Fin (2 ^ 6))).map Fin.val := fun h => by
  have m : 1 ∈ ((unif (Fin (2 ^ 6))).map Fin.val).support := (PMF.mem_support_map_iff _ _ _).2 ⟨1, by simp, rfl⟩
  obtain ⟨x, ⟨h₁, h₂⟩, e⟩ := passes_of_mem ((703, 642) : Fp × Fp) (by decide +kernel) (h ▸ m)
  have := neighbour_val x
  have := ZMod.val_lt x.1; have := ZMod.val_lt x.2; have := ZMod.val_lt (x.1 - x.2)
  have sum : shared x = 2045 := by
    have : 700 ≤ shared x ∧ shared x < 2741 := by unfold shared; omega
    rw [fold] at h₁
    rcases (by omega : shared x / 2 ^ 10 = 0 ∨ shared x / 2 ^ 10 = 1 ∨ shared x / 2 ^ 10 = 2) with c | c | c <;>
      rw [c] at h₁ <;> omega
  rw [Lines.shown] at h₂
  split_ifs at h₂
  have : (x.1 - x.2).val = 62 := by
    have := Option.some.inj h₂
    omega
  unfold shared at sum
  omega

/-- Control: the fold of the first line shows with its name. If it is 1027, the second name of the residue 3, the mask on the
neighbouring line is not uniform, since it cannot be 2. -/
theorem foldNameMovesNeighbour :
    (given (unif (Fp × Fp)) fun x => fold 10 3 (shared x) = 1027).map (fun x => x.1 - x.2) ≠ unif Fp := fun h => by
  have m : (2 : Fp) ∈ (unif Fp).support := by simp
  rw [← h] at m
  obtain ⟨x, h₁, e⟩ := passes_of_mem ((703, 642) : Fp × Fp) (by decide +kernel) m
  have := neighbour_val x
  have := ZMod.val_lt x.1; have := ZMod.val_lt x.2
  have two : (x.1 - x.2).val = 2 := by rw [e]; rfl
  simp only [fold, shared] at h₁
  omega

/-! ## Names inside a batch -/

/-- A request for one kept part and nothing else. -/
def onePart : BatchReq 3 := ⟨∅, none, 1, 0, 0, []⟩
/-- A run for this request, with `n` nonce lines and `d` digit lines for each use. All lines of a family have one residue and one
integer. -/
def plainRun (n d : ℕ) (y : Fq) (Y : ℕ) (s : Fp) (S : ℕ) (ζ : Fp) (Z : ℕ) : Run (onCodes 3 1 2 (fun _ => n) fun _ _ => d) :=
  ⟨⟨0, 0, onePart, 0, fun _ _ => none, fun _ _ _ => 0⟩, ⟨fun _ => y, 0, fun _ _ => s, fun _ _ _ => ζ, 0, 0⟩,
    Numbers.entries ⟨fun _ => Y, 0, fun _ _ => S, fun _ _ _ => Z⟩⟩
theorem plainRun_true {n d : ℕ} {y : Fq} {Y : ℕ} {s : Fp} {S : ℕ} {ζ : Fp} {Z : ℕ} (hS : S / 2 ^ 10 ≤ 19 ∧ (S : Fp) = s)
    (hZ : (Z + 1024) / 2 ^ 10 ≤ 19 ∧ (Z : Fp) = -ζ - 514) {F : Family} (hY : F = .nonce → Y / 2 ^ 23 ≤ 126 ∧ (Y : Fq) = y) :
    (plainRun n d y Y s S ζ Z).True F := by
  cases F with
  | nonce => exact fun _ _ => hY rfl
  | round => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | digit => exact fun _ _ _ => hS
  | mask =>
    intro P i hi j _
    cases P
    exacts [absurd hi (Nat.not_lt_zero _), hZ, absurd hi (Nat.not_lt_zero _)]

/-- Control: two runs on the same residues have true ties and drop a digit line, but its ten digits differ. So the digits of a
dropped line must not open. -/
theorem droppedDigitsDiffer : let x := plainRun 0 1 0 0 20 1041 (-514) 0; let x' := plainRun 0 1 0 0 20 7167 (-514) 0
    x.toStart = x'.toStart ∧ x.ξ = x'.ξ ∧ (∀ F, x.True F ∧ x'.True F) ∧
      ∀ u, x.shown u 0 = none ∧ x'.shown u 0 = none ∧ x.ten u 0 ≠ x'.ten u 0 :=
  ⟨rfl, rfl, fun _ => ⟨plainRun_true (by decide) (by decide) fun _ => by decide, plainRun_true (by decide) (by decide) fun _ => by decide⟩,
    fun _ => ⟨(if_pos Nat.one_pos).trans (if_pos (show fold 10 3 1041 % 2 ^ 10 / 64 = 0 by decide)),
      (if_pos Nat.one_pos).trans (if_pos (show fold 10 3 7167 % 2 ^ 10 / 64 = 0 by decide)),
      show fold 10 3 1041 % 2 ^ 10 ≠ fold 10 3 7167 % 2 ^ 10 by decide⟩⟩

theorem number_plain (ζ : Fp) (Z j : ℕ) : (plainRun 0 0 0 0 0 0 ζ Z).number .kept 0 j = fold 10 3 (Z + 512) := by
  have pay : (plainRun 0 0 0 0 0 0 ζ Z).pay .kept 0 = 0 := funext fun t => by simp [Run.pay, Run.part, lineAt, pick]
  have got (T : Sorter.Layout) (φ : Sorter.Row) : T.got φ 0 j = 0 := funext fun i => by
    simp [Sorter.Layout.got, Sorter.Layout.fetch]
  have zero : payNumber 0 = 512 := by decide +kernel
  unfold Run.number
  simp only [pay, got, zero]
  rfl

/-- Control: two runs on the same residues have true ties, but the number of a slot and its vector of bits differ. So a
batch must read no wire of a slot, and the claim on names does not cover them. -/
theorem numbersDiffer : let x := plainRun 0 0 0 0 0 0 (-22) 529; let x' := plainRun 0 0 0 0 0 0 (-22) 6655
    x.toStart = x'.toStart ∧ x.ξ = x'.ξ ∧ (∀ F, x.True F ∧ x'.True F) ∧
      x.number .kept 0 0 = 23 ∧ x'.number .kept 0 0 = 1044 ∧ (x.slot .kept 0 0).B ≠ (x'.slot .kept 0 0).B := by
  have a : (plainRun 0 0 0 0 0 0 (-22) 529).number .kept 0 0 = 23 := (number_plain ..).trans (by decide)
  have b : (plainRun 0 0 0 0 0 0 (-22) 6655).number .kept 0 0 = 1044 := (number_plain ..).trans (by decide)
  refine ⟨rfl, rfl, fun _ => ⟨plainRun_true (by decide) (by decide) fun _ => by decide,
    plainRun_true (by decide) (by decide) fun _ => by decide⟩, a, b, fun h => ?_⟩
  have := congrFun h 23
  simp only [Run.slot, a, b] at this
  revert this
  decide +kernel

/-- Control: two true entries round one far value, and the sides in their payloads differ. So payloads read the name. -/
theorem payloadsDiffer : let c := rounded 2
    c.Tie (16384 : ℕ) 16384 ∧ c.Tie (16384 + 3 * q : ℕ) 16384 ∧
      (c.run (16384 : ℕ)).pay (c.run (16384 : ℕ)).z 10 ≠ (c.run (16384 + 3 * q : ℕ)).pay (c.run (16384 + 3 * q : ℕ)).z 10 :=
  ⟨show 16384 / 2 ^ 23 < 2 ^ 2 ∧ ((16384 : ℕ) : Fq) = 16384 by decide +kernel,
    show (16384 + 3 * q) / 2 ^ 23 < 2 ^ 2 ∧ ((16384 + 3 * q : ℕ) : Fq) = 16384 by decide +kernel, by decide +kernel⟩

/-! ## Ties and bounds -/

theorem top_plain {n : ℕ} (d : ℕ) (y : Fq) (Y : ℕ) (s : Fp) (S : ℕ) (ζ : Fp) (Z : ℕ) {l : ℕ} (h : l < n) :
    (plainRun n d y Y s S ζ Z).top l = (folded.run Y).1 := if_pos h
/-- The program with lines for one kept part. -/
abbrev forOnePart : Program 3 := onCodes 3 1 2 (fun _ => 768) fun _ _ => 17
/-- If all nonce lines hold `Y` with an open top other than 0, the part gives output, and its first place has this wire and value. -/
theorem broken (y : Fq) (Y : ℕ) (h : (folded.run Y).1 ≠ 0) : let x := plainRun 768 17 y Y 100 100 (-514) 0
    (∀ F ≠ .nonce, x.True F) ∧ x.opened.Gives forOnePart x.b x.r .kept 0 ∧
      x.part x.wire .kept 0 0 = y + (8191 : ℕ) - 2 ^ 20 * (folded.run Y).1 - 524288 + 1 ∧
      x.kept 0 ⟨0, by decide⟩ = num 20 (folded.run Y).2 - 524288 + 1 := by
  intro x
  have top : ∀ l < 768, x.top l ≠ 0 := fun l hl => (top_plain _ _ _ _ _ _ _ hl).symm ▸ h
  have line : lineAt forOnePart x.r x.top .kept 0 0 = some 0 :=
    (if_pos ⟨Nat.one_pos, by decide⟩).trans (pick_all (n := 768) (t := 0) top (by decide))
  refine ⟨fun F hF => plainRun_true (by decide) (by decide) fun e => absurd e hF,
    ⟨fills_first Nat.one_pos (fun _ => show 768 * 0 + 32 * 24 ≤ 768 by decide) (fun _ => show 17 ≤ 17 from le_rfl) top fun u l hl => ?_, nofun⟩, ?_, ?_⟩
  · refine ((if_pos hl).trans (if_neg (show ¬ fold 10 3 100 % 2 ^ 10 / 64 = 0 by decide))).trans_ne (Option.some_ne_none _)
  · refine (congrArg (Option.elim · 0 x.wire) line).trans (show x.wire 0 = _ from ?_)
    rw [Run.wire, top_plain _ _ _ _ _ _ _ (by decide)]
    rfl
  · have e : x.part x.value .kept 0 0 = x.value 0 := by rw [Run.part, line, Option.elim_some]
    have e' : x.value 0 = num 20 (folded.run Y).2 - 524288 + 1 := rfl
    unfold Run.kept
    exact e.trans e'

/-- Control: with a false tie on the nonce lines and all other ties true, a kept part gives output, but its wire does not hold
the value of its digits. -/
theorem falseTieBreaksWires : ∃ x : Run forOnePart, (∀ F ≠ .nonce, x.True F) ∧
    x.opened.Gives forOnePart x.b x.r .kept 0 ∧ x.part x.wire .kept 0 0 ≠ x.kept 0 ⟨0, by decide⟩ := by
  obtain ⟨a, b, c, d⟩ := broken 0 1048576 (by decide +kernel)
  exact ⟨_, a, b, by rw [c, d]; decide +kernel⟩

/-- Control: with true residues on the nonce lines but `Q = 128`, a kept part gives output, and its wire does not hold the value
of its digits. -/
theorem wideLineBreaksWires : ∃ x : Run forOnePart, (∀ F ≠ .nonce, x.True F) ∧
    (∀ l, ∃ T : ℕ, x.T.nonce l = T ∧ (T : Fq) = x.ξ.nonce l ∧ T / 2 ^ 23 = 128) ∧
    x.opened.Gives forOnePart x.b x.r .kept 0 ∧ x.part x.wire .kept 0 0 ≠ x.kept 0 ⟨0, by decide⟩ := by
  obtain ⟨a, b, c, d⟩ := broken 2097024 1074790400 (by decide +kernel)
  exact ⟨_, a, fun _ => ⟨1074790400, rfl, show ((1074790400 : ℕ) : Fq) = 2097024 by decide +kernel, by decide⟩, b,
    by rw [c, d]; decide +kernel⟩

/-- Control: at `Q = 127` two entries with one true residue open different tops, so what opens reads the name. -/
theorem wideLineShowsName : let x := plainRun 1 0 1040385 1040385 0 0 (-514) 0
    let x' := plainRun 1 0 1040385 1073733761 0 0 (-514) 0
    x.toStart = x'.toStart ∧ x.ξ = x'.ξ ∧ (∀ F, x.True F) ∧ (∀ F ≠ .nonce, x'.True F) ∧
      ((1073733761 : ℕ) : Fq) = 1040385 ∧ 1073733761 / 2 ^ 23 = 127 ∧ x.opened.top 0 ≠ x'.opened.top 0 :=
  ⟨rfl, rfl, fun _ => plainRun_true (by decide) (by decide) fun _ => by decide +kernel,
    fun _ hF => plainRun_true (by decide) (by decide) fun e => absurd e hF, by decide +kernel, by decide,
    show (folded.run (1040385 : ℕ)).1 ≠ (folded.run (1073733761 : ℕ)).1 by decide +kernel⟩
end ExactSeeds.Witness
