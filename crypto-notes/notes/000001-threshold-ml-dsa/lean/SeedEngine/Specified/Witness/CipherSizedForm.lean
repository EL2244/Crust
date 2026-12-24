import SeedEngine.Specified.Witness.CipherSizedCut
import SeedEngine.Specified.Witness.CipherSize
import SeedEngine.Specified.Statement.CipherSized

/-! # The engine as specified at its sizes: the form with AES, read by each program

The label of a seed has a fourth part, which is not long. It gives the entries that the program does not use or that the seed does not serve. All other
entries keep their positions in the three long streams, by the layout of the program. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open Keyed (Parts Counter expanded)
open GyreHelped.Links (Key)

variable (Z : SeedEngine.Witness.Sizes)

/-- The fourth part: bits for the strings of all entries. -/
def Extra := Bits (seedCode Z).kind → Fin 2

/-- Tables of bits for the strings of a code are finite in number. -/
@[reducible] def bitsFin {V : Type} (C : Laned V) : Fintype (Bits C.kind → Fin 2) := inferInstance
instance : Fintype (Extra Z) := bitsFin (seedCode Z)
instance : Nonempty (Extra Z) := ⟨fun _ => 0⟩

/-- Lists of blocks, with the fourth part beside the three streams of a seed. The programs read them as `byProgram` says. -/
@[reducible] def fourth : Long Z where
  reach _ := idle Z
  Plain n := (Fin n → Blocks) × (Fin (n / 3) → Extra Z)
  read _ := Classical.arbitrary _
  refused _ _ := ∅

/-- All bits under the label of a seed. -/
def rawBits : (idle Z).Pages Page × (Fin 3 → Blocks) × (Fin 1 → Extra Z) ≃
    ((Fin 3 × (Fin blockCount × Fin 4) × Fin 32) ⊕ Bits (seedCode Z).kind → Fin 2) :=
  (Equiv.uniqueProd _ _).trans (((allBits blockCount 4).prodCongr (Equiv.funUnique _ _)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm)

variable [few : Fact (Z.N ≤ 31)] (pick : Fin Z.N → Bool) (U : (G Z).Sets)

/-- Served entries stand in the long streams, and all others in the fourth part. -/
def mixedPlaces : Bits (seedCode Z).kind ↪ (Fin 3 × (Fin blockCount × Fin 4) × Fin 32) ⊕ Bits (seedCode Z).kind :=
  ⟨fun x => if Served Z pick U x.1 then .inl (places Z pick x) else .inr x, fun x y h => by
    dsimp only at h
    split_ifs at h
    exacts [(places Z pick).injective (Sum.inl.inj h), Sum.inr.inj h]⟩

/-- The streams. A program reads a seed by its own layout, and time shows the strings that a sampler refuses. -/
@[reducible] def byProgram : Streaming (hashing Z) where
  Key := Key
  Other := Bool
  reach := (fourth Z).reachAt
  Plain := (fourth Z).PlainAt
  plain := (fourth Z).streaming.plain
  plain' := (fourth Z).streaming.plain'
  read P
    | .seed _ U => readAt (seedCode Z) (rawBits Z) (mixedPlaces Z (pickOf Z P) U)
    | u => (fourth Z).streaming.read P u
  seeds := (fourth Z).streaming.seeds
  Shown := Seen Z
  shown P
    | .seed _ U => fun t => .inl fun i => leading (refusedIn (seedCode Z) (rawBits Z) (mixedPlaces Z (pickOf Z P) U) t i)
    | u => (fourth Z).streaming.shown P u

theorem byProgram_reads (X) : (byProgram Z).long.Reads X (1 / 2 ^ 263) 1 := by
  refine ⟨by positivity, fun x y h u => ?_, .inl rfl⟩
  have old := (tested_reads Z (fun _ => true) X).near x y h u
  cases u with
  | seed n U => exact near_any ((readAt_near ..).trans (tallies_cost Z))
  | _ => exact near_any old

theorem byProgram_timed (X) : (byProgram Z).Timed X (1 / 2 ^ 263) 1 := by
  refine ⟨fun x y h u => ?_, .inl rfl⟩
  have old := (tested_timed Z (fun _ => true) X).near x y h u
  cases u with
  | seed n U => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ fun m : (seedCode Z).Marks => .inl fun i => leading (m i)).trans
      ((readAt_timed ..).trans (tallies_cost Z)))
  | _ => exact leak_any old

/-! ## Parts -/

/-- The number of parts of a label, and the name of each. -/
@[reducible] def partCount : (byProgram Z).short.Label → ℕ
  | .inl (.seed ..) => 4
  | _ => 1
@[inherit_doc partCount] def partName : (l : (byProgram Z).short.Label) → Fin (partCount Z l) → Option (Fin 3)
  | .inl (.seed ..) => Fin.cases none some
  | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr _ => fun _ => some 0
/-- The answer at a part, where `A` stands for a long stream under a seed. -/
@[reducible] def PartOf (A : Type) : (byProgram Z).short.Label → Option (Fin 3) → Type
  | .inl (.seed ..), none => Extra Z
  | .inl (.seed ..), some _ | .inr (.inl _, true), _ => A
  | .inr (.inr _, true), _ => Blocks
  | l, _ => (byProgram Z).short.Ans l

instance partOfFin (A : Type) [Fintype A] : (l : (byProgram Z).short.Label) → (o : Option (Fin 3)) → Fintype (PartOf Z A l o)
  | .inl (.seed ..), none => inferInstanceAs (Fintype (Extra Z))
  | .inl (.seed ..), some _ | .inr (.inl _, true), _ => ‹Fintype A›
  | .inr (.inr _, true), _ => inferInstanceAs (Fintype Blocks)
  | .inl (.join ..), _ | .inl (.pad ..), _ | .inl (.verdict ..), _ | .inl (.cover ..), _ | .inr (.inl _, false), _ | .inr (.inr _, false), _ =>
    Keying.fin _ _
instance partOfSome (A : Type) [Nonempty A] : (l : (byProgram Z).short.Label) → (o : Option (Fin 3)) → Nonempty (PartOf Z A l o)
  | .inl (.seed ..), none => inferInstanceAs (Nonempty (Extra Z))
  | .inl (.seed ..), some _ | .inr (.inl _, true), _ => ‹Nonempty A›
  | .inr (.inr _, true), _ => inferInstanceAs (Nonempty Blocks)
  | .inl (.join ..), _ | .inl (.pad ..), _ | .inl (.verdict ..), _ | .inl (.cover ..), _ | .inr (.inl _, false), _ | .inr (.inr _, false), _ =>
    Keying.some _ _

variable (P : Setup.Setting)

/-- The parts of all labels under all names of set-ups. -/
@[reducible] def fourParts : Parts (P.Dg × (byProgram Z).short.Label) fun z => (byProgram Z).short.Ans z.2 where
  B := (P.Dg × (byProgram Z).short.Label) × Option (Fin 3)
  Z b := PartOf Z Blocks b.1.2 b.2
  count z := partCount Z z.2
  part z i := (z, partName Z z.2 i)
  apart := by
    rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain ⟨rfl, k⟩ := Prod.mk.inj h
    refine congrArg _ ?_
    obtain ⟨n, (_ | _ | _ | _ | _) | _⟩ := z
    · exact (by decide : Injective (Fin.cases none some : Fin 4 → Option (Fin 3))) k
    all_goals exact Subsingleton.elim (α := Fin 1) ..
  join
    | (_, .inl (.seed ..)) => ⟨fun v => (finZeroElim, fun k => v k.succ, fun _ => v 0), fun a => Fin.cases (a.2.2 (0 : Fin 1)) a.2.1,
        fun v => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i,
        fun a => Prod.ext (Subsingleton.elim (α := Fin 0 → _) ..)
          (Prod.ext rfl (funext fun i => by exact congrArg a.2.2 (Subsingleton.elim (α := Fin 1) 0 i)))⟩
    | (_, .inr (.inl _, true)) | (_, .inr (.inr _, true)) => ⟨fun v => (finZeroElim, v, finZeroElim), fun a => a.2.1, fun _ => rfl,
        fun _ => Prod.ext (Subsingleton.elim (α := Fin 0 → _) ..) (Prod.ext rfl (Subsingleton.elim (α := Fin 0 → _) ..))⟩
    | (_, .inl (.join ..)) | (_, .inl (.pad ..)) | (_, .inl (.verdict ..)) | (_, .inl (.cover ..)) | (_, .inr (.inl _, false))
    | (_, .inr (.inr _, false)) => Equiv.funUnique (Fin 1) _

/-- The long parts: three under the label of a seed, and the long stream of another step under a seed. -/
def LongPart : (byProgram Z).short.Label → Option (Fin 3) → Prop
  | .inl (.seed ..), some _ | .inr (.inl _, true), _ => True
  | _, _ => False

variable (enc : Key → Equiv.Perm Block)

/-- Counter mode at these parts, and the identity at all others. -/
def widen : (l : (byProgram Z).short.Label) → (o : Option (Fin 3)) → PartOf Z Digest l o → PartOf Z Blocks l o
  | .inl (.seed ..), some _ | .inr (.inl _, true), _ => fun d i => enc (half d) (counters i)
  | .inl (.seed ..), none | .inl (.join ..), _ | .inl (.pad ..), _ | .inl (.verdict ..), _ | .inl (.cover ..), _ | .inr (.inl _, false), _
  | .inr (.inr _, true), _ | .inr (.inr _, false), _ => id
/-- Their streams are lists of blocks. -/
def blocksIn : (l : (byProgram Z).short.Label) → (o : Option (Fin 3)) → LongPart Z l o → Blocks ≃ PartOf Z Blocks l o
  | .inl (.seed ..), some _, _ | .inr (.inl _, true), _, _ => .refl _
  | .inl (.seed ..), none, h | .inl (.join ..), _, h | .inl (.pad ..), _, h | .inl (.verdict ..), _, h | .inl (.cover ..), _, h
  | .inr (.inl _, false), _, h | .inr (.inr _, true), _, h | .inr (.inr _, false), _, h => h.elim

variable (F₀ : Key → (b : (fourParts Z P).B) → PartOf Z Digest b.1.2 b.2)

/-- **The form with AES and a fourth part,** for any cipher and any function on parts. -/
def fourForm : Form (byProgram Z) P where
  π := fourParts Z P
  Y₀ b := PartOf Z Digest b.1.2 b.2
  F₀ := F₀
  gen b := widen Z enc b.1.2 b.2
  long b := LongPart Z b.1.2 b.2
  Blk := Block
  κ := Key
  enc := enc
  counter := ⟨fun _ => blockCount, fun _ => counters, fun l => blocksIn Z _ _ l.2⟩
  parts := 4
  blocks := blockCount
  seeds := by
    rintro ⟨n, (_ | _ | _ | _ | _) | ⟨_ | _, _ | _⟩⟩ i h <;> first | exact ⟨_, rfl⟩ | exact False.elim h
  count := by rintro ⟨n, (_ | _ | _ | _ | _) | _⟩ <;> first | exact le_rfl | exact (by decide : 1 ≤ 4)
  len _ := le_rfl
  plain := by
    rintro ⟨⟨n, (_ | _ | _ | _ | _) | ⟨_ | _, _ | _⟩⟩, _ | i⟩ h <;> first | exact absurd trivial h | exact (PMF.map_id _).trans unif_any
  cipher := by
    have k : (unif Digest).map (fun d i => enc (half d) (counters i)) = (unif Key).map fun k i => enc k (counters i) := by
      rw [← half_even, PMF.map_comp]; rfl
    rintro ⟨⟨⟨n, (_ | _ | _ | _ | _) | ⟨_ | _, _ | _⟩⟩, _ | i⟩, h⟩ <;> first | exact False.elim h | exact k

/-! ## Rules -/

/-- The rule of a program for stream `k` of the seed of `U`: the blocks of served entries, and spare blocks after refusals. -/
def servedRule (k : Fin 3) : Probe (Fin blockCount) Block := (servedStrung Z pick U k).probe fun i => 1 * ((seedCode Z).kind i).m

/-- The rules and the caps. -/
def fourRules : (fourForm Z P enc F₀).Rules where
  probe l := match l.1.1.1.2, l.1.1.2, l.1.2 with
    | .inl (.seed _ U), some k, some Q => servedRule Z (pickOf Z Q) U k
    | _, _, _ => mainRule
  cap l := match l.1.1.2, l.1.2, l.2 with
    | .inl (.seed ..), some k, some _ => servedBlocks (Z.N - Z.f) k + 312
    | _, _, _ => 2 ^ 15
  beyond := 1 / 2 ^ 400

theorem served_refused (k : Fin 3) : ∑ i : {i // home Z i = k ∧ Served Z pick U i},
    (1 - ((1 : ℕ) * (((seedCode Z).kind i).m : ℕ) : ℝ) / 2 ^ ((seedCode Z).kind i).bits) ≤ 28 := by
  let f (a : Lane) : ℝ := 1 - ((1 : ℕ) * (a.m : ℕ) : ℝ) / 2 ^ a.bits
  have pos (a) : 0 ≤ f a := by cases a <;> norm_num [f, Lane.bits, q]
  calc _ = ∑ i ∈ univ.filter fun i => home Z i = k ∧ Served Z pick U i, f ((seedCode Z).kind i) :=
        (sum_subtype _ (fun i => by simp only [mem_filter, mem_univ, true_and]) fun i => f ((seedCode Z).kind i)).symm
    _ ≤ ∑ i ∈ univ.filter (home Z · = k), f ((seedCode Z).kind i) := sum_le_sum_of_subset_of_nonneg
        (fun i h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩) fun i _ _ => pos _
    _ = _ := sum_subtype _ (fun i => by simp only [mem_filter, mem_univ, true_and]) fun i => f ((seedCode Z).kind i)
    _ ≤ 28 := mean_refused Z k

theorem servedRule_capped (k : Fin 3) : (servedRule Z pick U k).Capped (servedBlocks (Z.N - Z.f) k + 312) (1 / 2 ^ 400) := by
  refine (Proof.spareBlocks _ _ _ (fun _ => 1) (fun i : {i // home Z i = k ∧ Served Z pick U i} => ((seedCode Z).kind i).m) _ _
    (servedStrung Z pick U k)).2 (fun i => ?_) _ ?_
  · generalize (seedCode Z).kind i = a
    cases a <;> norm_num [Lane.bits, q]
  · have a : (#(servedStrung Z pick U k).main : ℝ) ≤ servedBlocks (Z.N - Z.f) k := by exact_mod_cast card_main Z pick U k
    have b := served_refused Z pick U k
    push_cast at b ⊢
    linarith

theorem strings_served (w) (a : (Fin 3 → Blocks) × (Fin 1 → Extra Z)) {i} (h : Served Z pick U i) :
    stringsAt (seedCode Z) (rawBits Z) (mixedPlaces Z pick U) (w, a) i =
      ((servedStrung Z pick U (home Z i)).cut (a.1 (home Z i))).1 ⟨i, rfl, h⟩ :=
  funext fun s => congrArg finFunctionFinEquiv (funext fun β => congrArg (rawBits Z (w, a)) (if_pos h))

theorem strings_other (w) (a : (Fin 3 → Blocks) × (Fin 1 → Extra Z)) {i} (h : ¬ Served Z pick U i) :
    stringsAt (seedCode Z) (rawBits Z) (mixedPlaces Z pick U) (w, a) i = fun s => finFunctionFinEquiv fun β => a.2 default ⟨i, s, β⟩ :=
  funext fun s => congrArg finFunctionFinEquiv (funext fun β => congrArg (rawBits Z (w, a)) (if_neg h))

/-- Streams that agree on the blocks of the rules and on the fourth part give the same values and show alike. -/
theorem servedRule_reads (w) {a a' : (Fin 3 → Blocks) × (Fin 1 → Extra Z)} (e : a.2 = a'.2)
    (h : ∀ k, ∀ j ∈ (servedRule Z pick U k).asked (a.1 k), a'.1 k j = a.1 k j) :
    readAt (seedCode Z) (rawBits Z) (mixedPlaces Z pick U) (w, a) = readAt (seedCode Z) (rawBits Z) (mixedPlaces Z pick U) (w, a') ∧
    ∀ i, leading (refusedIn (seedCode Z) (rawBits Z) (mixedPlaces Z pick U) (w, a) i) =
      leading (refusedIn (seedCode Z) (rawBits Z) (mixedPlaces Z pick U) (w, a') i) := by
  have k (i) (s : Served Z pick U i) := ((Proof.spareBlocks _ _ _ (fun _ => 1)
    (fun j : {j // home Z j = home Z i ∧ Served Z pick U j} => ((seedCode Z).kind j).m) _ _ (servedStrung Z pick U (home Z i))).1
    _ _ (h _)).2 ⟨i, rfl, s⟩
  refine ⟨congrArg (seedCode Z).e (funext fun i => ?_), fun i => ?_⟩ <;> by_cases s : Served Z pick U i
  · rw [strings_served Z pick U w a s, strings_served Z pick U w a' s]
    exact (k i s).1.symm
  · rw [strings_other Z pick U w a s, strings_other Z pick U w a' s, e]
  · have e := (k i s).2
    rw [Nat.one_mul] at e
    rw [refusedIn, refusedIn, strings_served Z pick U w a s, strings_served Z pick U w a' s]
    exact (leading_refusedAt ..).trans ((congrArg (fun n => univ.filter fun s : Fin _ => s.val < n) e.symm).trans (leading_refusedAt ..).symm)
  · rw [refusedIn, refusedIn, strings_other Z pick U w a s, strings_other Z pick U w a' s, e]

theorem four_cost (b) (h : (fourForm Z P enc F₀).long b.1) {c : ℕ} (e : (fourRules Z P enc F₀).cap b = c) :
    (fourRules Z P enc F₀).cost b = c * (c - 1) / 2 / 2 ^ 128 + 1 / 2 ^ 400 := by
  subst e
  refine (if_pos h).trans ?_
  rw [show Fintype.card (fourForm Z P enc F₀).Blk = 2 ^ 128 from card_block]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- The price of a name under one hidden seed, for `n` holders outside its set. -/
def servedPrice (n : ℕ) : ℝ := namePrice [11 * n + 319, 302 * n + 486, 846] / 2

set_option exponentiation.threshold 500 in
/-- The rules meet the premises for any profile. -/
theorem four_spares (X) : (fourForm Z P enc F₀).SparesFor X (fourRules Z P enc F₀) (fun _ => servedPrice (Z.N - Z.f)) otherPrice := by
  have plain (o n l) (h : ∀ i, ¬ (fourForm Z P enc F₀).long ((fourForm Z P enc F₀).π.part (n, l) i)) (a a')
      (k : (fourForm Z P enc F₀).AlikeFor (fourRules Z P enc F₀) o (n, l) a a') : a = a' :=
    ((fourForm Z P enc F₀).π.join (n, l)).symm.injective (funext fun i => (dif_neg (h i)).mp (k i))
  refine ⟨?_, fun x y _ n u a a' k => ?_, ?_, fun x y _ n r U => ?_, ?_⟩
  · rintro ⟨⟨⟨⟨n, (⟨r, U⟩ | _ | _ | _ | _) | y⟩, _ | i⟩, _ | Q⟩, h⟩
    iterate 3 exact mainRule_capped
    · exact servedRule_capped Z (pickOf Z Q) U i
    all_goals exact mainRule_capped
  · cases u with
    | seed r U =>
      have e (w) := servedRule_reads Z (pickOf Z y.prog) U w (a := a.2) (a' := a'.2)
        (funext fun i => by
          obtain rfl : (0 : Fin 1) = i := Subsingleton.elim ..
          exact (dif_neg id).mp (k (0 : Fin 4))) fun i => (dif_pos trivial).mp (k (Fin.succ (n := 3) i))
      exact ⟨Subsingleton.elim (α := Fin 0 → _) .., fun w => ⟨(e w).1, congrArg Sum.inl (funext (e w).2)⟩⟩
    | _ =>
      obtain rfl := plain _ n _ (fun _ => id) a a' k
      exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rintro n ⟨a, _ | _⟩ b b' - <;> exact Subsingleton.elim (α := Fin 0 → _) ..
  · refine (Fin.sum_univ_four _).trans_le ?_
    rw [show (fourRules Z P enc F₀).cost ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (0 : Fin 4), some y.prog) = 0 from if_neg id,
      four_cost Z P enc F₀ (b := ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (1 : Fin 4), some y.prog)) trivial
        (c := 11 * (Z.N - Z.f) + 319) rfl,
      four_cost Z P enc F₀ (b := ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (2 : Fin 4), some y.prog)) trivial
        (c := 302 * (Z.N - Z.f) + 486) rfl,
      four_cost Z P enc F₀ (b := ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (3 : Fin 4), some y.prog)) trivial (c := 846) rfl]
    simp only [servedPrice, namePrice, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 390 := by norm_num
    linarith
  · rintro n U (_ | _)
    · exact (Fin.sum_univ_one _).trans_le (if_neg id).le
    · refine (Fin.sum_univ_one _).trans_le ?_
      refine (four_cost Z P enc F₀ (((n, .inr (.inl U, true)), some 0), none) trivial (c := 2 ^ 15) rfl).trans_le ?_
      norm_num [otherPrice]

end SeedEngine.Specified.Witness.Size
