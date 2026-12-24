import SeedEngine.Specified.Witness.SizeForms
import SeedEngine.Setup.Witness.FreshRun

/-! # The engine as specified has instances at its sizes

The set-up is that of the designs among 31 parties, with any hashes. The keyed functions and the cipher are any, so the terms of solvers may
be large. The instances show that all premises hold together for one small program.

**What the instances hold.** Fields, holders, keys, digests, pages, blocks and spare strings have the sizes of the specification. The one program has a link with ties under
both moduli and a check by folds.

**What they lack.** The program has two sum places over three bits for each holder. It has no input, kept, open or loose place, mask, output, carried or lasting wire, claim,
private reply or key for covers, and nothing to choose as a private value, an entry or a known value (`Witness.SizeFigures`). So a result holds a digest and two sums. The
batch is far smaller than those of the designs, whose checks have up to eight levels for `2²³` products. The KEM is a toy whose public key is its secret key. With AES the
price of counter mode passes 1 within the caps. `Witness.Rich` has a second instance, with inputs, products, outputs, a lasting wire, a private reply and covers.

**Beside the specification.** The side of the tie modulo 1021 is the reply of a sum place, which section 10 does not offer. Only `K` has rows,
so no coin of the other two rings is used. Trees have eleven layers with leaves at any distinct positions, and the check has six levels of
eight blocks. Fields have any basis, replies are numbers that stand for messages, and there is one slot with no key for covers. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness
open SeedEngine.Setting (Counts perKey Use)
open Setup.Setting (Serves Wire Hedging Derive reorder hedged unhedged freshOpens freshSimulator wiredBound)
open Setup.Witness (toyKem toy_failure)
open Setup.Witness.Served (setup designs_serve)
open GyreHelped.Links (Key)
open Streaming Dealing

section Met
variable {E : Setting} [E.Chosen] {Y : Hashing E}

/-- The premises of `Whole` and of `PriceAtSize` with both moduli, for the one hidden seed of `C⁺`. -/
structure Met (S : Streaming Y) (P : Setup.Setting) (X : E.Profile) (M : E.Program → E.Matching) (z : Specified.Sizes) (N : Counts)
    (p m : ℕ) : Prop where
  setup : P.Ok
  premises : Premises S X M {E.plus} z
  within : ∀ U ∈ ({E.plus} : Finset E.Sets), E.corrupt ⊆ U.1
  paired : E.Paired 256 ∧ E.Rings 256 X.rowed
  numbers : z.k = q ^ 11 ∧ z.link ≤ 1 ∧ z.apart ≤ 1 ∧ z.most ≤ 3 ∧ z.η ≤ 1 / 2 ^ 260
  refused : E.perStep * m * z.δ ≤ 1 / 2 ^ 129
  capped : Counts.Capped { N with hashes := N.hashes + p + N.steps } X ∧ m ≤ 2 ^ 128
  types : Fintype.card Y.Fresh = 2 ^ 512 ∧ Y.first.keys ≤ 2 ∧ Fintype.card E.Sets ≤ 2 ^ 31

variable {S : Streaming Y} {P : Setup.Setting} {X : E.Profile} {M z N p m}

/-- These are the premises of the claim on the price. -/
theorem Met.price (h : Met S P X M z N p m) (c : PriceAtSize) : price Y X z N p m < 1 / 2 ^ 120 + 1 / 2 ^ 128 :=
  let ⟨a, b, d, e, f⟩ := h.numbers
  c E Y X 256 (.inr h.paired.1) h.paired.2 z N p m a b d e f h.refused h.capped.1 h.capped.2 h.types.1 h.types.2.1 h.types.2.2

/-- **Both claims apply together.** From Algorithm 6 and from a dealer, the bound holds with `2⁻¹²⁰ + 2⁻¹²⁸` for the price. -/
theorem Met.whole (h : Met S P X M z N p m) (w : Whole) (c : PriceAtSize) (T : Serves E S.short P) (I : Intake E) (L : Form S P) (n : ℕ) :
    (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (q q' : ℕ),
      Counted A N p m → A.Calls (Top.mark Act.brings) n → A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q →
      A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q' →
      let A' := (above T X I L.fn A).via (reorder D)
      hedged D A' < goal T X I L.fn (freshOpens D) (freshSimulator D) {E.plus} M A + wiredBound (unhedged D A') q +
        (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + (1 / 2 ^ 120 + 1 / 2 ^ 128) +
        |L.terms T X I (freshOpens D) (freshSimulator D) {E.plus} A n| + L.squares {E.plus} n) ∧
    ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop) (d q : ℕ), Counted A N p m → A.Calls (Top.mark Act.brings) n →
      A.Calls (fun | .inl (.inl c) => c.deals | _ => false) d → A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) q →
      let A' := above T X I L.fn A
      dealtFresh D A' < goal T X I L.fn Post.opens (dealtSimulator D) {E.plus} M A + dealtTerms D A' d + dealtCost D d q +
        (1 / 2 ^ 120 + 1 / 2 ^ 128) + |L.terms T X I Post.opens (dealtSimulator D) {E.plus} A n| + L.squares {E.plus} n := by
  have k := w E Y S P h.setup T X M _ z h.premises h.within I L N p m n
  have := h.price c
  exact ⟨fun W D A q q' a b d e => (k.1 W D A q q' a b d e).trans_lt (by linarith),
    fun D A d q a b e f => (k.2 D A d q a b e f).trans_lt (by linarith)⟩
end Met

/-- The numbers in the bound. -/
def sizes : Specified.Sizes := ⟨q ^ 11, 1, 1, 3, 1 / 2 ^ 263, 1 / 2 ^ 260⟩

/-- Counts within the caps: `2¹²⁶` calls of the hash, `2¹¹⁴` steps, `2¹²⁸` salts, `2⁸⁰` tests and `2⁶⁴` names. -/
def caps : Counts := ⟨2 ^ 126, 2 ^ 114, 2 ^ 128, 2 ^ 80, 2 ^ 64⟩

variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [few : Fact (Z.N ≤ 31)]

theorem perStep_le : (G Z).perStep ≤ 2 ^ 14 := by
  have := few.out
  have n : Fintype.card (G Z).H = Z.N := Fintype.card_fin _
  have b : (Fintype.card (G Z).H - #(G Z).corrupt).choose 2 ≤ Nat.choose 31 2 := Nat.choose_le_choose _ (by omega)
  have c := Keyed.termCount (G Z) {(G Z).plus}
  rw [card_singleton, show #{B ∈ (G Z).family | Disjoint B (G Z).corrupt} = 0 from rfl] at c
  rw [show Nat.choose 31 2 = 465 by decide] at b
  refine (sum_le_card_nsmul _ _ 33 fun a _ => ?_).trans ?_
  · unfold perKey; split <;> omega
  · rw [smul_eq_mul]; omega

theorem premises (L : Long Z) (r : L.streaming.long.Reads (profile Z pick) (1 / 2 ^ 263) 1)
    (t : L.streaming.Timed (profile Z pick) (1 / 2 ^ 263) 1) (k : ∀ n, (L.reach n).keys ≤ n) :
    Premises L.streaming (profile Z pick) (matching Z pick) {(G Z).plus} sizes :=
  ⟨ok Z, profile_ok Z pick, by norm_num [sizes, q], SeedEngine.Proof.least_paired (paired Z) ⟨.inl rfl, fun r => r.elim⟩, .inl rfl, r, t,
    suffices' Z pick, L.most k, mem_singleton_self _⟩

set_option exponentiation.threshold 600 in
theorem met (L : Long Z) (r : L.streaming.long.Reads (profile Z pick) (1 / 2 ^ 263) 1)
    (t : L.streaming.Timed (profile Z pick) (1 / 2 ^ 263) 1) (k : ∀ n, (L.reach n).keys ≤ n)
    {P : Setup.Setting} (h : P.Ok) : Met L.streaming P (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120) := by
  have := few.out
  refine ⟨h, premises Z pick L r t k, fun U hU => mem_singleton.1 hU ▸ Z.within, ⟨paired Z, .inl rfl, fun r => r.elim⟩,
    ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_, ⟨⟨?_, le_rfl, le_rfl, le_rfl, this.trans (by norm_num)⟩, by norm_num⟩, ?_, le_rfl, ?_⟩
  · have x : ((G Z).perStep : ℝ) ≤ 2 ^ 14 := by exact_mod_cast perStep_le Z
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x (Nat.cast_nonneg _)) (by norm_num [sizes])).trans (by norm_num [sizes])
  · change 2 ^ 126 + 2 ^ 126 + 2 ^ 114 + (2 + (Fintype.card (Fin Z.N) + 1) * parts 11) * 2 ^ 114 ≤ 2 ^ 128
    rw [Fintype.card_fin, show parts 11 = 66 from rfl]
    calc _ ≤ 2 ^ 126 + 2 ^ 126 + 2 ^ 114 + (2 + (31 + 1) * 66) * 2 ^ 114 := by gcongr
      _ ≤ _ := by norm_num
  · exact (Fintype.card_fun (α := Fin 64) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos ((Fintype.card_fin _).trans_le this)))

variable {Z} (S : Streaming (hashing Z)) (n : ℕ) (h₁ h₂ h₃)

/-- The set-up of the designs among 31 parties with `n` runs. Its terms list keys of the toy KEM. -/
abbrev setUp : Setup.Setting := setup (E := G Z) (N := 28) (Fin.castLEEmb few.out) S.short n Key h₁ h₂ h₃

/-- The set-up serves the engine on some terms, its keys have 32 bytes and its digests 64, and both a run on a KEM and a dealer can
draw 64 fresh bytes. -/
def Ready : Prop := let P := setUp S n h₁ h₂ h₃
  (∃ T : Serves (G Z) S.short P, ∃ τ, T.fits τ) ∧ Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧
    (∀ F, ∃ (W : P.Wiring) (D : Hedging W), W.F = F ∧ W.κ.failure = 0 ∧ Fintype.card D.Fresh = 2 ^ 512) ∧
    ∀ derive F, ∃ D : Dealing P, D.derive = derive ∧ D.F = F ∧ Fintype.card D.Fresh = 2 ^ 512

theorem ready (k : Key ≃ S.Key) : (setUp S n h₁ h₂ h₃).Ok ∧ Ready S n h₁ h₂ h₃ := by
  obtain ⟨a, T, -, b, -⟩ := designs_serve (E := G Z) (N := 28) (A := ∅) (K := S.short) (Fin.castLEEmb few.out) n Key h₁ h₂ h₃
    (fun B => iff_of_false (notMem_empty _) (by simp)) k Z.one (Z.many.trans_eq (Fintype.card_fin _).symm) (by simp)
  have d : Fintype.card Key = 2 ^ 256 ∧ Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by
    constructor <;> simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact ⟨a, ⟨T, _, (b 0).choose_spec⟩, d.1, d.2, fun F => ⟨⟨toyKem, Prod.snd, F⟩,
    ⟨Key, Key, GyreHelped.Links.Digest, fun k => (k, k), fun (e : Key) (s : Key) => ((s + e : Key), s), rfl, fun _ => rfl⟩,
    rfl, toy_failure, d.2⟩, fun derive F => ⟨⟨GyreHelped.Links.Digest, derive, F⟩, rfl, rfl, d.2⟩⟩

variable (Z)

/-- The one program has a link with all holders as dealers, ties under the modulus that each picks, and a check by folds. It reads its coins by
courses. Pages have 1,088 bytes, and the first coin has two keys. -/
def Shaped : Prop := (∀ x, ∃ y, (profile Z pick).parse x = some y ∧ y.prog.dealers = univ ∧ y.prog.Folds .two ∧
    (∀ j e, y.prog.factor j () ⟨pick j, ()⟩ e = 1) ∧ Follows (courses Z) y.prog) ∧
  (∀ m, .odd m ∈ (profile Z pick).used ↔ ∃ j, m = pick j) ∧ (G Z).modulus true = .large 9 ∧ (G Z).modulus false = .short 20 ∧
  (hashing Z).Page = (Fin 1088 → Fin 256) ∧ (hashing Z).first.keys = 2

omit few in
theorem shaped : Shaped Z pick :=
  ⟨fun _ => ⟨_, rfl, rfl, fun h => by simp [core] at h, fun _ _ => if_pos rfl, follows Z pick⟩, used_iff Z pick _ _, rfl, rfl, rfl, rfl⟩

/-- **In the form with Keccak all premises hold together,** among up to 31 holders and for `2¹²⁰` calls that read. A seed has three keys of pages under
a name, each from a part of its own, and no part is long. Time shows the refused strings. -/
theorem keccak_met (n h₁ h₂ h₃ F₀) :
    let S := keccak Z pick
    let L := keccakForm Z pick (setUp S n h₁ h₂ h₃) F₀
    Met S (setUp S n h₁ h₂ h₃) (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120) ∧ Ready S n h₁ h₂ h₃ ∧ Shaped Z pick ∧
      (∀ x r U, (S.reach (.inl (.seed r U))).keys = 3 ∧ L.π.count (x, .inl (.seed r U)) = 3) ∧ L.parts = 3 ∧ L.blocks = 0 ∧
      (paged Z pick).Shows :=
  let ⟨a, b⟩ := ready (keccak Z pick) n h₁ h₂ h₃ (.refl _)
  ⟨met Z pick _ (keccak_reads Z pick _) (keccak_timed Z pick _) (fun _ => le_rfl) a, b, shaped Z pick, fun _ _ _ => ⟨rfl, rfl⟩, rfl, rfl,
    paged_shows Z pick⟩

/-- **In the form with AES all premises hold together too.** No label has pages. A seed has three long parts under a name, each in counter mode
with under `2²³` blocks of 128 bits and a key of 256 bits. Time shows the refused strings. -/
theorem aes_met (n h₁ h₂ h₃ enc F₀) :
    let S := aes Z pick
    let L := aesForm Z pick (setUp S n h₁ h₂ h₃) enc F₀
    Met S (setUp S n h₁ h₂ h₃) (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120) ∧ Ready S n h₁ h₂ h₃ ∧ Shaped Z pick ∧
      (∀ l, (S.reach l).keys = 0) ∧ (∀ x r U, L.π.count (x, .inl (.seed r U)) = 3 ∧ ∀ i, L.long (L.π.part (x, .inl (.seed r U)) i)) ∧
      L.parts = 3 ∧ L.blocks < 2 ^ 23 ∧ Fintype.card L.Blk = 2 ^ 128 ∧ Fintype.card L.κ = 2 ^ 256 ∧ (blocked Z pick).Shows := by
  obtain ⟨a, b⟩ := ready (aes Z pick) n h₁ h₂ h₃ (.refl _)
  refine ⟨met Z pick _ (aes_reads Z pick _) (aes_timed Z pick _) (fun _ => Nat.zero_le _) a, b, shaped Z pick, fun l => ?_,
    fun _ _ _ => ⟨rfl, fun _ => trivial⟩, rfl, (by decide : blockCount < 2 ^ 23), ?_, b.2.1, blocked_shows Z pick⟩
  · rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> rfl
  · exact (Fintype.card_fun (α := Fin 16) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)

/-- **The price of counter mode in this instance** is at most `2⁻⁸²` for each call that may bring a new label, and zero with Keccak. -/
theorem squares_le (P : Setup.Setting) (enc F₀ F₁) (n : ℕ) : (aesForm Z pick P enc F₀).squares {(G Z).plus} n ≤ n / 2 ^ 82 ∧
    (keccakForm Z pick P F₁).squares {(G Z).plus} n = 0 := by
  have c : Fintype.card Block = 2 ^ 128 :=
    (Fintype.card_fun (α := Fin 16) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)
  refine ⟨?_, by simp [Form.squares, keccakForm]⟩
  change ((#{(G Z).plus} : ℕ) : ℝ) * ((3 : ℕ) * n) * ((blockCount : ℕ) * ((blockCount : ℕ) - 1) / 2 / (Fintype.card Block : ℕ)) ≤ _
  rw [card_singleton, c, show blockCount = 6324224 from rfl]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  linarith

/-- Twenty-five holders with `f = 12`, twelve of them corrupt. -/
def among25 : SeedEngine.Witness.Sizes :=
  ⟨25, 12, by decide, by decide, by decide, univ.filter (·.val < 12), ⟨univ.filter (·.val < 12), by decide⟩, Subset.rfl⟩

instance : Fact (among25.N ≤ 31) := ⟨by decide⟩

/-- **Both forms among 25 holders,** of whom twelve are corrupt. Holders with even numbers pick `q` and the others 1021, so Verdict tests all three
rings. -/
theorem met_among25 (n h₁ h₂ h₃) :
    let pick (j : Fin among25.N) : Bool := j.val % 2 = 0
    card (G among25).corrupt = 12 ∧ (∀ m, .odd m ∈ (profile among25 pick).used) ∧
    Met (keccak among25 pick) (setUp (keccak among25 pick) n h₁ h₂ h₃) (profile among25 pick) (matching among25 pick) sizes caps (2 ^ 126) (2 ^ 120) ∧
    Met (aes among25 pick) (setUp (aes among25 pick) n h₁ h₂ h₃) (profile among25 pick) (matching among25 pick) sizes caps (2 ^ 126) (2 ^ 120) := by
  refine ⟨by decide, fun m => (used_iff _ _ _ _ m).2 ?_, (keccak_met _ _ n h₁ h₂ h₃ (Classical.arbitrary _)).1,
    (aes_met _ _ n h₁ h₂ h₃ 1 (Classical.arbitrary _)).1⟩
  cases m
  exacts [⟨⟨1, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, rfl⟩]

end SeedEngine.Specified.Witness.Size
