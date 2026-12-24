import SeedEngine.Specified.Witness.CipherSized

/-! # The price of the cipher by the size of each batch: two programs with two prices

The instance is that of `Witness.CipherSized`, with programs of a link alone, one hidden seed and a fourth part, which the specification lacks. Here the cap for blinds depends on the rings that the program tests, so programs pay different prices for a name. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness Streaming
open SeedEngine.Witness.Short (pair)
open GyreHelped.Links (Key)
open List (finRange)

section Starts
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B : Type} {RB : B → Type}

/-- Parties `i` and `j` start on the inputs `x` and `x'`. -/
def twoStarts (i j : E.H) (x x' : E.Name) (priv : E.Priv) : Joint S P B RB Unit :=
  .ask (.inr (.run (.start i x priv))) fun _ => .ask (.inr (.run (.start j x' priv))) fun _ => .ret ()

theorem twoStarts_brings (X : E.Profile) (L : Form S P) (N : L.Rules) (C : Finset E.Sets) (β : E.Program → ℝ) (γ : S.Other → ℝ) (i j : E.H)
    {x x' : E.Name} (priv : E.Priv) {y y'} (e : X.parse x = some y) (e' : X.parse x' = some y') (h : 0 ≤ β y.prog) (h' : 0 ≤ β y'.prog) :
    L.BringsFor (RB := RB) X C N β γ (twoStarts i j x x' priv) 2 0 (β y.prog + β y'.prog) 0 := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun U _ => ⟨fun a b => ?_, fun a b => ?_⟩, fun _ _ _ => rfl, fun _ => ⟨fun _ _ _ => rfl, fun _ => trivial⟩⟩
  · cases a <;> cases b <;> simp [Few, Top.taken, Setting.Call.taken, card_le_two]
  · by_cases k : x = x'
    · subst k
      obtain rfl : y = y' := Option.some.inj (e.symm.trans e')
      cases a <;> cases b <;> simp [Sums, Top.taken, Setting.Call.taken, e, h]
    · cases a <;> cases b <;> simp [Sums, Top.taken, Setting.Call.taken, e, e', h, h', k, add_nonneg]
  · simp [Few, Top.under]
  · simp [Sums, Top.under]
end Starts

variable (Z : SeedEngine.Witness.Sizes) [few : Fact (Z.N ≤ 31)] (pick : Fin Z.N → Bool) (U : (G Z).Sets)

/-- A bound on the cells of blinds: those in `K`, and those in the ring of each modulus that a dealer picks. -/
def blindCells : ℕ := 501 + ((if ∃ j, true = pick j then 346 else 0) + if ∃ j, false = pick j then 273 else 0)

theorem length_blinds : (blinds Z pick).length ≤ blindCells Z pick := by
  have := few.out
  have ring (m : Bool) : (region (wire (resLane m) ((finRange Z.N).flatMap fun v => (finRange (pair.degree m)).map fun x =>
      (.inr (.inr ⟨v, .odd m, none, x⟩) : (seedCode Z).ι)))).length ≤ Z.N * pair.degree m / (resLane m).room + 5 :=
    length_piece _ _ ((length_flatMap_le _ _ (pair.degree m) fun _ _ => by rw [List.length_map, List.length_finRange]).trans (by rw [List.length_finRange]))
  have a : _ ≤ Z.N * 11 / 1 + 5 := ring true
  have b : _ ≤ Z.N * 26 / 3 + 5 := ring false
  refine List.length_append.trans_le (add_le_add ((length_piece _ _ (b := Z.N * 512) ?_).trans ?_) ?_)
  · refine (length_flatMap_le _ _ 512 fun _ _ => (length_flatMap_le _ _ 256 fun _ _ => ?_).trans ?_).trans ?_
    all_goals simp only [List.length_map, List.length_finRange, List.length_cons, List.length_nil, le_refl]
  · simp only [Lane.room]; omega
  · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    refine add_le_add ?_ ?_ <;> split_ifs
    exacts [a.trans (by omega), le_rfl, b.trans (by omega), le_rfl]

/-- The main blocks of the three streams, with blinds counted by the program. -/
def ownBlocks : Fin 3 → ℕ := ![11 * (Z.N - Z.f) + 7, 302 * (Z.N - Z.f) + 174, blindCells Z pick / 4 + 2]

theorem card_own (k) : #(servedStrung Z pick U k).main ≤ ownBlocks Z pick k := by
  have main (k) : #(servedStrung Z pick U k).main ≤ #(blocksOf (Wanted Z U) 0 (front Z pick k)) := by
    refine le_trans (card_le_card (t := (blocksOf (Wanted Z U) 0 (front Z pick k)).image fun b =>
      if h : b < 2 ^ 15 then blockList (.inl ⟨b, h⟩) else blockList (.inl 0)) fun b hb => ?_) card_image_le
    obtain ⟨⟨i, rfl, a, c⟩, -, rfl⟩ := mem_image.1 hb
    have lt := a.first
    obtain ⟨f, e, -, g⟩ := stands (seedCode Z).kind (front Z pick (home Z i)) i
    have small := cellOf_lt (seedCode Z).kind (front Z pick) (M := 2 ^ 15 * 4) (fun k => (fit Z pick k).trans (by norm_num)) (home Z i) i
    refine mem_image.2 ⟨_, mem_image.2 ⟨_, mem_filter.2 ⟨mem_range.2 lt, _, (List.getElem?_append_left lt).symm.trans e, _, i, g, c⟩, rfl⟩, ?_⟩
    rw [dif_pos (by omega)]
    refine Eq.trans ?_ (blockPlace_inl ⟨_, small⟩).symm
    exact congrArg (fun x => blockList (.inl x)) (Fin.ext (congrArg (· / 4) (Nat.zero_add _)))
  fin_cases k
  exacts [card_main Z pick U 0, card_main Z pick U 1, (main 2).trans (card_length _ _ (length_blinds Z pick) 0)]

theorem own_capped (k : Fin 3) : (servedRule Z pick U k).Capped (ownBlocks Z pick k + 312) (1 / 2 ^ 400) := by
  refine (Proof.spareBlocks _ _ _ (fun _ => 1) (fun i : {i // home Z i = k ∧ Served Z pick U i} => ((seedCode Z).kind i).m) _ _
    (servedStrung Z pick U k)).2 (fun i => ?_) _ ?_
  · generalize (seedCode Z).kind i = a
    cases a <;> norm_num [Lane.bits, q]
  · have a : (#(servedStrung Z pick U k).main : ℝ) ≤ ownBlocks Z pick k := by exact_mod_cast card_own Z pick U k
    have b := served_refused Z pick U k
    push_cast at b ⊢
    linarith

variable (P : Setup.Setting) (enc : Key → Equiv.Perm Block) (F₀ : Key → (b : (fourParts Z P).B) → PartOf Z Digest b.1.2 b.2)

/-- The same rules, with caps by the program. -/
def ownRules : (fourForm Z P enc F₀).Rules where
  probe := (fourRules Z P enc F₀).probe
  cap l := match l.1.1.2, l.1.2, l.2 with
    | .inl (.seed ..), some k, some Q => ownBlocks Z (pickOf Z Q) k + 312
    | _, _, _ => 2 ^ 15
  beyond := 1 / 2 ^ 400

omit few in
/-- The price of a name under one hidden seed, by the program of its batch. -/
def ownPrice (Q : (G Z).Program) : ℝ :=
  namePrice [11 * (Z.N - Z.f) + 319, 302 * (Z.N - Z.f) + 486, blindCells Z (pickOf Z Q) / 4 + 314] / 2

theorem own_cost (b) (h : (fourForm Z P enc F₀).long b.1) {c : ℕ} (e : (ownRules Z P enc F₀).cap b = c) :
    (ownRules Z P enc F₀).cost b = c * (c - 1) / 2 / 2 ^ 128 + 1 / 2 ^ 400 := by
  subst e
  refine (if_pos h).trans ?_
  rw [show Fintype.card (fourForm Z P enc F₀).Blk = 2 ^ 128 from card_block]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rfl

set_option exponentiation.threshold 500 in
/-- **The premises by program hold with a bound that reads the program,** for any profile. -/
theorem own_spares (X) : (fourForm Z P enc F₀).SparesFor X (ownRules Z P enc F₀) (ownPrice Z) otherPrice := by
  have old := four_spares Z P enc F₀ X
  refine ⟨?_, old.read, old.keys, fun x y _ n r U => ?_, old.other⟩
  · rintro ⟨⟨⟨⟨n, (⟨r, U⟩ | _ | _ | _ | _) | y⟩, _ | i⟩, _ | Q⟩, h⟩
    iterate 3 exact mainRule_capped
    · exact own_capped Z (pickOf Z Q) U i
    all_goals exact mainRule_capped
  · refine (Fin.sum_univ_four _).trans_le ?_
    rw [show (ownRules Z P enc F₀).cost ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (0 : Fin 4), some y.prog) = 0 from if_neg id,
      own_cost Z P enc F₀ (b := ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (1 : Fin 4), some y.prog)) trivial
        (c := 11 * (Z.N - Z.f) + 319) rfl,
      own_cost Z P enc F₀ (b := ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (2 : Fin 4), some y.prog)) trivial
        (c := 302 * (Z.N - Z.f) + 486) rfl,
      own_cost Z P enc F₀ (b := ((fourForm Z P enc F₀).π.part (n, .inl (.seed r U)) (3 : Fin 4), some y.prog)) trivial
        (c := blindCells Z (pickOf Z y.prog) / 4 + 314) rfl]
    simp only [ownPrice, namePrice, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 390 := by norm_num
    linarith

set_option exponentiation.threshold 500 in
/-- **Two programs with two prices, among 25 holders.** All premises hold with the bound by program. Blinds have a cap of 525 blocks if all dealers pick `q`, and of 507 if all pick 1021.
Two starts on inputs of these two programs meet the counts with the sum of their bounds, which lies under twice the larger one. -/
theorem two_prices (n h₁ h₂ h₃ enc F₀) :
    let sel (x : (G among25).Name) (_ : Fin among25.N) : Bool := x ⟨0, by decide⟩ 0 = 1
    let P := setUp (byProgram among25) n h₁ h₂ h₃
    let L := fourForm among25 P enc F₀
    let N := ownRules among25 P enc F₀
    let a := namePrice [462, 4412, 525] / 2
    let b := namePrice [462, 4412, 507] / 2
    Met (byProgram among25) P (chosen among25 sel) (matchings among25) sizes caps (2 ^ 126) (2 ^ 120) ∧
    L.SparesFor (chosen among25 sel) N (ownPrice among25) otherPrice ∧
    ownPrice among25 (program among25 fun _ => true) = a ∧ ownPrice among25 (program among25 fun _ => false) = b ∧ a + b < 2 * a ∧
    ∀ (B : Type) (RB : B → Type) C i j priv, L.BringsFor (RB := RB) (chosen among25 sel) C N (ownPrice among25) otherPrice
      (twoStarts i j (fun _ _ => 1) (fun _ _ => 0) priv) 2 0 (a + b) 0 := by
  intro sel P L N a b
  have some' : Nonempty (Fin among25.N) := ⟨⟨0, by decide⟩⟩
  have at' (m : Bool) (c : ℕ) (e : blindCells among25 (fun _ => m) / 4 + 314 = c) :
      ownPrice among25 (program among25 fun _ => m) = namePrice [462, 4412, c] / 2 := by
    rw [ownPrice, pickOf_program, e, show among25.N - among25.f = 13 from rfl]
  have ea : ownPrice among25 (program among25 fun _ => true) = a := at' true 525 (by simp [blindCells])
  have eb : ownPrice among25 (program among25 fun _ => false) = b := at' false 507 (by simp [blindCells])
  refine ⟨(sized_met _ _ n h₁ h₂ h₃ enc F₀).1, own_spares .., ea, eb, by norm_num [a, b, namePrice], fun B RB C i j priv => ?_⟩
  have s₁ : sel (fun _ _ => 1) = fun _ => true := funext fun _ => decide_eq_true rfl
  have s₀ : sel (fun _ _ => 0) = fun _ => false := funext fun _ => decide_eq_false zero_ne_one
  have pa : 0 ≤ a := by norm_num [a, namePrice]
  have pb : 0 ≤ b := by norm_num [b, namePrice]
  rw [← s₁] at ea
  rw [← s₀] at eb
  rw [← ea] at pa
  rw [← eb] at pb
  rw [← ea, ← eb]
  exact twoStarts_brings (chosen among25 sel) L N C (ownPrice among25) otherPrice i j priv
    (y := ⟨program among25 (sel fun _ _ => 1), fun _ _ => 1, fun _ c => c.elim⟩)
    (y' := ⟨program among25 (sel fun _ _ => 0), fun _ _ => 0, fun _ c => c.elim⟩) rfl rfl pa pb

end SeedEngine.Specified.Witness.Size
