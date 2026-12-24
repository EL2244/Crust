import SeedEngine.Specified.Main
import SeedEngine.Specified.Witness.CipherSized
import SeedEngine.Specified.Witness.PassesAtSize

/-! # The claims on the price of the cipher apply to a batch that runs

The program is that of `Witness.Size`: a link alone, with two sum places and no input, output, private reply or cover, and a toy KEM. One seed is hidden, and the streams are far
shorter than those of the figures in `proofs/seed-engine.md`. The terms of the dealer, the solvers and the cipher are left open, so these bounds show that the
premises can be met together and
nothing on secrecy. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness
open SeedEngine.Setting (Counts Few)
open Setup.Setting (Serves Look)
open Streaming Dealing

section Quiet
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}

/-- The calls that read a stream under a label of another step. -/
def isStream : (B ⊕ P.Look) ⊕ Top S P → Bool
  | .inr (.stream ..) => true
  | _ => false

omit [E.Chosen] in
theorem quiet (L : Form S P) (N : Probes L.counter) (γ) (U) (A : Joint S P B RB α) (h : A.Calls isStream 0) :
    Heeds (L.Unread N) A ∧ Few (Top.under U) 0 A ∅ ∧ Sums (Top.under U) γ 0 A ∅ := by
  induction A with
  | ret a => exact ⟨trivial, by simp [Few], by simp [Sums]⟩
  | draw p k ih => exact ⟨fun b => (ih b (h b)).1, fun b => (ih b (h b)).2.1, fun b => (ih b (h b)).2.2⟩
  | ask c k ih =>
    obtain ⟨a, b⟩ := h
    have ih' (r) := ih r (by simpa using b r)
    rcases c with c | _ | _ | _ | _ | _ | _
    all_goals first
      | (simp [isStream] at a; done)
      | exact ⟨⟨fun _ _ h => h.elim, fun r => (ih' r).1⟩, fun r => by simpa [Top.under] using (ih' r).2.1,
          fun r => by simpa [Top.under] using (ih' r).2.2⟩

omit [E.Chosen] in
theorem quietFor (L : Form S P) (N : L.Rules) (A : Joint S P B RB α) (h : A.Calls isStream 0) : Heeds (L.UnreadFor N) A := by
  induction A with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    obtain ⟨a, b⟩ := h
    have ih' (r) := ih r (by simpa using b r)
    rcases c with c | _ | _ | _ | _ | _ | _
    all_goals first
      | (simp [isStream] at a; done)
      | exact ⟨fun _ _ h => h.elim, ih'⟩

/-- **An environment that reads no stream of another step meets the counts of the price,** once it keeps to the counts of the whole claim. -/
theorem brings_of_quiet (L : Form S P) (N : Probes L.counter) (γ) (C) (A : Joint S P B RB α) {K p m} (c : Counted A K p m)
    (h : A.Calls isStream 0) : L.Brings C N γ A K.names 0 0 :=
  ⟨c.1.2.2.2.2, fun U _ => (quiet L N γ U A h).2, (quiet L N γ E.plus A h).1⟩
end Quiet

theorem served_pos (n : ℕ) : 0 ≤ servedPrice n := by
  have z (c : ℕ) : (0 : ℝ) ≤ c * (c - 1) := by rcases c with _ | c <;> simp; positivity
  simp only [servedPrice, namePrice, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := z (11 * n + 319); have := z (302 * n + 486); have := z 846
  positivity

set_option exponentiation.threshold 600 in
/-- **The claim at size applies among 25 holders with the three labels of the specification,** with one rule for all programs. From a dealer the bound is
`2 (2⁻³⁵ + V') + 2⁻¹¹⁹` beside the terms of dealer, solvers and cipher, for each environment within the counts. -/
theorem size_among25 (n h₁ h₂ h₃ enc F₀) :
    let pick (j : Fin among25.N) : Bool := j.val % 2 = 0
    let S := aesTested among25 pick
    let P := setUp S n h₁ h₂ h₃
    let L := testedForm among25 pick P enc F₀
    let N := testedRules among25 pick P enc F₀
    let X := profile among25 pick
    ∀ T I (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop) (o : ℕ) (V' : ℝ), 0 ≤ V' → Fintype.card D.Fresh = 2 ^ 512 →
      Counted A caps (2 ^ 126) (2 ^ 120) → L.Brings {(G among25).plus} N otherPrice A caps.names o V' →
      A.Calls (fun | .inl (.inl c) => c.deals | _ => false) (2 ^ 64) → A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) (2 ^ 128) →
      dealtFresh D (above T X I L.fn A) < goal T X I L.fn Post.opens (dealtSimulator D) {(G among25).plus} (matching among25 pick) A +
        dealtTerms D (above T X I L.fn A) (2 ^ 64) +
        |L.sizedTerms T X I Post.opens (dealtSimulator D) {(G among25).plus} (anyProgram L N) A (caps.names + o)| +
        2 * (1 / 2 ^ 35 + V') + 1 / 2 ^ 119 := by
  intro pick S P L N X T I D A o V' hV hD hc hb hd hh
  obtain ⟨h, r, -, s, -⟩ := tested_met among25 pick n h₁ h₂ h₃ enc F₀
  have hβ : (0 : ℝ) ≤ 1 / 2 ^ 99 := by positivity
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.sizeCaps
  have e : ((caps.names : ℕ) : ℝ) * (1 / 2 ^ 99) = 1 / 2 ^ 35 := by norm_num [caps]
  have k := (sizeAtSize _ _ S P h.setup T X _ _ _ h.premises h.within I L (anyProgram L N) (fun _ => 1 / 2 ^ 99) otherPrice
    ((any_program (X := X) hβ).1 s) caps (2 ^ 126) (2 ^ 120) o (caps.names * (1 / 2 ^ 99)) V' (by rw [e]; positivity) (h.price priceAtSize) c1
    ((Fin.sum_univ_two _).trans_le (by decide : 2 ^ 13 + 2 ^ 13 ≤ 2 ^ 24))
    (fun l => by rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> exact Nat.zero_le _) c2 c3 c4 c5
    ((Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])) r.2.1 r.2.2.1).2 D A hD hc
    ((any_program (X := X) hβ).2 _ A _ _ _ hb)
    (by convert hd using 1; funext c; rcases c with (_ | _) | _ <;> rfl) (by convert hh using 1; funext c; rcases c with (_ | _) | _ <;> rfl)
  rw [e] at k
  exact k

variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [few : Fact (Z.N ≤ 31)] (j₀ : Fin Z.N)

set_option exponentiation.threshold 300 in
/-- **The honest batch from a dealer meets the premises of the claim by blocks,** in the form with the three labels of the specification. So it passes in the ideal world but for
`2⁻³⁴` and the terms that are left open. -/
theorem batch_blocks (h₁ h₂ h₃ enc F₀) : ∃ (T : Serves (G Z) (aesTested Z pick).short (setUp (aesTested Z pick) 31 h₁ h₂ h₃)) (τ : _),
    ∀ (D : Dealing (setUp (aesTested Z pick) 31 h₁ h₂ h₃)) (z),
    let L := testedForm Z pick (setUp (aesTested Z pick) 31 h₁ h₂ h₃) enc F₀
    let N := testedRules Z pick (setUp (aesTested Z pick) 31 h₁ h₂ h₃) enc F₀
    let A := Done (honestPlan Z pick j₀) <$> dealtRun T (profile Z pick) L.fn (honestPlan Z pick j₀) (strings Z pick) D τ id z
    Counted A caps (2 ^ 126) (2 ^ 120) ∧ L.Brings {(G Z).plus} N otherPrice A caps.names 0 0 ∧
    1 - 1 / 2 ^ 229 ≤ dealtFresh D (above T (profile Z pick) (intake Z) L.fn A) ∧
    1 - 1 / 2 ^ 34 < goal T (profile Z pick) (intake Z) L.fn Post.opens (dealtSimulator D) {(G Z).plus} (matching Z pick) A +
      dealtTerms D (above T (profile Z pick) (intake Z) L.fn A) 1 + dealtCost D 1 0 +
      |L.blockTerms T (profile Z pick) (intake Z) Post.opens (dealtSimulator D) {(G Z).plus} N A (caps.names + 0)| := by
  have pages (l) : ∑ i, ((aesTested Z pick).reach l).count i ≤ 2 ^ 22 := by
    rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> exact Nat.zero_le _
  obtain ⟨a, ⟨T, τ, fit⟩, _⟩ := ready (aesTested Z pick) 31 h₁ h₂ h₃ (.refl _)
  have m := met Z pick _ (tested_reads Z pick _) (tested_timed Z pick _) (fun _ => Nat.zero_le _) a
  have p := (passes (j₀ := j₀) (run := id) pages m fit (Set.injOn_id _)).2.1
  refine ⟨T, τ, fun D z => ?_⟩
  intro L N A
  obtain ⟨k, -, d, e, f⟩ := p L.fn D z
  have q : A.Calls isStream 0 := .map ((jointRun_count (a₀ := 0) (a := 0) (b := 0) (m := 0) (good (Z := Z) (pick := pick)).shape (low_none fun _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (.inl rfl)).mono (by simp))
  have b := brings_of_quiet L N otherPrice {(G Z).plus} A k q
  refine ⟨k, b, f, ?_⟩
  have g := f.trans_lt ((m.wholeBlocks wholeBlocks priceAtSize T (intake Z) L N (tested_spares Z pick _ enc F₀ _) 0 0).2 D A 1 0 k b
    (d.of_le (by rintro ((_ | _) | _) h <;> exact h)) (e.of_le (by rintro ((_ | _) | _) h <;> exact h)))
  have n : (caps.names : ℝ) * (1 / 2 ^ 99) ≤ 1 / 2 ^ 35 := by norm_num [caps]
  have : (1 : ℝ) / 2 ^ 229 + (1 / 2 ^ 120 + 1 / 2 ^ 128) + 1 / 2 ^ 35 ≤ 1 / 2 ^ 34 := by norm_num
  linarith

set_option exponentiation.threshold 600 in
/-- **The same batch meets all premises of the claim at size,** in the form with a fourth part, which the specification lacks. -/
theorem batch_sized (h₁ h₂ h₃ enc F₀) : ∃ (T : Serves (G Z) (byProgram Z).short (setUp (byProgram Z) 31 h₁ h₂ h₃)) (τ : _),
    ∀ (D : Dealing (setUp (byProgram Z) 31 h₁ h₂ h₃)) (z), Fintype.card D.Fresh = 2 ^ 512 →
    let L := fourForm Z (setUp (byProgram Z) 31 h₁ h₂ h₃) enc F₀
    let N := fourRules Z (setUp (byProgram Z) 31 h₁ h₂ h₃) enc F₀
    let A := Done (honestPlan Z pick j₀) <$> dealtRun T (profile Z pick) L.fn (honestPlan Z pick j₀) (strings Z pick) D τ id z
    let V := caps.names * servedPrice (Z.N - Z.f)
    Counted A caps (2 ^ 126) (2 ^ 120) ∧
    L.BringsFor (profile Z pick) {(G Z).plus} N (fun _ => servedPrice (Z.N - Z.f)) otherPrice A caps.names 0 V 0 ∧
    1 - 1 / 2 ^ 229 ≤ dealtFresh D (above T (profile Z pick) (intake Z) L.fn A) ∧
    1 - 1 / 2 ^ 229 < goal T (profile Z pick) (intake Z) L.fn Post.opens (dealtSimulator D) {(G Z).plus} (matching Z pick) A +
      dealtTerms D (above T (profile Z pick) (intake Z) L.fn A) (2 ^ 64) +
      |L.sizedTerms T (profile Z pick) (intake Z) Post.opens (dealtSimulator D) {(G Z).plus} N A (caps.names + 0)| + 2 * (V + 0) + 1 / 2 ^ 119 := by
  have pages (l) : ∑ i, ((byProgram Z).reach l).count i ≤ 0 := by
    rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> exact le_rfl
  obtain ⟨a, ⟨T, τ, fit⟩, k₁, k₂, _⟩ := ready (byProgram Z) 31 h₁ h₂ h₃ (.refl _)
  have o := met Z pick _ (tested_reads Z pick _) (tested_timed Z pick _) (fun _ => Nat.zero_le _) a
  have m : Met (byProgram Z) _ (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120) :=
    ⟨a, ⟨o.premises.setting, o.premises.profile, o.premises.one, o.premises.rings, o.premises.linked, byProgram_reads Z _, byProgram_timed Z _,
      o.premises.suffices', (fourth Z).most fun _ => Nat.zero_le _, o.premises.plus⟩, o.within, o.paired, o.numbers, o.refused, o.capped, o.types⟩
  have p := (passes (j₀ := j₀) (run := id) (fun l => (pages l).trans (Nat.zero_le _)) m fit (Set.injOn_id _)).2.1
  refine ⟨T, τ, fun D z hD => ?_⟩
  intro L N A V
  obtain ⟨k, -, d, e, f⟩ := p L.fn D z
  have q : A.Calls isStream 0 := .map ((jointRun_count (a₀ := 0) (a := 0) (b := 0) (m := 0) (good (Z := Z) (pick := pick)).shape (low_none fun _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (.inl rfl)).mono (by simp))
  have pos : 0 ≤ servedPrice (Z.N - Z.f) := served_pos _
  have b : L.BringsFor (profile Z pick) {(G Z).plus} N (fun _ => servedPrice (Z.N - Z.f)) otherPrice A caps.names 0 V 0 :=
    ⟨k.1.2.2.2.2, sums_of_few pos (fun x => by cases (profile Z pick).parse x; exacts [pos, le_rfl]) k.1.2.2.2.2,
      fun U _ => (quiet L ⟨fun _ => .stop, fun _ => 0, 0⟩ otherPrice U A q).2, quietFor L N A q⟩
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := m.sizeCaps
  exact ⟨k, b, f, f.trans_lt ((sizeAtSize _ _ _ _ a T _ _ _ _ m.premises m.within (intake Z) L N _ _ (four_spares Z _ enc F₀ _) caps _ _ 0 _ 0
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) pos) le_rfl) (m.price priceAtSize) s₁
    ((Fin.sum_univ_two _).trans_le (by decide : 2 ^ 13 + 2 ^ 13 ≤ 2 ^ 24)) (fun l => (pages l).trans (Nat.zero_le _)) s₂ s₃ s₄ s₅
    ((Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])) k₁ k₂).2 D A hD k b
    ((d.of_le (by rintro ((_ | _) | _) h <;> exact h)).mono (by norm_num)) ((e.of_le (by rintro ((_ | _) | _) h <;> exact h)).mono (by norm_num)))⟩

end SeedEngine.Specified.Witness.Size
