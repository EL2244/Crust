import SeedEngine.Specified.Proof.CipherNoted
import SeedEngine.Specified.Proof.JoinWhole
import SeedEngine.Specified.Proof.JoinUse
/-! The price of a cipher by the blocks that are read: from the general claim to the engine. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming Dealing
open SeedEngine.Setting (Few)
open Setup.Setting (Serves idealWith hiddenSets freshOpens freshSimulator)
open Keyed (prf prp expanding)
open Join

instance {E : Setting} (Y : Hashing E) : (z : Y.Raw) → Nonempty (Y.Ans z)
  | .inl _ => inferInstanceAs (Nonempty E.Dg)
  | .inr z => inferInstanceAs (Nonempty z.Ans)

section
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) (X : E.Profile)
  (I : Intake E) (L : Form S P) (N : Probes L.counter) {B : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets) (A : Joint S P B RB Prop)

/-- The solver with the table, asking for parts. -/
abbrev inParts' (a : E.KeyName) := (tableSolver T X I opens Z C L.fn a A).via L.π.asking

theorem blocks_near (gen : InBlocksRead) (rare : N.Rare) {n : ℕ} {W : ℝ} (heeds : ∀ a, Heeds N.Unseen (inParts' T X I L opens Z C A a))
    (few : ∀ U ∈ C, Few (longAsked L.long) (L.parts * n) (inParts' T X I L opens Z C A (.inl U)) ∅ ∧
      Sums (longAsked L.long) N.cost W (inParts' T X I L opens Z C A (.inl U)) ∅)
    (none : ∀ p, Few (longAsked L.long) 0 (inParts' T X I L opens Z C A (.inr p)) ∅ ∧
      Sums (longAsked L.long) N.cost 0 (inParts' T X I L opens Z C A (.inr p)) ∅) :
    |setTerms T X I L.fn opens Z C A - L.blockTerms T X I opens Z C N A n| ≤ #C * W := by
  have e : setTerms T X I L.fn opens Z C A = ∑ a ∈ hiddenSets C,
      prf Y.oracle (fun k b => L.gen b (L.F₀ k b)) (inParts' T X I L opens Z C A a) :=
    (terms_noted _ _ _ Y.law _).symm.trans (sum_congr rfl fun a _ => Keyed.Proof.inParts _ _ _ _ _ L.π Y.oracle _ _)
  have w := Setup.Proof.Sets.sum_sets C fun _ => W
  rw [sum_const, nsmul_eq_mul] at w
  rw [e, Form.blockTerms, ← Setup.Proof.Sets.sum_sets, ← sum_add_distrib, ← sum_sub_distrib, ← w]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rcases a with U | p
  · have hU : U ∈ C := by simpa [Setting.hiddenKeys] using (mem_sdiff.1 ha).1
    exact gen _ _ _ _ _ _ _ _ Y.oracle L.F₀ L.gen L.enc L.long L.counter N rare L.plain L.cipher _ _ _ (heeds _) (few U hU).1 (few U hU).2
  · exact gen _ _ _ _ _ _ _ _ Y.oracle L.F₀ L.gen L.enc L.long L.counter N rare L.plain L.cipher _ 0 _ (heeds _) (none p).1 (none p).2
end

theorem wholeBlocks_of (step : OnStep) (use : ByBlocks) (fresh : Setup.FromFresh) (dealt : DealtFresh) : WholeBlocks := by
  intro E _ Y S P ok T X M C z h hC I L N β γ sp K p m o V
  have join {B : Type} {RB : B → Type} (opens) (Z : P.Simulator B RB) {A : Joint S P B RB Prop} (hN : Counted A K p m)
      (hn : L.Brings C N γ A K.names o V) : (idealWith opens Z).Pr (above T X I L.fn A) ≤
        goal T X I L.fn opens Z C M A + price Y X z K p m + |L.blockTerms T X I opens Z C N A (K.names + o)| + #C * (K.names * β + V) := by
    have a := (abs_le.1 (step E Y S P T X M C z h hC I L.fn B RB opens Z A K p m hN)).2
    have b := use E Y S P T X I L N β γ sp B RB opens Z C A _ o V hn
    have c := abs_sub_abs_le_abs_sub (setTerms T X I L.fn opens Z C A) (L.blockTerms T X I opens Z C N A (K.names + o))
    linarith
  refine ⟨fun W D A q q' hN hn hq hq' => ?_, fun D A d q hN hn hd hq => ?_⟩
  · have := from_fresh T X I fresh ok L.fn D hq hq'
    have := join (freshOpens D) (freshSimulator D) hN hn
    dsimp only
    linarith
  · have := from_dealer T X I dealt ok L.fn D hd hq
    have := join Post.opens (dealtSimulator D) hN hn
    dsimp only
    linarith

end SeedEngine.Specified.Proof
