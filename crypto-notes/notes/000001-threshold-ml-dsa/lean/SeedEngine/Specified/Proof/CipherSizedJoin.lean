import SeedEngine.Specified.Proof.CipherSizedBase
import SeedEngine.Specified.Proof.CipherJoin
import SeedEngine.Specified.Proof.CipherRun
/-! The price of a cipher by the size of each batch: from the general claim to the engine. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming Dealing
open SeedEngine.Setting (Few)
open Setup.Setting (Serves idealWith hiddenSets freshOpens freshSimulator)
open Keyed (prf prp prg expanding expanded answering toLabel Distinct)
open Keyed.Proof (longStreams longCalls partCalls keyCalls inParts)
open Join
open scoped ENNReal

theorem prf_split {O L K : Type} {RO : O → Type} {Y Y₀ : L → Type} [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]
    [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)] (E : Env O RO) (F₀ : K → (l : L) → Y₀ l) (gen : (l : L) → Y₀ l → Y l)
    (D : Prog (O ⊕ L) (Two RO Y) Prop) : prf E (fun k l => gen l (F₀ k l)) D = prf E F₀ (D.via (expanding gen)) + prg gen E D := by
  have real (k : K) : (D.via (expanding gen)).via (answering (F₀ k)) = D.via (answering fun l => gen l (F₀ k l)) := by
    rw [via_via]
    congr 1
    funext x
    rcases x with y | l <;> simp only [expanding, via_call, via_map, answering, map_pure]
  have first : E.Pr (aside (fun l => unif (Y₀ l)) (D.via (expanding gen))) = E.Pr (aside (expanded gen) D) :=
    (Keyed.Proof.LongRun.expanding_keeps gen D fun _ => none).pr E
  rw [Keyed.prf, Keyed.prf, prg, first]
  simp only [real]
  ring

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (X : E.Profile) (L : Form S P)

/-- A solver behind the table, asking for parts with their programs. -/
abbrev marked (D : Solving S P Prop) := Prod.fst <$> D.serve (L.sizing X) fun _ => none

theorem marked_near (ν : (b : L.π.B) → PMF (L.π.Z b)) {D : Solving S P Prop} (st : Stable (marked X L D) fun _ => none) {h : ℕ}
    (hh : D.Calls Sum.isLeft h) :
    |Y.oracle.Pr (aside ν (D.via L.π.asking)) - Y.oracle.Pr (aside (fun l : L.Piece => ν l.1) (marked X L D))| ≤ h ^ 2 / Fintype.card E.Dg := by
  have calls : ((D.via L.π.asking).serve (keeps ν) fun _ => none).Calls (fun _ => true) h := by
    have via : (D.via L.π.asking).Calls Sum.isLeft h := by
      refine Keyed.Proof.calls_via_one (fun x => ?_) hh
      rcases x with y | l
      · exact Prog.Calls.call_one _
      · exact ((Keyed.Proof.calls_every (a := 0) _ fun i => Prog.Calls.call_zero rfl _).mono (by simp)).map
    refine Nat.one_mul h ▸ Prog.Calls.serve (k := 1) (fun x s => ?_) via _
    rcases x with y | b
    · exact (Prog.Calls.call_one _).map
    · simp only [keeps]
      split
      · trivial
      · exact (Prog.Calls.sample _ _).map
  have k := sizing_until X L ν D (fun _ => none) (fun _ => none) (φ := ind) ind_le_one
  have c := clash_rare calls
  have e := keeps_unmark ν (marked X L D) st (fun _ => none) (fun _ => none) (fun _ _ _ => ⟨rfl, rfl⟩) nofun
  have pos : (0 : ℝ) ≤ h ^ 2 / Fintype.card E.Dg := by positivity
  have c' : (h : ℝ≥0∞) ^ 2 / Fintype.card E.Dg = ENNReal.ofReal (h ^ 2 / Fintype.card E.Dg) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [c'] at c
  rw [aside, aside, e]
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (toReal_le_add_ofReal (PMF.apply_ne_top _ _) pos ?_),
    sub_le_iff_le_add'.2 (toReal_le_add_ofReal (PMF.apply_ne_top _ _) pos ?_)⟩
  all_goals simp only [Env.law_true, Hashing.oracle, Env.random, mean_pure, mean_lawWith_map, via_map, serve_map]
  exacts [k.1.trans (add_le_add le_rfl c), k.2.trans (add_le_add le_rfl c)]

theorem marked_blocks (gen : InBlocksRead) (N : L.Rules) (rare : N.Rare) {D : Solving S P Prop} {n h : ℕ} {W : ℝ}
    (heeds : Heeds N.Unseen (marked X L D)) (few : Few (longAsked fun l : L.Piece => L.long l.1) n (marked X L D) ∅)
    (sums : Sums (longAsked fun l : L.Piece => L.long l.1) N.cost W (marked X L D) ∅) (st : Stable (marked X L D) fun _ => none)
    (hh : D.Calls Sum.isLeft h) :
    |prg L.gen Y.oracle (D.via L.π.asking) - ∑ m ∈ range n, prp Y.oracle L.enc ((toLabel (Y₀ := fun l : L.Piece => L.Y₀ l.1)
      (fun l => L.gen l.1) (fun l => L.long l.1) m (marked X L D)).via N.asking)| ≤ W + 2 * h ^ 2 / Fintype.card E.Dg := by
  have a := gen _ L.Piece _ _ _ _ (fun l => L.π.Z l.1) (fun l => L.Y₀ l.1) Y.oracle (fun k l => L.F₀ k l.1) (fun l => L.gen l.1) L.enc _ L.sized N rare
    (fun l => L.plain l.1) (fun l => L.cipher ⟨l.1.1, l.2⟩) _ n W heeds few sums
  rw [prf_split, add_sub_add_left_eq_sub, prg] at a
  have b := marked_near X L (expanded L.gen) st hh
  have c := marked_near X L (fun _ => unif _) st hh
  rw [prg, mul_div_assoc]
  change |_ - Y.oracle.Pr (aside (expanded (Y₀ := fun l : L.Piece => L.Y₀ l.1) fun l => L.gen l.1) _)| ≤ _ at b
  rw [abs_le] at a b c ⊢
  exact ⟨by linarith [a.1, b.1, c.2], by linarith [a.2, b.2, c.1]⟩

variable (T : Serves E S.short P) (I : Intake E) (N : L.Rules) {B : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets) (A : Joint S P B RB Prop)

theorem sizes_near {n : ℕ} {W : ℝ} (near : ∀ U ∈ C, |prg L.gen Y.oracle ((setSolver T X I L.fn opens Z C (.inl U) A).via L.π.asking) -
      ∑ m ∈ range (L.parts * n), prp Y.oracle L.enc (L.sizedSolver T X I opens Z C N U m A)| ≤ W) :
    |setTerms T X I L.fn opens Z C A - L.sizedTerms T X I opens Z C N A n| ≤ #C * W := by
  have w := Setup.Proof.Sets.sum_sets C fun _ => W
  rw [sum_const, nsmul_eq_mul] at w
  rw [setTerms, Form.sizedTerms, ← Setup.Proof.Sets.sum_sets, ← sum_add_distrib, ← sum_sub_distrib, ← w]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [show prf Y.oracle (fun k (z : P.Dg × S.short.Label) => L.fn z.1 k z.2) (setSolver T X I L.fn opens Z C a A) = _ from
    inParts _ _ _ _ _ L.π Y.oracle _ _]
  rcases a with U | p
  · rw [prf_split, add_sub_add_left_eq_sub]
    exact near U (by simpa [Setting.hiddenKeys] using (mem_sdiff.1 ha).1)
  · have kc := keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × S.short.Label) => L.fn z.1 k z.2) (fun z => S.short.keyOf z.2) ∅ (hiddenSets C)
      (.inr p) (revealed T X I L.fn opens Z C A) 0
    have z : Distinct (fun z => S.OfSeed z.2) 0 (setSolver T X I L.fn opens Z C (.inr p) A) ∅ :=
      (longCalls _ _ _ _ _ (fun _ => id) _ _ 0 0).2.2.2.2 (kc.1.of_le fun x => by
        rcases x with y | ⟨m, l⟩
        · simp
        · simp only [Sum.elim_inr, decide_eq_true_eq]
          rintro ⟨U, k⟩ e
          cases k.symm.trans e)
    rw [longStreams _ _ _ _ _ _ Y.oracle L.F₀ L.gen L.long _ 0 L.plain
      ((partCalls _ _ _ _ L.π _ L.parts 0).2.2 _ L.long L.seeds (fun z _ => L.count z) z)]
    simp

theorem wholeSize_of (step : OnStep) (use : BySize) (fresh : Setup.FromFresh) (dealt : DealtFresh) : WholeSize := by
  intro E _ Y S P ok T X M C z h hC I L N β γ sp K p m o b V V' hb hl q₀
  have join {B : Type} {RB : B → Type} (opens) (Z : P.Simulator B RB) {A : Joint S P B RB Prop} (hN : Counted A K p m)
      (hn : L.BringsFor X C N β γ A K.names o V V') : (idealWith opens Z).Pr (above T X I L.fn A) ≤
        goal T X I L.fn opens Z C M A + price Y X z K p m + |L.sizedTerms T X I opens Z C N A (K.names + o)| +
          #C * (V + V' + 2 * q₀ ^ 2 / Fintype.card E.Dg) := by
    have a := (abs_le.1 (step E Y S P T X M C z h hC I L.fn B RB opens Z A K p m hN)).2
    have b := use E Y S P T X I L N β γ sp B RB opens Z C A _ o q₀ V V' hn fun U _ =>
      (keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × S.short.Label) => L.fn z.1 k z.2) (fun z => S.short.keyOf z.2) ∅ (hiddenSets C) (.inl U)
        (revealed T X I L.fn opens Z C A) _).2.2 (JoinSets.revealed_hashes X I T L.fn opens Z C (fun x y e => (h.profile.good x y e).1.shape) hb hl hN)
    have c := abs_sub_abs_le_abs_sub (setTerms T X I L.fn opens Z C A) (L.sizedTerms T X I opens Z C N A (K.names + o))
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

theorem sizeCalls : SizeCalls := by
  intro E _ Y S P T X I L N B RB opens Z C U n A
  have k (c) := longCalls _ L.Piece _ (fun l => L.π.Z l.1) (fun l => L.Y₀ l.1) (fun l => L.gen l.1) (fun l => L.long l.1)
    (marked X L (setSolver T X I L.fn opens Z C (.inl U) A)) n c
  refine ⟨(asking_calls N _).1 _ (fun l => L.len ⟨l.1.1, l.2⟩) (k 0).2.1, fun h hh => (asking_calls N _).2 h ((k h).2.2.2.1 ?_)⟩
  refine (Nat.one_mul h ▸ Prog.Calls.serve (k := 1) (fun x s => ?_) hh _).map
  rcases x with y | z
  · simp only [Form.sizing, noting]
    split
    · trivial
    · exact (Prog.Calls.call_one _).map
  · simp only [Form.sizing]
    split_ifs
    · trivial
    · exact ((Keyed.Proof.calls_every (a := 0) _ fun i => Prog.Calls.call_zero rfl _).mono (by simp)).map

end SeedEngine.Specified.Proof
