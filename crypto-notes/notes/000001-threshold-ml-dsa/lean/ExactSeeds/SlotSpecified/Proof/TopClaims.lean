import ExactSeeds.SlotSpecified.Proof.TopReduces
import ExactSeeds.SlotBatch.Proof.Joined.Final
import ExactSeeds.SlotBatch.Proof.Joined.DesignWhole
/-! # From both set-ups down to the stock signer and to the figure at the design -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Common.Regularity Suite Fips204
open SlotRuns (Engine)
open SeedEngine.Specified (Sizes price)
open SeedEngine.Setup.Setting (Serves idealWith)
open ExactSeeds.Joined.Specified.Proof (small_terms price_eq)

/-- The parties send no message of the set-up that the forger does not send. -/
def SetupCalls : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
  (B : Type) (RB : B → Type) (C : Finset G.H) (A : Attacker Z P RB) (o : B → Bool) (q : ℕ) cap strong,
  A.Calls (fun | .setup (.inl c) => o c | _ => false) q → (whole H C cap strong A).Calls (fun | .inl (.inl c) => o c | _ => false) q

/-- A bound on the ideal step of the set-up gives the bound for both set-ups. -/
theorem bounded_of (hs : SetupCalls) {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} (ok : P.Ok)
    {H : Bytes → Out} {C : Finset G.H} {cap strong} {T : Serves S.E Z.top.short P} {F : P.Dg → Z.top.short.Fn}
    {good : {B : Type} → {RB : B → Type} → Attacker Z P RB → Prop}
    {rest : {B : Type} → {RB : B → Type} → (B → Option (P.Id × P.H × P.Terms)) → P.Simulator B RB → Attacker Z P RB → ℝ}
    (h : ∀ (B : Type) (RB : B → Type) opens (V : P.Simulator B RB) A, good A →
      (idealWith opens V).Pr (keyed H C cap strong T F A) ≤ |seedTerms H C cap strong T F opens V A| + rest opens V A) :
    Bounded H C cap strong T F good rest := by
  refine ⟨fun W D A q q' g hq hq' => ?_, fun D A d q g hd hq => ?_⟩
  · have a := SeedEngine.Specified.Proof.Join.from_fresh T S.X (filling Z.fill₀) SeedEngine.Setup.fromFresh ok F D
      (A := whole H C cap strong A) (q := q) (q' := q')
      ((hs H Γ G S Z P _ _ C A (fun | .inl (.hash _) => true | _ => false) q cap strong (hq.of_le fun c k => by
        cases c
        case setup c => rcases c with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact k
        all_goals exact k)).of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) k <;> exact k))
      ((hs H Γ G S Z P _ _ C A Sum.isRight q' cap strong (hq'.of_le fun c k => by
        cases c
        case setup c => rcases c with (_ | _) | _ <;> exact k
        all_goals exact k)).of_le (by rintro (((_ | _) | _) | _) k <;> exact k))
    have b := h _ _ (SeedEngine.Setup.Setting.freshOpens D) (SeedEngine.Setup.Setting.freshSimulator D) A g
    unfold onKem keyed at *
    linarith
  · have a := SeedEngine.Specified.Proof.Join.from_dealer T S.X (filling Z.fill₀) SeedEngine.Specified.dealerFresh ok F D
      (A := whole H C cap strong A) (d := d) (q := q)
      ((hs H Γ G S Z P _ _ C A _ d cap strong (hd.of_le fun c k => by
        cases c
        case setup c => rcases c with _ | _ <;> exact k
        all_goals exact k)).of_le (by rintro ((_ | _) | _) k <;> exact k))
      ((hs H Γ G S Z P _ _ C A _ q cap strong (hq.of_le fun c k => by
        cases c
        case setup c => rcases c with _ | _ <;> exact k
        all_goals exact k)).of_le (by rintro ((_ | _) | _) k <;> exact k))
    have b := h _ _ SeedEngine.Specified.Dealing.Post.opens (SeedEngine.Specified.dealtSimulator D) A g
    unfold onDealer keyed at *
    linarith

theorem unforgeable_of (hr : Reduces) (hc : Counted) (hs : SetupCalls) : Unforgeable := by
  intro H E Γ G S h Z P T F C Q L r t β z η ε strong m n ok fits few steps cost terms small W U stock
  refine ⟨bounded_of hs ok fun B RB opens V A keeps => ?_, fun B RB opens V A => online_asks W U L Q _ (bounded W Γ _ C Q _)⟩
  have u := Joined.Proof.unforgeable H E Γ G S.J h C Q L z.k (toOne T F opens V H C r A) (more n) ε
    ⟨fun M => (fits.batches M).1, fits.runs.1, (hc H Γ G S Z P B RB C A m n t keeps).2.2 T F opens V r, terms⟩ small
  refine (hr H E Γ G S Z P T F B RB opens V C Q r t β z η strong A m n fits keeps few steps cost).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  cases strong
  · have := u.1
    simp only [Bool.false_eq_true, if_false]
    linarith
  · have := u.2.1
    simp only [if_true]
    linarith

theorem atDesign_of (hr : Reduces) (hc : Counted) (hs : SetupCalls) (hd : Joined.AtDesign) : AtDesign := by
  intro X Γ G S h Z P T F C strong brief Q l l' r t β z m n pre solver ok fits sized few hQ W U real hard premises
  obtain ⟨hk, short, ha, most, hη⟩ := sized.numbers
  have one {B : Type} {RB : B → Type} (opens) (V : P.Simulator B RB) (A : Attacker Z P RB) (keeps : Keeps A m n t) :=
    hd X Γ G S.J h C strong brief Q l' (toOne T F opens V X.out C r A) (more n) pre solver (fun M => hk ▸ (fits.batches M).1)
      (hk ▸ fits.runs.1) ((hc X.out Γ G S Z P B RB C A m n t keeps).2.2 T F opens V r) sized.runs.1 hQ
  refine ⟨bounded_of hs ok fun B RB opens V A keeps => ?_, fun B RB opens V A keeps => (one opens V A keeps).2⟩
  have cost (M : Mat) : reading Z M z n t ≤ 1 / 2 ^ 127 := by
    obtain ⟨paired, -, cap, reads, refused, fresh, first, sets⟩ := sized.batches M
    obtain ⟨a, b, c, d⟩ := small_terms (Y := Z.Y M) (N := raw n.batch) (p := n.batch.hashes) paired.digest ha most hη
      (typed_eq _ ▸ cap) reads refused fresh first sets
    rw [typed_eq] at b
    have e := sized.runs.2
    have f : (1 : ℝ) / 2 ^ 131 + (1 / 2 ^ 129 + 1 / 2 ^ 200) + 1 / 2 ^ 200 + 1 / 2 ^ 150 + 1 / 2 ^ 129 ≤ 1 / 2 ^ 127 := by norm_num
    exact (add_le_add (add_le_add (add_le_add (add_le_add a b) c) d) e).trans f
  have gen : price Z.Y₀ S.X z (raw m) m.hashes (allReads G m n t β) ≤ machinery brief + 1 / 2 ^ 128 := by
    obtain ⟨paired, rings, cap, reads, refused, fresh, first, sets⟩ := sized.keys.1
    obtain ⟨a, b, c, -⟩ := small_terms (Y := Z.Y₀) (N := raw m) (p := m.hashes) paired.digest ha most hη
      (typed_eq _ ▸ cap) reads refused fresh first sets
    have d := Joined.Proof.keys_figure paired (SeedEngine.Proof.rings_mono fits.keys.1.rings.2.2.1 rings) cap brief short
    have f : 2 * ((1 : ℝ) / 2 ^ 131) + (1 / 2 ^ 129 + 1 / 2 ^ 200) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 128 := by norm_num
    rw [price_eq, hk, fits.keys.2.2]
    rw [typed_eq] at b ⊢
    linarith
  have calls : n.batch.hashes + n.hashes ≤ 2 ^ 129 := by
    have a : n.batch.hashes + n.batch.steps ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) (sized.batches 0).2.2.1.1
    have b : n.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) (sized.runs.1.batches 0).2.2.2.1
    omega
  have seed : ((n.batch.hashes + n.hashes : ℕ) : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 127 := by
    have : ((n.batch.hashes + n.hashes : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast calls
    calc _ ≤ (2 : ℝ) ^ 129 / 2 ^ 256 := div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by norm_num
  refine (hr X.out _ Γ G S Z P T F B RB opens V C Q r t β z _ strong A m n fits keeps few sized.keys.2 cost).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (add_le_add gen (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have e : (World.plain X.out (matrixOf X.G .least)).Pr (game S.J X.out (matrixOf X.G .least) C Q strong
      (toOne T F opens V X.out C r A)) ≤ machinery brief + 1.07 * (hard (real opens V A) + premises + 1 / 2 ^ 123) := (one opens V A keeps).1
  have f : (1 : ℝ) / 2 ^ 127 + 1 / 2 ^ 127 = 1 / 2 ^ 126 := by norm_num
  linarith
end ExactSeeds.SlotBatch.Joined.Specified.Proof
