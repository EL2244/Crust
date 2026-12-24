import ExactSeeds.SlotSpecified.Statement.Further
import ExactSeeds.SlotSpecified.Proof.Moved
import ExactSeeds.SlotSpecified.Proof.CountWhole
import ExactSeeds.SlotSpecified.Proof.Closed
import ExactSeeds.SlotBatch.Proof.Joined.RelabelTools
import ExactSeeds.SlotBatch.Proof.Joined.KeysApproved
import ExactSeeds.SlotBatch.Proof.Joined.WrittenDesign
import SeedEngine.Setup.Main
/-! # Approvals, the written draw and figures -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Common.Regularity Suite Fips204
open SlotRuns (Engine)
open SlotRuns.Proof.Approval (Fair)
open SeedEngine.Specified (Sizes price dealtCost dealtTerms)
open SeedEngine.Setup.Setting (reorder unhedged)
open ExactSeeds.Proof (leaves_all leaves_then leaves_map leaves_serve leaves_mono exists_honest)
open Joined.Proof (AllFair fair_rules fair_host)
open ExactSeeds.Joined.Specified.Proof (small_terms price_eq)

section Fair
variable {Γ : Profile} {G : Engine Γ} {H : Bytes → Out} {C : Finset G.H} {Q : Type} {R : Q → Type}
/-- A step of the parties under a key keeps the facts on approvals. -/
theorem fair_on {J : Setup Γ G} {pk key} (lift) (read : J.State → G.H → G.Sight → Prog Q R G.Streams) (x : J.Calls) {st : J.State}
    (h : AllFair st) : Leaves (fun y => AllFair y.2) (Setup.hostOn lift H C pk key read x st) := by
  have K (i) : SlotRuns.Proof.Approval.Keeps (Fair i) (Setup.sideOn lift H C pk key read st i) :=
    ⟨fun x _ f => Joined.Proof.Keys.leaves_via _ (fair_rules i _ x f), fun _ _ _ _ f => leaves_then fun _ => f,
      fun _ _ _ _ _ f => leaves_then fun _ => f, fun _ _ _ _ _ f => leaves_then fun _ => f,
      fun _ _ _ _ _ f => leaves_then fun _ => f⟩
  rcases x with x | x
  · exact Joined.Proof.Keys.leaves_via _ (fair_host _ st h)
  cases x
  case run i r =>
    simp only [Setup.hostOn]
    cases Setup.own _ r
    · exact h
    · simp only [Option.elim]
      split_ifs
      exacts [leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f, h]
  case approved i n z => exact leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f
  case reply i n e z => exact leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f
  all_goals exact Joined.Proof.Keys.leaves_via _ (fair_host _ st h)
variable {S : Suite Γ G} {Z : Paging S} {kid : S.Kid}
theorem fair_asking (key) (y : kid.J.Ask) {st : kid.J.State} (h : AllFair st) :
    Leaves (fun r => AllFair r.2) (asking H C kid key (.inr y) st) := by
  have step (x : kid.J.Calls) := fair_on (H := H) (C := C) (pk := kid.pk) (key := key) (fun c => call (R := Needs.Ans kid) (.inl c)) (gathers kid) x h
  cases y
  case fix => exact step (.inr (.fix (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0))
  all_goals exact step _
theorem fair_tenant (hash under key) (x : Under Z (mat kid)) {w : Lodger kid} (h : AllFair w.1) :
    Leaves (fun r => AllFair r.2.1) (tenant (Q := Q) (R := R) Z H C kid hash under key x w) := by
  cases x <;> simp only [tenant]
  case draw => exact leaves_map (Joined.Proof.Label.leaves_serve_result (fair_asking key _ h) _ _) fun _ f => f
  case ask => exact leaves_map (Joined.Proof.Label.leaves_serve_result (fair_asking key _ h) _ _) fun _ f => f
  all_goals exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => h
end Fair

theorem approved : Approved := by
  intro H Γ G S Z P B RB C Q R up under α A V hC
  refine leaves_mono (leaves_serve (I := fun s : S.Memory × ((kid : S.Kid) → Store Z kid) => ∀ kid, AllFair (s.2 kid).1.1)
    (fun c s h => CountWhole.parties_leaves (I := fun w : (kid : S.Kid) → Store Z kid => ∀ kid, AllFair (w kid).1.1)
      (fun kid key x w i => ?_) c h) A fun _ _ _ hx => absurd hx List.not_mem_nil) ?_
  · refine leaves_map (leaves_map (P := fun y => AllFair y.1.2.1) (P' := fun y => AllFair y.2.1.1)
      (Joined.Proof.Label.leaves_serve_result (fair_tenant _ _ key x (i kid)) _ _) fun _ f => f) fun y f kid' => ?_
    by_cases e : kid' = kid
    · subst e; simpa only [update_self] using f
    · simpa only [update_of_ne e] using i kid'
  · rintro y f kid m ⟨r, rfl, sub, card, ran, -⟩
    refine ⟨r.S, card, fun j hj hc => ?_, exists_honest hC (by have := V.approvers; omega)⟩
    obtain ⟨x, ⟨u, hu, rfl⟩, e⟩ := ran j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
    rw [← e] at hj ⊢
    exact (f kid j u hu).2 hj

theorem setUpAtSize : SetUpAtSize := by
  intro H Γ G S Z P T F C cap strong ok rest hK hD b
  refine ⟨fun W D A g hn hN hf hF hq => ?_, fun D A g hF hd hq => ?_⟩
  · have a := b.1 W D A (2 ^ 128) (2 ^ 128) g (hq.of_le fun c k => by
        cases c
        case setup c => rcases c with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> first | rfl | cases k
        all_goals cases k) (hq.of_le fun c k => by
        cases c
        case setup c => rcases c with (_ | _) | _ <;> first | rfl | cases k
        all_goals cases k)
    have s := SeedEngine.Setup.atSize P W (unhedged D ((keyed H C cap strong T F A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
    have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
    have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
    have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 ≤ 1 / 2 ^ 124 := by norm_num
    rw [hF, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_ofNat] at a
    linarith
  · have a := b.2 D A _ _ g hd hq
    have f : (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 319 := by norm_num
    rw [dealtCost, hF, hD, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_pow 2 64, Nat.cast_ofNat] at a
    generalize dealtTerms D _ _ = t at a ⊢
    linarith

theorem writtenAtDesign_of (hr : Reduces) (hc : Counted) (hs : SetupCalls) : WrittenAtDesign := by
  intro X Γ G S h Z P T F C strong brief Q l l' r t β z m n pre solver ok fits sized few hQ
  unfold Reaches
  intro W U real hard premises rest
  obtain ⟨hk, short, ha, most, hη⟩ := sized.numbers
  have one {B : Type} {RB : B → Type} (opens) (V : P.Simulator B RB) (A : Attacker Z P RB) (keeps : Keeps A m n t) :=
    Joined.Proof.writtenAtDesign X Γ G S.J h C strong brief Q l' (toOne T F opens V X.out C r A) (more n) pre solver
      (fun M => hk ▸ (fits.batches M).1) (hk ▸ fits.runs.1) ((hc X.out Γ G S Z P B RB C A m n t keeps).2.2 T F opens V r) sized.runs.1 hQ
  suffices b : Bounded X.out C Q strong T F (Keeps · m n t) @rest from
    ⟨b, fun hK hD => setUpAtSize _ Γ G S Z P T F C Q strong _ _ hK hD b, fun B RB opens V A keeps => (one opens V A keeps).2⟩
  refine bounded_of hs ok fun B RB opens V A keeps => ?_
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
  have e : (World.plain X.out (matrixOf X.G .least)).Pr (game S.J X.out (matrixOf X.G .least) C Q strong
      (toOne T F opens V X.out C r A)) ≤ machinery brief + 1.07 * (hard (real opens V A) + premises + 1 / 2 ^ 123) := (one opens V A keeps).1
  have same (x y : ℝ) : machinery brief + 1 / 2 ^ 128 + x * (machinery brief + 1 / 2 ^ 126 + 1.07 * (y + 1 / 2 ^ 123)) =
      computed brief x + x * (1.07 * y) := by
    unfold computed
    ring
  rw [add_assoc]
  refine add_le_add le_rfl (le_of_le_of_eq (add_le_add gen (mul_le_mul_of_nonneg_left ?_ (by positivity))) (same _ _))
  have f : (1 : ℝ) / 2 ^ 127 + 1 / 2 ^ 127 = 1 / 2 ^ 126 := by norm_num
  linarith
theorem writtenDeployed_of (hd : WrittenAtDesign) : WrittenDeployed := by
  intro X Γ I strong brief Q l l' r t β z m n pre solver ok fits sized few hQ D U within I'
  obtain ⟨ok', f, -, -, sizes⟩ := deploys _ Γ I z ok fits D U within
  exact ⟨fun A => Prep.Proof.deals _ _ (f.batches A).1.design, hd X Γ _ I'.S _ I'.Z I'.P I'.T I'.F _ strong brief Q l l' r t β z m n pre
    solver ok' f (sizes _ _ _ _ _ _ _ sized) few hQ⟩
theorem writtenAtDesign : WrittenAtDesign := writtenAtDesign_of reduces counted setupCalls
theorem writtenDeployed : WrittenDeployed := writtenDeployed_of writtenAtDesign
theorem factor : Factor := by
  unfold Factor computed machinery
  norm_num
end ExactSeeds.SlotBatch.Joined.Specified.Proof
