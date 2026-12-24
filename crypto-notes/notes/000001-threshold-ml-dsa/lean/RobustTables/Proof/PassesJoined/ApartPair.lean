import RobustTables.Proof.PassesJoined.ApartSign
import RobustTables.Proof.Blame.Quorum

/-! # The pair key and the mask of a dispute, from points that fit -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame (mem_path)
open RobustTables.Blame.Parting (path_clean clean_end path_round quorum_spec filled)
namespace Parting
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {b : Keys J.Y} {u u' : Sim J C} {ε : ℝ}
variable {d : X.Dispute}
variable (record : Recorded) (keeps : Keeps) (pair : OnPair) (along : Along) (tells : Tells) (fine : X.Fine C U.1 ε) (ok : J.Ok C)
include record keeps pair along tells fine ok in
/-- The second half of (D3) in the simulated run. -/
theorem sim_pair {N N₁ : J.Net Z.σ} {j l : p.Party} {ψ ψ' : X.Both} {σ σ' r} (up : Upheld U w key g u) (ready : Ready u) (front : N.front = u.front)
    (named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed) (begun : ∀ n ∈ N.begun, u.board.offers n ≠ none) (off : N.off ⊆ C) (ne : j ≠ l) (differ : ψ ≠ ψ') (meets : Meets C s(j, l))
    (one : N.signed j = some σ) (two : N.signed l = some σ') (pass : Blame.Passes u.book j (sketchText g d j l ψ) σ) (pass' : Blame.Passes u.book l (sketchText g d l j ψ') σ')
    (h : Acts U w Q key g (Knit.network Z (.inr (.pair j l d ψ ψ')) N) u (r, N₁) u') (good : ¬ u'.Bad) :
    r = some (Fixed.masks (low g) d s(j, l)) ∧ N₁.opened s(j, l) = keysIn g s(j, l) ∧ Same N N₁ ∧ N₁.off ⊆ C ∧
      u.count.2.2 + 1 ≤ u'.count.2.2 := by
  obtain ⟨n₀, h⟩ := path_clean (B := Sim.Bad) (fun x s r t e => (record p X J C U w Q ε key g fine ok x s r t e).2.1) h good
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (up.first ready.named).1
  rw [sketchText, Sym2.eq_swap] at pass'
  obtain rfl : σ = (N.signed j).getD default := by rw [one]; rfl
  obtain rfl : σ' = (N.signed l).getD default := by rw [two]; rfl
  obtain ⟨⟨a, N₂⟩, u₂, hg, e, rfl⟩ := path_bind.1 h
  obtain ⟨a₀, u₁, he, hg⟩ := path_bind.1 hg
  obtain ⟨⟨c, N₃⟩, u₃, ht, e', rfl⟩ := path_bind.1 hg
  obtain ⟨ea, rfl⟩ := Prod.mk.inj e'
  let m := Fixed.masks (low g) d s(j, l)
  let w' (i : p.Party) : X.R.K × X.Both := (X.R.ptsK.fill 0 U.1 (keysIn g s(j, l)) (k.1.pair s(j, l)) i,
    X.R.ptsK.fill 0 U.1 m.1 (fun x => (k.1.mask d s(j, l) none x).1) i, X.R.ptsL.fill 0 U.1 m.2 (fun x => (k.1.mask d s(j, l) none x).2) i)
  obtain ⟨⟨i₁, i₂, i₃, i₄⟩, p₁, -⟩ := path_round (S := univ \ C)
    (I := fun D s => Upheld U w key g s ∧ Grows u s ∧ s.front = u.front ∧ u.count.2.2 + #D ≤ s.count.2.2) (P := fun i r => r = some (w' i))
    (fun D i s r t hi hD ⟨i₁, i₂, i₃, i₄⟩ hp => by
      obtain ⟨hp, n⟩ := step_of (x := .point i j l d ψ ψ' ((N.signed j).getD default) ((N.signed l).getD default)) hp
      obtain ⟨k₁, k₂⟩ := keeps p X J C U w Q ε key g fine ok (.inr (.point i j l d ψ ψ' ((N.signed j).getD default) ((N.signed l).getD default))) s r t trivial i₁ trivial hp
      obtain ⟨e₁, e₂⟩ := (pair p X J C U w Q ε key g fine ok s t i₁).2 i j l d ψ ψ' _ _ r hp
      have e₄ : t.count.2.2 = s.count.2.2 + 1 := by rw [count_eq record fine ok hp]; exact count_other rfl
      exact ⟨⟨k₂.resolve_left n, grows_trans i₂ k₁, (congrArg (·.1.1.front) e₁.1).trans i₃, by rw [card_insert_of_notMem hD]; omega⟩,
        e₂ (mem_sdiff.1 hi).2 ne differ meets k (i₂.fixed k hk) (passes_grow i₂ pass) (passes_grow i₂ pass')⟩) he ⟨up, grows_refl u, rfl, by simp⟩
  obtain ⟨⟨o, T, eN⟩, -, j₁, -⟩ := sim_tell along tells fine ok ht (clean_end he n₀) i₁ (front.trans i₃.symm) (by rw [i₃]; exact named) fun n hn => offers_grow up i₁ i₂ (begun n hn)
  have hon (i) (hi : i ∉ C) : a i = some (w' i) := by
    rw [ea]; exact (if_neg fun z => hi (mem_inter.1 z).2).trans (p₁ i (by simp [hi]))
  have val (i) (hi : i ∉ C) : (a i).getD 0 = w' i := by rw [hon i hi]; rfl
  have hR := fine.ok.rings.zero
  obtain ⟨⟨c₁, f₁⟩, q₁⟩ := filled Blame.quorum' fine hR.1 _ _ (fun i => ((a i).getD 0).1) fun i hi => congrArg (·.1) (val i hi)
  obtain ⟨⟨-, f₂⟩, q₂⟩ := filled Blame.quorum' fine hR.1 _ _ (fun i => ((a i).getD 0).2.1) fun i hi => congrArg (·.2.1) (val i hi)
  obtain ⟨⟨-, f₃⟩, q₃⟩ := filled Blame.quorum' fine hR.2.1 _ _ (fun i => ((a i).getD 0).2.2) fun i hi => congrArg (·.2.2) (val i hi)
  obtain ⟨big, g₁, g₂, g₃⟩ := quorum_spec (a := a) (Fit := fun T => Firm.Fits X.R.ptsK T (fun i => ((a i).getD 0).1) ∧ Firm.Fits X.R.ptsK T (fun i => ((a i).getD 0).2.1) ∧
    Firm.Fits X.R.ptsL T fun i => ((a i).getD 0).2.2) ⟨c₁, fun i hi => by rw [hon i (mem_sdiff.1 hi).2]; nofun, f₁, f₂, f₃⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  dsimp only at eN
  refine ⟨?_, ?_, by rw [eN]; exact ⟨rfl, rfl, rfl, rfl⟩, union_subset (by rw [eN]; exact off) fun i hi => by_contra fun c =>
    (mem_filter.1 hi).2.elim (fun z => by rw [hon i c] at z; cases z) fun z => z ?_, ?_⟩
  · exact (if_neg (card_pos.1 (Nat.zero_lt_of_lt big)).ne_empty).trans (congrArg some (Prod.ext (q₂ _ big g₂).1 (q₃ _ big g₃).1))
  · exact (update_self ..).trans (q₁ _ big g₁).1
  · exact Prod.ext ((q₁ _ big g₁).2 i c).symm (Prod.ext ((q₂ _ big g₂).2 i c).symm ((q₃ _ big g₃).2 i c).symm)
  · have := j₁.count.2.2
    omega

end Parting

end RobustTables.Passes.Onward
