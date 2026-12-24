import RobustTables.Proof.Blame.ApartSign
import RobustTables.Proof.Sworn.Fits

/-! # The pair key and the mask of a dispute, from points that fit -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Parting
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {Z : Y.Cheats C} {b : Keys Y} {u u' : Sim Y C} {ε : ℝ} {d : X.Dispute}

theorem quorum_spec {β : Type} {a : p.Party → Option β} {Fit : Finset p.Party → Prop} {T : Finset p.Party} (h : 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ Fit T) :
    2 * p.f + 1 ≤ #(quorum a Fit) ∧ Fit (quorum a Fit) := by
  have e : ∃ T : Finset p.Party, 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ Fit T := ⟨T, h⟩
  rw [quorum, dif_pos e]
  exact ⟨e.choose_spec.1, e.choose_spec.2.2⟩
/-- Points of a value at zero, which honest holders send. -/
theorem filled (quorum' : Quorum) (fine : X.Fine C C' ε) {R : Type} [CommRing R] {π : Points p.Party R} (h0 : π.Slot 0) (v : R) (n y : p.Party → R)
    (hy : ∀ l ∉ C, y l = π.fill 0 C' v n l) : (2 * p.f + 1 ≤ #(univ \ C) ∧ Firm.Fits π (univ \ C) y) ∧
      ∀ T : Finset p.Party, 2 * p.f + 1 ≤ #T → Firm.Fits π T y → valueAt π 0 T y = v ∧ ∀ l ∉ C, valueAt π (π.x l) T y = y l := by
  obtain ⟨a, c⟩ := quorum' p R π C _ y fine.ok.holders.1 ((card_le_card fine.sub).trans fine.card.le) (Fitting.lies_fill π 0 fine.card.le v n) hy
  exact ⟨a, fun T hT f => ⟨(c T hT f).2 0 v (fine.card ▸ Points.shares_fill h0 _ _ _ _), fun l hl => ((c T hT f).1 l).trans (hy l hl).symm⟩⟩

variable (record : Recorded) (keeps : Keeps) (pair : OnPair) (along : Along) (tells : Tells) (quorum' : Quorum) (fine : X.Fine C C' ε) (ok : Y.Ok C)
include record keeps pair along tells quorum' fine ok in
/-- The second half of (D3) in the simulated run. -/
theorem sim_pair {N N₁ : Y.Net Z.σ} {j l : p.Party} {ψ ψ' : X.Both} {σ σ' r} (up : Upheld C' key g u) (ready : Ready u) (front : N.front = u.front)
    (named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed) (off : N.off ⊆ C) (ne : j ≠ l) (differ : ψ ≠ ψ') (meets : Meets C s(j, l))
    (one : N.signed j = some σ) (two : N.signed l = some σ') (pass : Passes u.book j (sketchText g d j l ψ) σ) (pass' : Passes u.book l (sketchText g d l j ψ') σ')
    (h : Acts C' Q key g (Ledger.network Z (.inr (.pair j l d ψ ψ')) N) u (r, N₁) u') (good : ¬ u'.Bad) :
    r = some (Fixed.masks (low g) d s(j, l)) ∧ N₁.opened s(j, l) = keysIn g s(j, l) ∧ N₁.front = N.front ∧ N₁.fixed = N.fixed ∧ N₁.off ⊆ C ∧
      u.count.2.2 + 1 ≤ u'.count.2.2 := by
  obtain ⟨n₀, h⟩ := path_clean (B := Sim.Bad) (fun x s r t e => (record p X Y C C' Q ε key g fine ok x s r t e).2.1) h good
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (up.first ready.named)
  rw [sketchText, Sym2.eq_swap] at pass'
  obtain rfl : σ = (N.signed j).getD default := by rw [one]; rfl
  obtain rfl : σ' = (N.signed l).getD default := by rw [two]; rfl
  obtain ⟨⟨a, N₂⟩, u₂, hg, e, rfl⟩ := path_bind.1 h
  obtain ⟨a₀, u₁, he, hg⟩ := path_bind.1 hg
  obtain ⟨⟨c, N₃⟩, u₃, ht, e', rfl⟩ := path_bind.1 hg
  obtain ⟨ea, rfl⟩ := Prod.mk.inj e'
  let m := Fixed.masks (low g) d s(j, l)
  let w (i : p.Party) : X.R.K × X.Both := (X.R.ptsK.fill 0 C' (keysIn g s(j, l)) (k.1.pair s(j, l)) i,
    X.R.ptsK.fill 0 C' m.1 (fun x => (k.1.mask d s(j, l) none x).1) i, X.R.ptsL.fill 0 C' m.2 (fun x => (k.1.mask d s(j, l) none x).2) i)
  obtain ⟨⟨i₁, i₂, i₃, i₄⟩, p₁, -⟩ := path_round (S := univ \ C)
    (I := fun D s => Upheld C' key g s ∧ Grows u s ∧ s.front = u.front ∧ u.count.2.2 + #D ≤ s.count.2.2) (P := fun i r => r = some (w i))
    (fun D i s r t hi hD ⟨i₁, i₂, i₃, i₄⟩ hp => by
      obtain ⟨hp, n⟩ := step_of (x := .point i j l d ψ ψ' ((N.signed j).getD default) ((N.signed l).getD default)) hp
      obtain ⟨k₁, k₂⟩ := keeps p X Y C C' Q ε key g fine ok (.inr (.point i j l d ψ ψ' ((N.signed j).getD default) ((N.signed l).getD default))) s r t trivial i₁ trivial hp
      obtain ⟨e₁, e₂⟩ := (pair p X Y C C' Q ε key g fine ok s t i₁).2 i j l d ψ ψ' _ _ r hp
      have e₄ : t.count.2.2 = s.count.2.2 + 1 := by rw [count_eq record fine ok hp]; exact count_other rfl
      exact ⟨⟨k₂.resolve_left n, grows_trans i₂ k₁, (congrArg (·.1.1) e₁.1).trans i₃, by rw [card_insert_of_notMem hD]; omega⟩,
        e₂ (mem_sdiff.1 hi).2 ne differ meets k (i₂.fixed k hk) (passes_grow i₂ pass) (passes_grow i₂ pass')⟩) he ⟨up, .refl u, rfl, by simp⟩
  obtain ⟨⟨o, T, eN⟩, -, j₁, -⟩ := sim_tell along tells fine ok ht (clean_end he n₀) i₁ (front.trans i₃.symm) (by rw [i₃]; exact named)
  have hon (i) (hi : i ∉ C) : a i = some (w i) := by
    rw [ea]; exact (if_neg fun z => hi (mem_inter.1 z).2).trans (p₁ i (by simp [hi]))
  have val (i) (hi : i ∉ C) : (a i).getD 0 = w i := by rw [hon i hi]; rfl
  have hR := fine.ok.rings.zero
  obtain ⟨⟨c₁, f₁⟩, q₁⟩ := filled quorum' fine hR.1 _ _ (fun i => ((a i).getD 0).1) fun i hi => congrArg (·.1) (val i hi)
  obtain ⟨⟨-, f₂⟩, q₂⟩ := filled quorum' fine hR.1 _ _ (fun i => ((a i).getD 0).2.1) fun i hi => congrArg (·.2.1) (val i hi)
  obtain ⟨⟨-, f₃⟩, q₃⟩ := filled quorum' fine hR.2.1 _ _ (fun i => ((a i).getD 0).2.2) fun i hi => congrArg (·.2.2) (val i hi)
  obtain ⟨big, g₁, g₂, g₃⟩ := quorum_spec (a := a) (Fit := fun T => Firm.Fits X.R.ptsK T (fun i => ((a i).getD 0).1) ∧ Firm.Fits X.R.ptsK T (fun i => ((a i).getD 0).2.1) ∧
    Firm.Fits X.R.ptsL T fun i => ((a i).getD 0).2.2) ⟨c₁, fun i hi => by rw [hon i (mem_sdiff.1 hi).2]; nofun, f₁, f₂, f₃⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  dsimp only at eN
  refine ⟨?_, ?_, by rw [eN], by rw [eN], union_subset (by rw [eN]; exact off) fun i hi => by_contra fun c =>
    (mem_filter.1 hi).2.elim (fun z => by rw [hon i c] at z; cases z) fun z => z ?_, ?_⟩
  · exact (if_neg (card_pos.1 (Nat.zero_lt_of_lt big)).ne_empty).trans (congrArg some (Prod.ext (q₂ _ big g₂).1 (q₃ _ big g₃).1))
  · exact (update_self ..).trans (q₁ _ big g₁).1
  · exact Prod.ext ((q₁ _ big g₁).2 i c).symm (Prod.ext ((q₂ _ big g₂).2 i c).symm ((q₃ _ big g₃).2 i c).symm)
  · have := j₁.count.2.2
    omega

end Parting
end RobustTables.Blame
