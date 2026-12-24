import MoulinCores.Proof.Wire.Pads.Cells
import MoulinCores.Proof.Wire.Sums
import SeedEngine.Proof.Pads

/-! # One message under pads: an entry is uniform unless it completes its sum -/
noncomputable section
namespace MoulinCores.Wire.Pads
open Common Common.KeyOnly SeedEngine SeedEngine.Proof MoulinCores.Wire.Sums Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β γ : Type}

theorem coupled_of_law {μ : PMF α} {μ' : PMF β} (f : α → γ) (g : β → γ)
    (h : ∀ G : γ → ℝ≥0∞, mean μ (fun a => G (f a)) = mean μ' fun b => G (g b)) : Coupled (fun a b => f a = g b) 1 0 μ μ' :=
  fun F F' _ hF => by
    rw [one_mul, add_zero]
    calc mean μ F ≤ mean μ fun a => ⨅ (b) (_ : f a = g b), F' b := mean_mono _ fun a _ => le_iInf₂ fun b e => hF a b e
      _ = mean μ' fun b => ⨅ (b') (_ : g b = g b'), F' b' := h fun c => ⨅ (b) (_ : c = g b), F' b
      _ ≤ mean μ' F' := mean_mono _ fun b _ => iInf₂_le (f := fun b' (_ : g b = g b') => F' b') b rfl
theorem map_signed {A : Type} [AddCommGroup A] (φ : A →+ A) (j i : p.Party) (x : A) : φ (signed j i x) = signed j i (φ x) := by
  unfold signed; split_ifs <;> simp

theorem message_law {c : p.Crew} {j : p.Party} (hj : j ∈ p.signers c) (l : Label) (W : Finset p.Party)
    (old : Sym2 p.Party → Option (l.Msg R)) (t rst : Finset p.Party → l.Msg R) (fresh : ∀ i, i ∉ W → old s(j, i) = none)
    (done : ∀ O, j ∈ O → (O \ C).erase j ⊆ W → ∀ ω : Sym2 p.Party → l.Msg R,
      Sums.entry c O l (t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i)))) = Sums.entry c O l (rst O))
    (g : l.Msg R → ℝ≥0∞) :
    mean (unif (Sym2 p.Party → l.Msg R))
        (fun ω => g (l.gather c j fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i))))) =
      mean (unif (l.Msg R)) fun u => g (l.gather c j fun O => if (O \ C).erase j ⊆ W then rst O else u) := by
  let I : Finset (Finset p.Party) := {O | j ∈ O ∧ ¬ (O \ C).erase j ⊆ W}
  have pick (O : Finset p.Party) : ∃ i, O ∈ I → i ∈ (O \ C).erase j ∧ i ∉ W := by
    by_cases h : O ∈ I
    · obtain ⟨i, a, b⟩ := not_subset.1 (mem_filter.1 h).2.2
      exact ⟨i, fun _ => ⟨a, b⟩⟩
    · exact ⟨j, fun k => (h k).elim⟩
  choose i₀ hi₀ using pick
  let x (O : Finset p.Party) (ω : Sym2 p.Party → l.Msg R) := t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i)))
  let base : l.Msg R := ∑ O with j ∈ O ∧ (O \ C).erase j ⊆ W, Sums.entry c O l (rst O)
  let Q (u : l.Msg R) : l.Msg R := ∑ O ∈ I, Sums.entry c O l u
  have parts (y : Finset p.Party → l.Msg R) (h : ∀ O, j ∈ O → (O \ C).erase j ⊆ W → Sums.entry c O l (y O) = Sums.entry c O l (rst O)) :
      l.gather c j y = base + ∑ O ∈ I, Sums.entry c O l (y O) := by
    rw [gather_eq hj, ← sum_filter_add_sum_filter_not _ fun O => (O \ C).erase j ⊆ W, filter_filter, filter_filter]
    exact congrArg (· + _) (sum_congr rfl fun O k => h O (mem_filter.1 k).2.1 (mem_filter.1 k).2.2)
  have left (ω) : l.gather c j (fun O => x O ω) = base + ∑ O ∈ I, Sums.entry c O l (x O ω) := parts _ fun O a b => done O a b ω
  have right (u) : l.gather c j (fun O => if (O \ C).erase j ⊆ W then rst O else u) = base + Q u :=
    (parts _ fun O _ b => by rw [if_pos b]).trans
      (congrArg _ (sum_congr rfl fun O k => by rw [if_neg (mem_filter.1 k).2.2]))
  let d (δ : l.Msg R) (s : Sym2 p.Party) : l.Msg R := ∑ O ∈ I, if s = s(j, i₀ O) then signed j (i₀ O) (Sums.entry c O l δ) else 0
  have ed (δ s) {O} (k : O ∈ I) : Sums.entry c O l (d δ s) = if s = s(j, i₀ O) then signed j (i₀ O) (Sums.entry c O l δ) else 0 := by
    rw [map_sum, sum_eq_single_of_mem O k fun O' _ ne => ?_]
    · split_ifs
      · rw [map_signed, entry_entry, if_pos rfl]
      · exact map_zero _
    · split_ifs
      · rw [map_signed, entry_entry, if_neg ne.symm, Pad.signed_zero]
      · exact map_zero _
  have moves (δ ω) {O} (k : O ∈ I) : Sums.entry c O l (x O (ω + d δ)) = Sums.entry c O l (x O ω) + Sums.entry c O l δ := by
    have one (i) (hi : i ∈ (O \ C).erase j) : Sums.entry c O l (signed j i ((old s(j, i)).getD ((ω + d δ) s(j, i)))) =
        Sums.entry c O l (signed j i ((old s(j, i)).getD (ω s(j, i)))) + if i = i₀ O then Sums.entry c O l δ else 0 := by
      rcases e : old s(j, i) with _ | v
      · rw [Option.getD_none, Option.getD_none, Pi.add_apply, Pad.signed_add, map_add, map_signed _ j i (d δ _), ed δ _ k]
        by_cases a : i = i₀ O
        · rw [if_pos (by rw [a]), if_pos a, a, Pad.signed_signed]
        · rw [if_neg fun k => a (Sym2.congr_right.1 k), if_neg a, Pad.signed_zero]
      · have ne : i ≠ i₀ O := fun a => by rw [a, fresh _ (hi₀ O k).2] at e; cases e
        rw [if_neg ne, add_zero]; rfl
    simp only [x, map_add, map_sum]
    rw [sum_congr rfl one, sum_add_distrib, sum_ite_eq', if_pos (hi₀ O k).1, add_assoc]
  have fixed (ω δ) : ∑ O ∈ I, Sums.entry c O l (x O ω) + Q δ = Q (∑ O ∈ I, Sums.entry c O l (x O ω) + δ) := by
    simp only [Q, map_add, sum_add_distrib, map_sum, entry_entry]
    exact congrArg (· + _) (sum_congr rfl fun O k => by rw [sum_ite_eq, if_pos k])
  have one (δ) : mean (unif (Sym2 p.Party → l.Msg R)) (fun ω => g (l.gather c j fun O => x O ω)) =
      mean (unif (Sym2 p.Party → l.Msg R)) fun ω => g (base + Q (∑ O ∈ I, Sums.entry c O l (x O ω) + δ)) := by
    rw [← mean_unif_equiv (Equiv.addRight (d δ))]
    refine mean_congr _ fun ω _ => congrArg g ?_
    rw [Equiv.coe_addRight, left, ← fixed, sum_congr rfl fun O k => moves δ ω k, sum_add_distrib]
  show mean _ (fun ω => g (l.gather c j fun O => x O ω)) = _
  simp only [right]
  rw [← mean_const (unif (l.Msg R)) (mean _ fun ω => g (l.gather c j fun O => x O ω)), mean_congr _ fun δ _ => one δ, mean_comm,
    ← mean_const (unif (Sym2 p.Party → l.Msg R)) (mean (unif (l.Msg R)) fun u => g (base + Q u))]
  exact mean_congr _ fun ω _ => mean_unif_equiv (Equiv.addLeft _) fun u => g (base + Q u)

/-- The message before wrap and lock, on the pads `w`. -/
def plain (C C' : Finset p.Party) (J : Job R) (sχ : R.Secrets × R.Weights) (j : p.Party) (l : Label) (w : Sym2 p.Party → l.Msg R) : l.Msg R :=
  l.gather J.setting.crew j fun O => term C' J.setting J.values (J.noise j) sχ j l O + ∑ i ∈ (O \ C).erase j, signed j i (w s(j, i))
theorem plain_congr (J : Job R) (sχ j l) {w w' : Sym2 p.Party → l.Msg R} (h : ∀ s, j ∈ s → w s = w' s) :
    plain C C' J sχ j l w = plain C C' J sχ j l w' := by
  have e (i : p.Party) : w s(j, i) = w' s(j, i) := h _ (Sym2.mem_mk_left _ _)
  simp only [plain, e]
/-- The completing entry. -/
theorem completes {ε : ℝ} (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (J : Job R) (hl : J.setting.lead = J.fixed.lead)
    (sχ : R.Secrets × R.Weights) (l : Label) {O : Finset p.Party} {j : p.Party} (hj : j ∈ O \ C) (w : Sym2 p.Party → l.Msg R)
    (sent : p.Party → l.Msg R) (hs : ∀ i ∈ (O \ C).erase j, i ∈ p.signers J.setting.crew ∧ sent i = plain C C' J sχ i l w) :
    Sums.entry J.setting.crew O l (term C' J.setting J.values (J.noise j) sχ j l O + ∑ i ∈ (O \ C).erase j, signed j i (w s(j, i))) =
      Sums.entry J.setting.crew O l (J.total C C' sχ l - ∑ i ∈ O ∩ C, term C' J.setting 0 0 sχ i l O - ∑ i ∈ (O \ C).erase j, sent i) := by
  let y (i : p.Party) := term C' J.setting J.values (J.noise i) sχ i l O + ∑ k ∈ (O \ C).erase i, signed i k (w s(i, k))
  have a : Sums.entry J.setting.crew O l (∑ i ∈ (O \ C).erase j, sent i) = Sums.entry J.setting.crew O l (∑ i ∈ (O \ C).erase j, y i) := by
    rw [map_sum, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(hs i hi).2, plain, entry_gather (hs i hi).1 (mem_sdiff.1 (mem_of_mem_erase hi)).1]
  have b : y j + ∑ i ∈ (O \ C).erase j, y i = ∑ i ∈ O \ C, term C' J.setting J.values (J.noise i) sχ i l O := by
    rw [add_sum_erase _ _ hj, sum_add_distrib, Pad.sum_signed, add_zero]
  show Sums.entry J.setting.crew O l (y j) = _
  rw [map_sub, map_sub, a, ← sum_terms J hp hR hC hf hl, ← b, map_add _ (y j + _), map_add _ (y j)]
  abel

end MoulinCores.Wire.Pads
