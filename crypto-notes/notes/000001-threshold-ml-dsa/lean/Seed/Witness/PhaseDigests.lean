import Seed.Statement.PhaseDigests
import Seed.Witness.PhaseHostFrame
/-! # The real layers: places and labels exist, Collide is small, and an honest batch reaches a final root -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Phase
open Classical Finset Seed.Phase Seed.Phase.Real
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs EK Ct Hs : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype Col] [Fintype I] [Fintype Hs] [Nonempty Hs] [Nonempty Ct]

/-- With 2N < |F|, and digests no longer than points and slices, the translation has its places and labels. -/
theorem code_exists (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (h0 : (0 : F) ∉ w.base.committee)
    (h1 : 2 * #w.base.committee < Fintype.card F) (h2 : Fintype.card Hs ≤ Fintype.card ((I → F) × (Fin k → F)))
    (h3 : Fintype.card Hs ≤ Fintype.card (Col → F)) : Nonempty (Code w.toCore Hs) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le h2
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le h3
  obtain ⟨φ, h4, h5⟩ : ∃ φ : F → F, (w.base.committee : Set F) ⊆ φ ⁻¹' ((insert 0 w.base.committee)ᶜ : Finset F) ∧
      Set.InjOn φ w.base.committee := (finite_toSet _).exists_injOn_of_encard_le (by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, card_compl,
      card_insert_of_notMem h0]
    omega)
  refine ⟨⟨φ, fun j hj => ?_, h5, fun δ => (choice ‹_›, fun _ => some (a δ)),
    fun y => ((y.2 true).map (Function.invFun a)).getD (choice ‹_›), fun δ => Function.leftInverse_invFun a.injective δ,
    b, Function.invFun b, Function.leftInverse_invFun b.injective⟩⟩
  have := h4 hj
  simp only [Set.mem_preimage, coe_compl, coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, mem_coe, not_or] at this
  exact ⟨this.2, this.1⟩

set_option exponentiation.threshold 400 in
/-- At 128 parties, 2^64 calls, 2^40 rounds and digests of 48 bytes the term is below 2^-227. -/
theorem collide_small : collide (Fin (2 ^ 384)) 128 (2 ^ 64) (2 ^ 40) ≤ 1 / 2 ^ 227 := by
  rw [collide, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

variable {Sd Cn DK : Type} [Fintype V] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Tl] [Nonempty Bs]
  [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] {kem : Kem Sd Cn EK DK Ct K}
  {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
variable (kem w) in
/-- A timely game whose decoders read true points, whose active parties hold tails, and whose KEM never fails. -/
structure Moves : Prop where
  timely : w.base.timely = true
  sizes : 2 * f < #(w.base.committee \ w.first) ∧ #w.first ≤ f ∧ 0 < w.base.T ∧
    w.base.T ≤ #(w.base.committee \ w.first) ∧ 0 ∉ w.base.committee
  streamed : ∀ M d, ∀ i ∈ M, d < #M → #(w.base.streamed M d i) = d
  kem : ∀ s m, kem.decaps (kem.keygen s).2 (kem.encaps (kem.keygen s).1 m).1 = (kem.encaps (kem.keygen s).1 m).2
  digits : Host.Reads f w.base.decDigits
  cols : ∀ y, Host.Reads f (w.base.decCol y)
  tails : Low f w.tail ∧ w.base.committee \ w.first ⊆ w.holds
variable (h : Moves kem w) {j : F} (hj : j ∈ w.base.committee \ w.first)
include h hj
/-- With a real KEM, the relayed batch ends with a final root on every draw. -/
theorem kem_batch : kPlay kem (w := w) (Host.wholeBatch KCall.act (fun _ r => r) (w.base.committee \ w.first) j)
    (fun _ _ σ => ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  refine Eq.trans (chance_of_runs (G := fun _ => True) fun y => ?_) share_true
  obtain ⟨r, a, b⟩ := Host.wholeBatch_runs (g := Real.host w y.1.1 (addressed kem y.1) y.2) (tl := w.tail)
    (emb := KCall.act) (back := fun _ r => r) (h := serveK y.1 (addressed kem y.1) y.2) (fun _ _ => ⟨rfl, rfl⟩)
    ⟨h.timely, h.sizes, fun _ => rfl, rfl, h.streamed _, fun _ _ => h.kem _ _, h.digits, h.cols,
      ⟨h.tails.1, fun _ a => if_pos (h.tails.2 a)⟩, fun _ _ => trivial⟩ hj
  exact ⟨r, a, iff_true_intro b⟩
omit hj in
theorem live_digests (y : Secrets F Bs Sd Cn EK f × Dealt w.toCore × Hashes w.toCore Hs) :
    (dHost kem y.1 y.2.1 y.2.2).Live w.tail :=
  have out : ∀ i ∉ w.base.committee, i ∉ (dHost kem y.1 y.2.1 y.2.2).act := fun _ a b => a (mem_sdiff.1 b).1
  ⟨h.timely, h.sizes, fun _ => rfl, rfl, h.streamed _, fun _ _ => h.kem _ _, h.digits, h.cols,
    ⟨h.tails.1, fun _ a => if_pos (h.tails.2 a)⟩, fun s l => by
      cases s
      case deal => exact fun i a => congrArg (y.2.2.1 <| .part ·) (if_neg fun b => out i a (erase_subset _ _ b))
      case state => exact fun i a => if_neg (out i a)
      case spread | spreadKeys => exact fun i a => congrArg (y.2.2.1 <| .slice ·) (if_neg (out i a))
      all_goals trivial⟩
/-- So it does with real digests of any length. -/
theorem digests_batch :
    dPlay kem (w := w) (Hs := Hs) (Host.wholeBatch DCall.act (fun _ r => r) (w.base.committee \ w.first) j)
    (fun _ _ σ => ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  refine Eq.trans (chance_of_runs (G := fun _ => True) fun y => ?_) share_true
  obtain ⟨r, a, b⟩ := Host.wholeBatch_runs (emb := DCall.act) (back := fun _ r => r)
    (h := serveD kem y.1 y.2.1 y.2.2) (fun _ _ => ⟨rfl, rfl⟩) (live_digests h y) hj
  exact ⟨r, a, iff_true_intro b⟩
/-- With one digest alone, a replay names a party on every draw though nobody is corrupt. -/
theorem needs_collide {d : F} (hd : d ∈ w.base.committee \ w.first) (ne : d ≠ j) :
    dPlay kem (w := w) (Hs := Unit) (Host.framing DCall.act (fun _ r => r) (w.base.committee \ w.first) d j)
    (fun _ g σ => σ.corrupt = ∅ ∧ g.Framed σ) = 1 := by
  refine Eq.trans (chance_of_runs (G := fun _ => True) fun y => ?_) share_true
  obtain ⟨r, a, b⟩ := Host.framing_runs (emb := DCall.act) (back := fun _ r => r) (h := serveD kem y.1 y.2.1 y.2.2)
    (live_digests h y) (fun _ _ => rfl) hd hj ne (fun _ _ => ⟨rfl, rfl⟩)
    fun _ => ⟨fun _ a => if_neg fun b => a (mem_sdiff.1 b).1, trivial, trivial⟩
  exact ⟨r, a, iff_true_intro b⟩
end Seed.Witness.Phase
