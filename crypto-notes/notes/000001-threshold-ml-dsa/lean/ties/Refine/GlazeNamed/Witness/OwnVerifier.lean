import Refine.GlazeNamed.Proof.InBytes
import Refine.GlazeNamed.Argument.Same
import Refine.GlazeNamed.Argument.Witness.Exact
/-! # One hash for the signers and the crate's verifier -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Dig fixed)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Reader
variable {Y : Setup}

theorem labels_apart {G : Game} (K : Argument.Naming G) (z : Ora₃ G) (n : ℕ) (k) : labels k ≠ ((Argument.streamsOf K z).getD n default).1 := by
  have all : ∀ l ∈ ["", "glaze-proof/leaf", "glaze-proof/node", "glaze-proof/block", "glaze-proof/block-commitment", "glaze-proof/attempt-leaf",
    "glaze-proof/transcript"], ∀ k, labels k ≠ l := by decide +kernel
  refine all _ ?_ k
  cases z <;> rcases n with _ | _ | n <;> simp [Argument.streamsOf] <;> exact .inl rfl
theorem reads_over {G : Game} {K : Argument.Naming G} {H H₀ : Hash} (e : ∀ l, (∀ k, labels k ≠ l) → H l = H₀ l) {r g}
    (h : Argument.ReadsArgument H₀ K r g) : Argument.ReadsArgument H K r g := fun z hz => by
  have := h z hz
  unfold Argument.Answers at this ⊢
  dsimp only at this ⊢
  rwa [e _ (labels_apart K z 0), e _ (labels_apart K z 1)]
theorem str_widen (v : Common.Seed) : str (widen v) = List.ofFn v ++ List.replicate 16 0 := by
  refine List.ext_getElem (by simp [str]) fun n h _ => ?_
  simp only [str, List.getElem_ofFn, widen, List.getElem_append, List.length_ofFn, List.getElem_replicate]

theorem own_table (row : Y.ρ ∈ rows) (ho : Y.Δ.OnRows) {g : Y.Tables} (hg : Y.Drawn g) {B : Order Y.G} {X : Outer} (R : ReadsCrate X g B) :
    ∃ X' : Outer, ReadsCrate X' g B ∧ X'.prove = X.prove ∧ X'.verify = Argument.accepts X'.H Argument.level192 ∧
      X'.leafDigest = Argument.leafDigest X'.H Argument.level192 := by
  have small : ∀ ρ ∈ rows, ρ.N < 2 ^ 16 ∧ ρ.K < 2 ^ 16 := by decide +kernel
  have hN := (small _ row).1
  obtain ⟨H₀, h₀⟩ := Argument.readable Y.G ⟨(two ·), named, fun _ _ => 0⟩ B.row (argued g) (fun z => hg (.inl (.inl (.inr (.inr z)))))
    (fun i => by simp) (fun b => by simp [named, context]) fun b b' h h' e => context_same (G := Y.G) hN h h' e
  obtain ⟨H, other, hV, hH⟩ := exists_over hN g hg B (small _ (ho B.row)).2 H₀
  have reads := reads_over other h₀
  obtain ⟨steer, h1, h0⟩ := ex_steer g B.rules
  refine ⟨⟨H, X.shake, steer, X.blockCommit, X.leaf, Argument.leafDigest H Argument.level192, X.prove, Argument.accepts H Argument.level192⟩,
    ⟨hH _ rfl (fun x => R.gives (.inl (.inl x))) fun b k x salt h h' => ?_, h1, fun k mu w p hp ct c e => ?_, R.commits, R.opens,
      fun k r s seed seed' m f radius o => ?_, fun X k r s d x π hb hn hs hw => accepts_text ho g H _ B reads X k r s d x π hs hb hn hw⟩, rfl, rfl, rfl⟩
  · have e : List.ofFn (argued g (.entries b k x salt)) = _ := reads (.entries b k x salt) ⟨h, h'⟩
    have l : (leafList x).length = 1035 := by rw [leafList, Argument.listed, List.length_map, Argument.lengths.1]
    show Argument.leafDigest _ _ _ _ _ _ = _
    rw [str_widen, e, Argument.leafDigest, l, Argument.digest]
    rfl
  · obtain ⟨s, e1, e2⟩ := h0 k mu w p hp
    rw [e1, List.take_of_length_le (str_len s).le, ← chal_same (e2.symm.trans e)]
    exact hV ct s
  · intro b x z a1 a2 a0 a3 a4 a5 a6 a7
    rw [statement_numbers _ X k k]
    exact R.proves k r s seed seed' m f radius o a1 a2 a0 a3 a4 a5 a6 a7

theorem ownVerifierMet : OwnVerifierMet := fun Y row ho => by
  obtain ⟨C⟩ := cratedMet Y row ho
  have all (g : Y.Tables) (B : Order Y.G) : ∃ X' : Outer, X'.prove = (C.X g B).prove ∧ (Y.Drawn g → ReadsCrate X' g B ∧
      X'.verify = Argument.accepts X'.H Argument.level192 ∧ X'.leafDigest = Argument.leafDigest X'.H Argument.level192) := by
    by_cases hg : Y.Drawn g
    · obtain ⟨X', a, b, c⟩ := own_table row ho hg (C.reads g B hg)
      exact ⟨X', b, fun _ => ⟨a, c⟩⟩
    · exact ⟨_, rfl, fun h => (hg h).elim⟩
  choose X e h using all
  exact ⟨⟨X, fun g B hg => (h g B hg).1, fun g B => by rw [e]; exact C.short g B⟩, fun g B hg => (h g B hg).2⟩

end Refine.Glaze.Play
