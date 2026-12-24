import Refine.MoulinUnaided.Proof.HasSuite
/-! # The premise Sees of Wired can be met -/
noncomputable section
namespace Refine.MoulinUnaided.Apart
open Common Common.Channels _root_.Moulin _root_.MoulinUnaided Classical Wire

/-- For each signer of each set S of parties, and each list of pair keys of 32 bytes, session and digest, some suite has a channel and a view that meet Veils and Sees,
in a round whose values are the 768 openings of round 1. The suite is that of HasSuite, whose digest is picked for this view. -/
def Sighted : Prop := ∀ O (S : Finset ℕ), ∀ i ∈ S, ∀ (K : ℕ → Fin 32 → Fin 256) sid dg, ∃ Γ, ∃ (B : Built O Γ) (ch : Chan) (k : ℕ → Γ.K) (v : Γ.View),
  (∃ G, B.Veils G) ∧ B.Sees ch k i S v ∧ v.1.2 = S ∧ ch.parties = ⟨false, S.sort (· ≤ ·), 0⟩ ∧ ch.sid = sid ∧ ch.dg = dg ∧
    (B.seen (Γ.digest v)).count = 768 ∧ ∀ j, B.key (k j) = List.ofFn (K j)
theorem sighted : Sighted := fun O S i hi K sid dg => by
  let s : Seen := ⟨le 2, dg, "commits", "opens", "online", [le 1 1, dg], 768, ⟨⟨fun x => x .W, rfl⟩, fun _ _ => rfl⟩⟩
  obtain ⟨Γ, B, see, ctx, veils, key, -⟩ := hasSuite O (fun _ _ => s) (fun _ => (sid, "opens", le 2)) fun _ _ y => ⟨Field.W.of y, Pi.single_eq_same (M := _root_.MoulinUnaided.Field.T) .W y⟩
  choose k hk using fun j => key (List.ofFn (K j)) List.length_ofFn
  let L := S.sort (· ≤ ·)
  refine ⟨Γ, B, ⟨⟨false, L, 0⟩, L.idxOf i, fun p => List.ofFn (K (L.getD p 0)), sid, dg, true, none, 1, none⟩, k, ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, S), []), veils,
    ⟨rfl, Finset.length_sort _, List.getElem?_idxOf ((Finset.mem_sort _).2 hi), by rw [see], by rw [see, ctx], fun p j e => ?_⟩, rfl, rfl, rfl, rfl, by rw [see], hk⟩
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 e
  have g : L.getD p 0 = j := by rw [List.getD_eq_getElem?_getD, e]; rfl
  exact ⟨by rw [hk, ← g], by rw [see]; simp only [Parties.number, Parties.IsNew, g, s]; rw [if_neg (not_le.2 lt)]⟩
end Refine.MoulinUnaided.Apart
