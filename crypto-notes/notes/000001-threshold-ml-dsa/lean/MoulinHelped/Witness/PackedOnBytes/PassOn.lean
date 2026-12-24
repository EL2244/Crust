import MoulinHelped.Proof.ByteApart
import MoulinHelped.Witness.PackedOnBytes.PassLapBegin
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf Keys rosterOf lvl)
open MoulinHelped.ByteMove.PkWit.R5.OnBytes (yOf)
open MoulinHelped.Approvals (Does keyOf hashOf)
open MoulinHelped.Byte (encode_length_le)

set_option exponentiation.threshold 3000 in
theorem short_lt {n : ℕ} (h : n < 2 ^ 16) : n < 2 ^ 2037 := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide))
theorem short_enc {l : List Bytes} (h1 : l.length ≤ 20) (h2 : ∀ p ∈ l, p.length ≤ 512) : (encode l).length < 2 ^ 2037 := by
  refine short_lt ((encode_length_le l fun p hp => lt_of_le_of_lt (h2 p hp) (short_lt (by omega))).trans_lt ?_)
  have : (l.map fun p => 256 + p.length).sum ≤ l.length * 768 := by
    have := List.sum_le_card_nsmul (l.map fun p => 256 + p.length) 768 (by
      intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; have := h2 p hp; omega)
    simpa using this
  omega
theorem rid_pack {g : Oracles} {T₁ T₂ : Table Tri} {rid₁ rid₂ : Dig} {wd : Sit → MoulinMajority.Vals} {tab : Wit.Tab kit} {h : Bytes → Dig}
    {L : Low2 R5.Below g h} (mach : Mach2 g T₁ T₂ rid₁ rid₂ wd tab h L) {y name kh : Bytes} (hy : y.length = 64)
    (hn : name.length = 64) (hk : kh.length = 64) {ν : Sit → Bytes} (hν : ∀ i, (ν i).length = 64) :
    ridOf ν h (packParts y name kh) = List.ofFn rid₂ := by
  unfold ridOf
  rw [mach.2.1 _ ?_]
  · rfl
  refine short_enc (by simp [packParts, Tri, R5.five5]) ?_
  have hl : (label "rid").length ≤ 512 := by decide +kernel
  have ht : (text "moulin-h-1").length ≤ 512 := by decide +kernel
  have hc : (counted [1, 2, 3, 4, 5]).length ≤ 512 := by decide +kernel
  simp only [packParts, List.cons_append, List.forall_mem_cons]
  have hc3 : (counted [1, 2, 3]).length ≤ 512 := by decide +kernel
  refine ⟨hl, ht, by decide, by decide, by rw [hy]; omega, hc, by rw [hn]; omega, hc3, by decide, by rw [hk]; omega, fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ a, ν a = p := by simpa using hp
  rw [hν]; omega
theorem mid_start (Bg : PkBegin) {S : PkScript} {h : Bytes → Dig} {L : Low2 R5.Below S.g h} (ok : S.Ok) {name : Bytes}
    {keys : Sit → Sit → ℕ} {w₀ : Wires Tri} {z₀ : GameState Tri} {w : Wires Tri} {m : R5.Below}
    (S₅ : Started L S.key (packParts (yOf h w₀.pk) name (Approvals.keyOf S.g h S.key.rho S.key.t)) keys w₀ z₀ 5 w m)
    (tb : z₀.1.tables = []) (hν : ∀ j : Sit, ∃ l, w.links[cP j]? = some l ∧ l.nonce = S.ν j)
    (hf : ∀ i, ∃ l' ∈ w.links.find? (fun x => x.party = i ∧ S.ν i = x.nonce), l'.first = S.f i) :
    MidP S L (packParts (yOf h w₀.pk) name (Approvals.keyOf S.g h S.key.rho S.key.t)) w₀.pk w₀.committees w₀.stored z₀.2.runs.length
      (fun _ => 0) w m := by
  obtain ⟨⟨e1, e2, e3, -⟩, lk, ⟨c1, c2, -, -, c5⟩⟩ := S₅
  have bg (j : Sit) := Bg S ok (L.core m) j (cP j) (c5 j j.2)
  refine ⟨⟨e1, e2, e3⟩, fun j => ?_, ⟨by rw [c2, tb], by rw [c1], fun j => (bg j).2⟩, hf⟩
  obtain ⟨l, hl, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, -, -, f13, f14⟩ := lk j j.2
  obtain ⟨l', hl', en⟩ := hν j
  rw [hl] at hl'; cases hl'
  exact ⟨l, hl, ⟨f1, f2, f3, f6, f7, f8, en, fun u => absurd u (by omega)⟩, f4, f5, by rw [f9, (bg j).1], by rw [f10]; simp,
    f13, f14, fun u => absurd u (by omega)⟩
end MoulinHelped.ByteMove.PkWit.Pass
