import MoulinUnaided.Proof.Whole.Channels.LateFullPost
import MoulinUnaided.Proof.Whole.Committees.KitMet
import MoulinUnaided.Proof.Whole.Committees.PathSpec
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Host Up)
open MoulinUnaided.Whole.Parts.Shapes (Shape Shaped)

theorem fits : Fits := fun c nb count cap width K f pk hash =>
  let ⟨G, k, ok, hc, fine, reaches, rests, h⟩ := met c nb count cap width K f pk hash
  ⟨G, k, ok, hc, ⟨fine, parts G k _ _ _ _ rests (BaseLayer.waves G)⟩, reaches, h⟩

theorem cut_trio {w : ℕ} {a b x : Bytes} (ha : a.length = w) (hb : b.length = w) (hx : x.length = w) :
    (List.range ((3 : Fin 256) : ℕ)).map (fun i => (([a, b, x].flatten ++ List.replicate 96 0).drop (w * i)).take w)
      = [a, b, x] := by
  subst ha
  have r3 : List.range ((3 : Fin 256) : ℕ) = [0, 1, 2] := rfl
  rw [r3]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, List.map_cons, List.map_nil,
    mul_zero, mul_one, List.drop_zero, List.cons.injEq, and_true]
  refine ⟨List.take_left' rfl, ?_, ?_⟩
  · rw [List.drop_left' rfl]; exact List.take_left' hb
  · rw [show a.length * 2 = (a ++ b).length by simp [hb]; omega, ← List.append_assoc, List.drop_left' rfl]
    exact List.take_left' hx
theorem read_trio {w : ℕ} {a b x : Bytes} (ha : a.length = w) (hb : b.length = w) (hx : x.length = w)
    (hd : [a, b, x].Nodup) : readCommittee w (trio a b x) = some ⟨3, 3, .c32, [a, b, x]⟩ := by
  have hk := cut_trio ha hb hx
  unfold readCommittee trio bytesOf
  simp only [hk]
  simp [hd, most]
  omega

variable {H : Type} {p : H → Bytes} {a : H} {x y z : Bytes}
theorem shape_trio (hx : x ∉ Set.range p) (hy : y ∉ Set.range p) : Committee.shape ⟨3, 3, .c32, [x, p a, y]⟩ p = middle := by
  unfold Committee.shape middle
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_insert, mem_singleton]
  refine ⟨fun ⟨hi, h⟩ => ?_, by rintro (rfl | rfl); exacts [⟨by omega, hx⟩, ⟨by omega, hy⟩]⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  exacts [.inl rfl, (h ⟨a, rfl⟩).elim, .inr rfl]
theorem middle_fit : Fit middle := by unfold Fit middle; decide
theorem found {m : ℕ} (p : Fin m → Bytes) {y} (hy : y ∈ Set.range p) : ∃ c ∈ (List.finRange m).find? (p · = y), p c = y := by
  obtain ⟨d, rfl⟩ := hy
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨d, List.mem_finRange d, by simp⟩ : ((List.finRange m).find? (p · = p d)).isSome)
  exact ⟨c, hc, by simpa using List.find?_some hc⟩

end MoulinUnaided.Whole.Committees.Wit
