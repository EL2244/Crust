import Sponge.ShortGraphB
import Sponge.Weight
/-! SHAKE128 on one block: a permutation that holds the table gives the history. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)
open Orc (under)

variable {L : Nat} {s : Sim}
/-- Each block of the path of a query that fits leads from node to node. -/
theorem InvS.along (hs : InvS L s) {d M i} (hM : Short (d, M, i)) {I : Nat} {q b r z} (e : q ++ b :: r = path (d, M, I))
    (hz : (z, q) ∈ s.nodes) : s.Leads (mix z b) (q ++ [b]) := by
  obtain ⟨d1, d2⟩ := diff_mix z (path_blocks hM.1 b (e ▸ List.mem_append_right _ List.mem_cons_self))
  cases d
  case shake128 =>
    have hl : M.length < 168 := hM.2 rfl
    obtain ⟨B, nz, hB⟩ := path_short hl
    rw [hB] at e
    cases q with
    | nil =>
      obtain rfl : z = zero := congrArg (·.1) (same_of_nodup hs.paths hz hs.root rfl)
      obtain rfl : b = B := (List.cons.inj e).1
      exact .inr ⟨d2, by rw [d1]; exact bne_iff_ne.2 nz, by
        rw [d1, show [b] = path (.shake128, M, 0) from (hB 0).symm, parse_short hl]; rfl, by rw [d1]; rfl⟩
    | cons c q =>
      obtain ⟨rfl, e'⟩ : c = B ∧ q ++ b :: r = _ := List.cons.inj e
      have z0 : ∀ y ∈ q ++ b :: r, y = .replicate 168 0 := fun y hy => (List.mem_replicate.1 (e' ▸ hy)).2
      have k : is128 (c :: q) = true := bne_iff_ne.2 nz
      refine .inl ⟨_, hz, ?_, by rw [d1]⟩
      unfold meets
      rw [if_pos k, z0 b (List.mem_append_right _ List.mem_cons_self)]
      exact ((mix_zeros z [] 168).trans (mix_nil z)).symm
  case shake256 =>
    have f := path_flat M I
    rw [← e] at f
    refine .inl ⟨_, hz, ?_, by rw [d1]⟩
    unfold meets
    rw [if_neg (by rw [not128 fun y hy => f y (List.mem_append_left _ hy)]; nofun)]
    exact wide_mix z (f b (List.mem_append_right _ List.mem_cons_self))
theorem InvS.walk (hs : InvS L s) {h : His} {π : St → St} (hπ : Holds s.pairs π)
    (hh : ∀ x y, (.inr (true, x), .inr y) ∈ h → (x, y) ∈ s.pairs) {d M i} (hM : Short (d, M, i)) {I : Nat} (hI : (path (d, M, I)).length ≤ L) {p' r q z}
    (e : q ++ (p' ++ r) = path (d, M, I)) (hz : (z, q) ∈ s.nodes) (hc : Chain h z (p' ++ r)) : (walk π z p', q ++ p') ∈ s.nodes := by
  induction p' generalizing z q with
  | nil => rwa [List.append_nil]
  | cons b p' ih =>
    obtain ⟨y, m, hc⟩ := hc
    have m := hh _ _ m
    have := ih (by rw [← e]; simp) (hs.next _ m _ (hs.along hM e hz) (by rw [← e] at hI; simp at hI ⊢; omega)) hc
    rw [List.append_assoc] at this
    have e : π (mix z b) = y := hπ.2 _ m
    show (Sponge.walk π (π (mix z b)) p', _) ∈ _
    rwa [e]
theorem sound_short : Sound (capped L) (NewS L) (Within L) := by
  refine ⟨fun O h hf => ?_, fun O h π hf hc hπ => ?_⟩
  · have i := hf.invS
    exact ⟨i.ins, i.outs, asked_nodup i.paths⟩
  rintro ⟨⟨d, M, j⟩ | p, a⟩ m
  · obtain ⟨⟨hM, hL⟩, ch⟩ := hc d M j a m
    rw [fits_left hf m]
    refine congrArg Sum.inl (funext fun i => ?_)
    have hi := i.isLt
    obtain ⟨r, hr⟩ := path_prefix d M (Nat.div_le_div_right (c := rate d) (show 64 * j + i ≤ 64 * j + 63 by omega))
    have n := (hf.invS).walk hπ (fun x y k => by obtain ⟨_, e, k⟩ := fits_pair hf k; cases e; exact k) hM
      (by rw [path_length]; exact hL) (q := []) hr
      (hf.invS).root (hr ▸ ch)
    rw [List.nil_append] at n
    have k := hf.agrees ((d, M, rate d * ((64 * j + i) / rate d) + (64 * j + i) % rate d), _)
      (List.mem_flatMap.2 ⟨_, n, by
        simp only [shows, parse_of hM.2]
        exact List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ (rate_pos d)), rfl⟩⟩)
    dsimp only at k
    rw [sponge_walk, ← k, Nat.div_add_mod]
    show O (d, M, (64 * j + i) / 64) (.ofNat 64 ((64 * j + i) % 64)) = _
    rw [show (64 * j + i) / 64 = j by omega, show (64 * j + i) % 64 = i by omega]
    exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hi))
  · obtain ⟨b, rfl, k⟩ := fits_pair hf m
    have e := hπ.2 _ k
    refine congrArg Sum.inr ?_
    obtain ⟨_ | _, x⟩ := p
    · have e : π b = x := e
      rw [← e]; exact answer_back hπ.1 b
    · exact e
end MlDsa.Sponge
