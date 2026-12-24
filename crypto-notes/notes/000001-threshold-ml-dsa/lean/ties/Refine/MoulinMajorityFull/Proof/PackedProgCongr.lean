import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.PackedShow
open Common MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ γ' : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem Aloft.withSummed' {ms' : Prog} (h : Aloft c t seat keeps V vq cov γ n mw ms) {p : program.Program}
    (hi : Prog.Is p ms') (hf : ms'.Fine (ptsS t V)) (hk : Keeps ms ms') :
    Aloft { c with summed := p } t seat keeps V vq cov γ n mw ms' := by
  obtain ⟨c0, r, c1, ms0, h0, hb, hn, he, hc, -, -, hk0⟩ := h
  refine ⟨c0, r, c1, ms0, h0, hb, hn, he, ?_, hi, hf, hk0.trans hk⟩
  rw [hc]

theorem outsOf_congr (κ : Kind) (e j0 len : ℕ)
    (h : len = 0 ∨ (γ' 3 = γ 3 ∧ ((κ = .Tie ∨ κ = .Good) → γ' 11 = γ 11))) :
    outsOf t V γ' κ e j0 len = outsOf t V γ κ e j0 len := by
  rcases h with rfl | ⟨h3, h11⟩
  · cases κ <;> simp [outsOf]
  · cases κ with
    | Tie => simp only [outsOf, got, h3, h11 (Or.inl rfl)]
    | Good => simp only [outsOf, got, h3, h11 (Or.inr rfl)]
    | _ => simp only [outsOf, h3]

theorem kind_eleven (ht : Ok t) (r : Broadcast G) {e j : ℕ} (he : 3 ≤ e ∧ e ≤ 11) (hj : j < openedIn t e)
    (hk : kindAt t r e j = .Tie ∨ kindAt t r e j = .Good) : e = 11 := by
  by_contra hne
  have he' : e ≤ 10 := by omega
  rcases (by omega : e = 3 ∨ 4 ≤ e) with rfl | h4
  · simp [kindAt] at hk
  · by_cases ha : Packed.ahead t e ≤ j
    · rw [kindAt_tail ht r ⟨h4, he'⟩ ha hj] at hk; simp at hk
    · have h56 : e = 5 ∨ e = 6 := by by_contra h; simp [Packed.ahead, h] at ha
      have hjB : j < polysPerVector t := by simpa [Packed.ahead, h56] using ha
      rcases h56 with rfl | rfl <;> simp [kindAt, hjB] at hk
theorem placed_mem {l : List Reveal} {a : ℕ} {p : ℕ × Reveal} (hp : p ∈ placed a l) :
    p.2 ∈ l := by
  induction l generalizing a with
  | nil => simp [placed] at hp
  | cons s l ih =>
    simp only [placed, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact List.mem_cons_of_mem _ (ih hp)
theorem flat_mem {l : List Reveal} {s : Reveal} (hs : s ∈ l) {x : U32}
    (hx : x ∈ s.covers.val) : (s.kind, x.val) ∈ flat l := by
  simp only [flat, List.mem_flatMap, List.mem_map]
  exact ⟨s, hs, x, hx, rfl⟩
theorem roundsTo_mem {r : Broadcast G} {κ : Kind} {y : ℕ} (h : (κ, y) ∈ roundsTo t r n) :
    ∃ e, 3 ≤ e ∧ e < n ∧ ∃ j < openedIn t e, kindAt t r e j = κ := by
  simp only [roundsTo, List.mem_flatMap, List.mem_range', opensIn, List.mem_map, List.mem_range] at h
  obtain ⟨e, ⟨i, hi, rfl⟩, j, hj, hjk⟩ := h
  refine ⟨3 + 1 * i, by omega, by omega, j, hj, (Prod.mk.inj hjk).1⟩
theorem shows_read (h : Is c t seat keeps V vq cov γ n mw ms) (e : ∀ e < n, γ' e = γ e) :
    ∀ s ∈ c.reveals.val, s.covers.val.length = 0 ∨ (γ' 3 = γ 3 ∧ ((s.kind = .Tie ∨ s.kind = .Good) → γ' 11 = γ 11)) := by
  intro s hs
  rcases Nat.eq_zero_or_pos s.covers.val.length with h0 | hpos
  · exact .inl h0
  obtain ⟨x, hx⟩ : ∃ x, x ∈ s.covers.val := List.exists_mem_of_length_pos hpos
  have hm := flat_mem hs hx
  rw [h.shows] at hm
  obtain ⟨f, hf3, hfn, j, hj, hk⟩ := roundsTo_mem hm
  refine .inr ⟨e 3 (by omega), fun hκ => e 11 ?_⟩
  have := kind_eleven h.okT (γ 3) ⟨hf3, by have := h.round.2.1; omega⟩ hj (hk ▸ hκ)
  omega
theorem Is.congr' (h : Is c t seat keeps V vq cov γ n mw ms) (e : ∀ e < n, γ' e = γ e) :
    Is c t seat keeps V vq cov γ' n mw ms := by
  have hr := shows_read h e
  have hpl : ∀ p ∈ placed 0 c.reveals.val, p.2.covers.val.length = 0 ∨
      (γ' 3 = γ 3 ∧ ((p.2.kind = .Tie ∨ p.2.kind = .Good) → γ' 11 = γ 11)) := fun p hp => hr _ (placed_mem hp)
  have h3 : n = 3 ∨ γ' 3 = γ 3 := by
    rcases Nat.lt_or_ge 3 n with h4 | h4
    · exact .inr (e 3 h4)
    · exact .inl (by have := h.round.1; omega)
  have hft : roundsTo t (γ' 3) n = roundsTo t (γ 3) n := by
    rcases h3 with rfl | h3
    · simp [roundsTo]
    · rw [h3]
  have hlt : landedTo t V (γ' 3) n = landedTo t V (γ 3) n := by
    rcases h3 with rfl | h3
    · simp [landedTo]
    · rw [h3]
  have hlc : ((List.range' 3 (n - 3)).flatMap fun e => (showsAt t (γ' 3) e).map (evalP V)) =
      ((List.range' 3 (n - 3)).flatMap fun e => (showsAt t (γ 3) e).map (evalP V)) := by
    rcases h3 with rfl | h3
    · simp
    · rw [h3]
  refine { h with shows := ?_, places := ?_, clear := ?_, outs := ?_, outputs := ?_, landedClaims := ?_ }
  · rw [hlt]; exact h.places
  · rw [hft]; exact h.shows
  · rw [h.clear]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
    have hg : p.2.kind = .Good := by simpa using hp2
    rw [outsOf_congr (γ := γ) (γ' := γ') .Good 11 _ _ (by
      rcases hpl p hp1 with h0 | ⟨h3', h11⟩
      · exact .inl h0
      · exact .inr ⟨h3', fun _ => h11 (.inr hg)⟩)]
  · intro x hx q hq
    obtain ⟨h1, h2⟩ := h.outs x hx q hq
    refine ⟨h1, ?_⟩
    split_ifs at h2 ⊢ with hlt'
    · have hxt : x ∈ c.named.val.take c.next.val := by
        have hx' := hx
        rw [← List.take_append_drop c.next.val c.named.val] at hx'
        rcases List.mem_append.1 hx' with hx' | hx'
        · exact hx'
        · have := h.named.2.2.2.2.1 x hx'; omega
      have hm : (x.1.val, x.2.1) ∈ (placed 0 c.reveals.val).filter fun p => p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] := by
        rw [← h.boarded]; exact List.mem_map.2 ⟨x, hxt, rfl⟩
      have hk := hpl _ (List.mem_filter.1 hm).1
      refine ⟨h2.1, fun hkp => (h2.2 hkp).congr fun ys y hy => ?_⟩
      rw [outsOf_congr (γ := γ) (γ' := γ') _ _ _ _ hk]
    · exact h2
  · refine ⟨h.outputs.1, fun i hi => ?_⟩
    rw [h.outputs.2 i hi]
    rcases hp : (placed 0 c.reveals.val)[i]? with _ | ⟨p, s⟩
    · rfl
    · have hmem : (p, s) ∈ placed 0 c.reveals.val := List.mem_of_getElem? hp
      simp only
      split_ifs
      · rfl
      · rw [outsOf_congr (γ := γ) (γ' := γ') _ _ _ _ (hpl _ hmem)]
  · intro ys; rw [hlc]; exact h.landedClaims ys
theorem showsAt_three (r r' : Broadcast G) : showsAt t r 3 = showsAt t r' 3 := by simp [showsAt]
theorem kindAt_three (r r' : Broadcast G) (j : ℕ) : kindAt t r 3 j = kindAt t r' 3 j := by simp [kindAt]
theorem coverOf_three (r r' : Broadcast G) (j : ℕ) : coverOf t r 3 j = coverOf t r' 3 j := by
  simp [coverOf, Packed.ahead]
theorem Boardable.congr' {c0 : packed.program.Packed} (h : Boardable c0 t seat V γ n mw) (h3 : n = 3 ∨ γ' 3 = γ 3) :
    Boardable c0 t seat V γ' n mw := by
  rcases h3 with rfl | h3
  · refine { h with claims := fun ys => by rw [showsAt_three (γ' 3) (γ 3)]; exact h.claims ys, named := ?_ }
    intro e he
    obtain ⟨j0, hj0, hc, hf⟩ := h.named e he
    refine ⟨j0, hj0, fun x hx => ?_, hf⟩
    obtain ⟨h1, h2, h4⟩ := hc x hx
    exact ⟨h1, by rw [kindAt_three (γ' 3) (γ 3)]; exact h2, by rw [coverOf_three (γ' 3) (γ 3)]; exact h4⟩
  · refine { h with claims := fun ys => by rw [h3]; exact h.claims ys, named := ?_ }
    intro e he
    obtain ⟨j0, hj0, hc, hf⟩ := h.named e he
    refine ⟨j0, hj0, fun x hx => ?_, hf⟩
    rw [h3]; exact hc x hx

theorem Aloft.congr' (h : Aloft c t seat keeps V vq cov γ n mw ms) (e : ∀ e < n, γ' e = γ e) :
    Aloft c t seat keeps V vq cov γ' n mw ms := by
  obtain ⟨c0, r, c1, ms0, h0, hb, hn, he, hc, hi, hf, hk⟩ := h
  have h3 : n = 3 ∨ γ' 3 = γ 3 := by
    rcases Nat.lt_or_ge 3 n with h4 | h4
    · exact .inr (e 3 h4)
    · exact .inl (by have := h0.round.1; omega)
  exact ⟨c0, r, c1, ms0, h0.congr' e, hb.congr' h3, hn, he, hc, hi, hf, hk⟩
end Refine.MoulinMajorityFull.Packed
