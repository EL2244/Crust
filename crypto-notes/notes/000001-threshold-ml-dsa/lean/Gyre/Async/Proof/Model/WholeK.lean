import Gyre.Async.Proof.Model.HidingKingGame
import Gyre.Async.Proof.Model.HidingMul
import Gyre.Async.Proof.Model.HidingRow
import Gyre.Async.Proof.Model.OpeningPoly
import Gyre.Async.Proof.Model.WholeBase

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

open Gyre.Async.Hiding Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

structure Lists (K : Type) [CommRing K] [Algebra K A] (f : ℕ) (C : List ℕ) (L : ℕ) (V V' : ℕ → List A) : Prop where
  len : ∀ j, (V j).length = L
  len' : ∀ j, (V' j).length = L
  poly : ∀ m, IsPoly K (2 * f) fun j => (V j).getD m 0
  poly' : ∀ m, IsPoly K (2 * f) fun j => (V' j).getD m 0
  zero : V' 0 = V 0
  atC : ∀ c ∈ C, V' c = V c

def withPads (c : Ctx K A P) (p : Step → ℕ → ℕ → ℕ → A) : Ctx K A P :=
  { c with strm := fun s b i l k u => match u with
      | .part st v => p st v i l
      | u => c.strm s b i l k u }

theorem groupOf_positions {N f : ℕ} {ds : List ℕ} (hds : Positions N ds) (hm : 2 * f + 1 ≤ ds.length) (k : ℕ) :
    Positions N (groupOf f ds k) ∧ (groupOf f ds k).length = 2 * f + 1 := by
  have hpos : 0 < ds.length := by omega
  have hmem : ∀ l ∈ groupOf f ds k, l ∈ ds := fun l hl => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hl
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
    exact List.getElem_mem _
  refine ⟨⟨?_, fun l hl => hds.pos l (hmem l hl), fun l hl => hds.le l (hmem l hl)⟩, by simp [groupOf]⟩
  refine List.Nodup.map_on (fun g hg g' hg' e => ?_) List.nodup_range
  have hg := List.mem_range.1 hg
  have hg' := List.mem_range.1 hg'
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos),
    hds.nodup.getElem_inj_iff] at e
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega)

variable (c : Ctx K A P) (s : Sid P A) {C : List ℕ} {L : ℕ} {V V' : ℕ → List A}

theorem parts_shift (st : Step) {ds : List ℕ} (hds : Positions c.I.N ds) (hm : 2 * s.f + 1 ≤ ds.length)
    (hV : Lists K s.f C L V V') :
    ∃ π : ℕ → ℕ → ℕ → A, (∀ v i l, i ∈ C ∨ l ∈ C → π v i l = 0) ∧
      ∀ p p' : Step → ℕ → ℕ → ℕ → A, p' st = p st + π → ∀ k key, ∀ h ∈ groupOf s.f ds k,
        (withPads c p').partVals Faults.none s st ds k h (V' h) key =
          (withPads c p).partVals Faults.none s st ds k h (V h) key := by
  have hv : ∀ v, ∃ π : ℕ → ℕ → A, (∀ i l, i ∈ C ∨ l ∈ C → π i l = 0) ∧
      ∀ p : ℕ → ℕ → A, ∀ h ∈ groupOf s.f ds (kingOf ds v),
        part (groupOf s.f ds (kingOf ds v))
            (fun h' => c.I.w (groupOf s.f ds (kingOf ds v)) h' 0 • (V' h').getD v 0) (p + π) h =
          part (groupOf s.f ds (kingOf ds v))
            (fun h' => c.I.w (groupOf s.f ds (kingOf ds v)) h' 0 • (V h').getD v 0) p h := by
    intro v
    obtain ⟨hG, hlen⟩ := groupOf_positions hds hm (kingOf ds v)
    set G := groupOf s.f ds (kingOf ds v)
    let H := G.filter fun h => h ∉ C
    have hH : ∀ h, h ∈ H ↔ h ∈ G ∧ h ∉ C := fun h => by simp [H]
    let δ : ℕ → A := fun h => c.I.w G h 0 • ((V' h).getD v 0 - (V h).getD v 0)
    have hδC : ∀ h ∈ C, δ h = 0 := fun h hh => by simp only [δ, hV.atC h hh, sub_self, smul_zero]
    have hsum : (H.map (restr H δ)).sum = 0 := by
      rw [← sum_support (hs := H) (hG.nodup.filter _) hG.nodup (fun x hx => ((hH x).1 hx).1) (restr H δ)
        fun x hx => if_neg hx]
      have e : (G.map (restr H δ)).sum = c.I.interp G (fun h => (V' h).getD v 0 - (V h).getD v 0) 0 := by
        refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
        by_cases hc : h ∈ C
        · exact (restr_zero (hδC h hc)).trans (hδC h hc).symm
        · exact restr_eq δ ((hH h).2 ⟨hh, hc⟩)
      rw [e, interp_of_isPoly c.I hG.nodup hG.le ((hV.poly' v).sub (hV.poly v)) (by omega) 0, hV.zero, sub_self]
    obtain ⟨π, hπ0, hπ⟩ := parts_hidden hG.nodup (fun h hh => ((hH h).1 hh).1) (hG.nodup.filter _) (restr H δ)
      (fun h hh => if_neg hh) hsum
    refine ⟨π, fun i l hil => hπ0 i l fun h => hil.elim ((hH i).1 h.1).2 ((hH l).1 h.2).2, fun p h hh => ?_⟩
    rw [← hπ (fun h' => c.I.w G h' 0 • (V h').getD v 0) p h hh]
    have e : restr H δ h = δ h := by
      by_cases hc : h ∈ C
      · exact (restr_zero (hδC h hc)).trans (hδC h hc).symm
      · exact restr_eq δ ((hH h).2 ⟨hh, hc⟩)
    simp only [part, Pi.add_apply]
    rw [e]
    simp only [δ, smul_sub, add_sub_cancel]
  choose π hπ0 hπ using hv
  refine ⟨π, hπ0, fun p p' hp k key h hh => ?_⟩
  rw [partVals_eq _ s st ds k h V', partVals_eq _ s st ds k h V, hV.len, hV.len']
  refine List.map_congr_left fun v hv => ?_
  obtain rfl : kingOf ds v = k := by simpa using (List.mem_filter.1 hv).2
  have e : padsOf (withPads c p') s st key v = p st v + π v := congrFun hp v
  rw [e]
  exact hπ v (p st v) h hh

theorem weighted_isPoly {d : ℕ} (w : ℕ → A) (hl : ∀ j, (V j).length = L)
    (hp : ∀ m, IsPoly K d fun j => (V j).getD m 0) : IsPoly K d fun j => weighted w (V j) := by
  simp only [weighted_eq, hl]
  exact isPoly_finset_sum _ (fun m j => w m * (V j).getD m 0) fun m _ => isPoly_mulLeft _ (hp m)

theorem check_shift (η : Shape) (st : Step) (dg : Digest P A) (hC : Positions c.I.N C) (hf : C.length = s.f)
    (hN : 2 * s.f ≤ c.I.N) (hV : Lists K s.f C L V V') (M : Submodule K A)
    (hM : ∀ j, weighted (c.digestW dg) (V j) ∈ M ∧ weighted (c.digestW dg) (V' j) ∈ M) :
    ∃ δ : ℕ → A, (∀ i, δ i ∈ M) ∧ ∀ (j : ℕ) (x x' : Wire → A),
      (∀ i, 1 ≤ i → i ≤ s.f → x' (c.circ.nu s η st i) = x (c.circ.nu s η st i) + lag c.I C j • δ i) →
      c.chkPoint s η st j dg (V' j) x' = c.chkPoint s η st j dg (V j) x := by
  obtain ⟨Z, hZM, hZp, hZC, hZ⟩ := check_hidden_in c.I hC hf hN M
    (fun j => weighted (c.digestW dg) (V' j) - weighted (c.digestW dg) (V j)) (fun j => sub_mem (hM j).2 (hM j).1)
    ((weighted_isPoly _ hV.len' hV.poly').sub (weighted_isPoly _ hV.len hV.poly))
    (by simp only [hV.zero, sub_self]) (fun c' hc' => by simp only [hV.atC c' hc', sub_self])
  refine ⟨fun i => Z i 0, fun i => hZM i 0, fun j x x' hx => ?_⟩
  rw [chkPoint_eq c s η st dg V' (fun _ => x') j, chkPoint_eq c s η st dg V (fun _ => x) j,
    ← hZ (fun j => weighted (c.digestW dg) (V j)) (fun i _ => x (c.circ.nu s η st i)) j]
  simp only [check, Pi.add_apply, add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [hx (i + 1) (by omega) (by omega), ← eq_lag c.I hC hf (hZp (i + 1)) (hZC (i + 1)) j]

end Gyre.Async.Whole
