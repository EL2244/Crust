import Refine.MoulinMajorityFull.Proof.PackedProgWent
import Refine.MoulinMajorityFull.Proof.PackedRunBlockSums
import Refine.MoulinMajorityFull.Proof.PackedRunNext
open Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
variable {G : Setup} {Self S : Type} {C : Setting G Self S} {t : MoulinMajority.Task G}

theorem range_mul (a b : ℕ) : List.range (a * b) = (List.range b).flatMap fun i => (List.range a).map (a * i + ·) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, List.range_add, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem is_went {c : packed.program.Packed} {seat keeps V vq cov γ n mw ms} (h : Packed.Is c t seat keeps V vq cov γ n mw ms)
    {c' : program.Program} {mw' : Prog} {k : ℕ} (g : Went (ptsW t V) c.wide mw c' mw' k) :
    Packed.Is { c with wide := c' } t seat keeps V vq cov γ n mw' ms := h.went g
theorem places_le (ht : Ok t) {n : ℕ} (h : n ≤ 12) : placesTo t n ≤ 2 ^ 22 := by
  have F := ht.facts
  have := F.B_le; have := F.T_le
  refine (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl h)).trans ?_
  rw [show Finset.Ico 3 12 = {3, 4, 5, 6, 7, 8, 9, 10, 11} from rfl]
  simp; omega
theorem places_succ {n : ℕ} (h : 3 ≤ n) : placesTo t (n + 1) = placesTo t n + openedIn t n := by
  unfold placesTo; rw [Finset.sum_Ico_succ_top h]
theorem landed_length (V : Dealt) (r : Broadcast G) : ∀ n, (landedTo t V r n).length = placesTo t n
  | 0 | 1 | 2 | 3 => by simp [landedTo, placesTo]
  | n + 4 => by
    have := landed_length V r (n + 3)
    rw [places_succ (by omega), ← this, landedTo, landedTo, show n + 4 - 3 = (n + 3 - 3) + 1 by omega, List.range'_concat,
      List.flatMap_append, List.length_append, List.flatMap_singleton, List.length_map, List.length_range,
      show 3 + 1 * (n + 3 - 3) = n + 3 by omega]
theorem ptsW_a (V : Dealt) {j : ℕ} (h : j < Packed.start t 11) : ptsW t V false j = MoulinMajority.read V (plainValue t j) := by
  have e : (Packed.count t false).1 - rest t false = Packed.start t 11 + 24 := by simp [Packed.count]; omega
  simp only [ptsW, lastFirst, Bool.false_eq_true, if_false, e, if_pos (show j < Packed.start t 11 + 24 by omega)]; rfl
theorem plain_count : (Packed.count t false).1 = rest t false + Packed.start t 11 + 24 := by simp [Packed.count]
theorem agrees_plain {n : ℕ} {V V' : Dealt} (h : Agrees t n V V') (h3 : 3 ≤ n) {j : ℕ} (hj : j < (Packed.count t false).1) :
    V' false j = V false j := h false j (hj.trans_le ((place_3 t false).symm.le.trans (place_mono t false h3)))
theorem agrees_a {n : ℕ} {V V' : Dealt} (h : Agrees t n V V') (h3 : 3 ≤ n) {j : ℕ} (hj : j < Packed.start t 11) :
    MoulinMajority.read V' (plainValue t j) = MoulinMajority.read V (plainValue t j) := agrees_plain h h3 (by rw [plain_count]; omega)
theorem signs_read (V : Dealt) (w : Fin 14 → ℤ) {b p q : ℕ} (ib : ∀ r, inBlock t 22 r q = 44 * polysPerUnit t * (22 * b + r) + p) :
    (Packed.signs t w q).map (fun z => (MoulinMajority.read V z.1, MoulinMajority.read V z.2)) = halfSigns (fun j => MoulinMajority.read V (plainValue t j))
      (fun j => MoulinMajority.read V (Packed.given t false 3 (roots t + j))) (44 * polysPerUnit t) b p w := by
  refine List.ext_getElem (by simp only [Packed.signs, halfSigns, List.length_map, List.length_ofFn, List.length_range]) fun r h1 h2 => ?_
  have hr : r < 14 := by simpa only [halfSigns, List.length_map, List.length_range] using h2
  have e : Fin.ofNat 14 r = ⟨r, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
  simp only [Packed.signs, halfSigns, List.getElem_map, List.getElem_ofFn, List.getElem_range, Packed.sign, signAt, ib, e, div_eq_mul_inv]
  rfl

theorem Stage.space (ht : Ok C.t) {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) (h4 : 4 ≤ n) (h11 : n ≤ 11) : Space mw (2 ^ 26) := by
  have r := h.rests.room
  have := places_le ht (n := max n 4) (by omega)
  have := h.rests.count
  have : n * 2 ^ 24 ≤ 11 * 2 ^ 24 := Nat.mul_le_mul_right _ h11
  exact ⟨r.1.mono (Nat.le_mul_of_pos_left _ (by omega)), by omega, by omega⟩
theorem Stage.count {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) (h4 : 4 ≤ n) : mw.count = placesTo C.t n ∧
    mw.landed = placesTo C.t n ∧ mw.values.length = placesTo C.t n :=
  ⟨by rw [h.rests.count, max_eq_left h4], h.pk.places.2.1, by rw [h.pk.places.2.2, landed_length]⟩
theorem waiting_claims {mw mw' : Prog} {k : ℕ} {L : List Low} (g : mw.Grows mw' k) (e : mw.count = mw.landed)
    (b : ∀ ys, mw'.board ys = mw.board ys ++ L) (ys : Ys) : (mw'.board ys).drop mw'.landed = L := by
  rw [b, g.same.2.2.2.1, ← e, List.drop_left' (by simp [Prog.board, Prog.count])]

theorem holds_next {V' : Dealt} {r : Broadcast G} {n k j0 : ℕ} (h3 : n ≠ 3) {mw : Prog} {w : program.Wires} {A f : ℕ → Fp}
    (hv : mw.values.length = placesTo C.t n) (hp : (wv w).listed = 0)
    (h : mw.Has (wv w) k fun ys i => A i + ys (placesTo C.t n + j0 + i)) (hk : j0 + k ≤ openedIn C.t n)
    (e : ∀ i < k, A i + landedAt C.t V' r n (j0 + i) = f i) : Circ.Holds (nextW C V' r n mw) w k fun _ => f := by
  refine ⟨hp, (has_next h).congr fun ys i hi => ?_, ?_⟩
  · rw [← e i hi]
    congr 1
    have ev : (nextW C V' r n mw).values = mw.values ++ (List.range (openedIn C.t n)).map (landedAt C.t V' r n) := by
      simp [nextW, Prog.settle, landW, h3, Prog.land]
    rw [Prog.path, ev, if_pos (by simp; omega), List.getD_append_right _ _ _ _ (by omega), hv,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    congr 1; omega
  · rintro ⟨i, -, hi⟩
    simp [nextW, Prog.settle, landW, h3, Prog.land] at hi
theorem holds_stays {V' : Dealt} {r : Broadcast G} {n k : ℕ} (h3 : n ≠ 3) {mw : Prog} {w : program.Wires} {f : ℕ → Fp}
    (h : Circ.Holds mw w k fun _ => f) : Circ.Holds (nextW C V' r n mw) w k fun _ => f :=
  ⟨h.plain, has_next h.has, fun ⟨i, _, hi⟩ => by simp [nextW, Prog.settle, landW, h3, Prog.land] at hi⟩
theorem Stage.signs (ht : Ok C.t) {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) (h4 : 4 ≤ n) :
    Circ.Holds mw fl.packed.delta (roots C.t) (fun _ j => MoulinMajority.read (C.V s) (Packed.given C.t false 3 (roots C.t + j))) ∧
    program.Wires.dealt ⟨0#usize, fl.packed.layout.signs⟩ ⦃ a => Circ.Holds mw a (roots C.t) fun _ j => MoulinMajority.read (C.V s) (plainValue C.t j) ⦄ := by
  have F := ht.facts
  have := F.B_le; have := F.T_le
  have hr : roots C.t = 22 * polysPerVector C.t + 764 * attemptGroups C.t := rfl
  have d := h.pk.delta
  rw [if_neg (by omega)] at d
  refine ⟨⟨h.pk.plain.1, d.congr fun _ j _ => by rw [Nat.add_assoc]; rfl, fun ⟨i, _, hi⟩ => by simp [h.rests.ready.1] at hi⟩, ?_⟩
  have hs := h.pk.layout.signs
  refine WP.spec_mono (Wires.dealt_spec fl.packed.wide ⟨0#usize, fl.packed.layout.signs⟩ (by simp) (by simp only [hs]; omega)) fun a ha => ?_
  have e : wv a = Wv.run (mw.first false + 0) (roots C.t) := by rw [← ha.1]; simp [hs, Prog.first]
  have D := h.pk.wide.2.1.has_dealt false (a := 0) (n := roots C.t) (by rw [h.pk.dealt.1, plain_count]; simp; omega)
  exact ⟨by rw [e]; rfl, e ▸ D.1.congr fun _ j hj => by rw [after, Nat.zero_add, ptsW_a _ (by simp; omega)], e ▸ D.2⟩
end Refine.MoulinMajorityFull.PackedRun
