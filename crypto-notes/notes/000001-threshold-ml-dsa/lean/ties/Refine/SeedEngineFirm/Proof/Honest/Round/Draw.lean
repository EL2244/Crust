import Refine.SeedEngineFirm.Proof.Honest.Round.Lens
/-! # Drawn points share the sum of the pieces -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Fit (allSets spread held_sum held_point spread_degree spread_slot sum_sets)
variable {t : keys.Terms} {setup : Bytes} {seed : ℕ → Bytes} {A l m c : ℕ} {k : ℕ → keys.Keys} {R : Type} {ring : Batch.Ring} {v : Vec}

theorem all_eq [AddCommMonoid R] (rid : Bytes) (G : Region) (g : Bytes → R) : overAll t setup seed rid G g =
    ∑ U ∈ allSets t, if InFamily G.family U then g (kappa (seed U) G.stream setup U rid) else 0 := by
  simp only [overAll, HonestDraw.sum_filter, sum_sets, Nat.and_zero, if_true, decide_eq_true_eq]
theorem over_curve [CommRing R] (O : OneSetup t setup seed A k) (rid : Bytes) (G : Region) (x : ℕ → R) (a : R)
    (ha : ∀ u < t.n.val, IsUnit (a - x u)) (piece : Bytes → R) :
    Batch.OnCurve x a A t.f.val (fun j => overSets (k j) rid G fun U κ => phi x a U j * piece κ) (overAll t setup seed rid G piece) := by
  refine ⟨_, spread_degree (x := x) (a := a) fun U => if InFamily G.family U then piece (kappa (seed U) G.stream setup U rid) else 0,
    by rw [spread_slot ha, all_eq], fun j hj => ?_⟩
  rw [← held_point O hj fun U s => if InFamily G.family U then piece (kappa s G.stream setup U rid) else 0]
  simp only [overSets, sum_filter, (O.2 j hj).2.2.2.1, mul_ite, mul_zero]
theorem over_owned [AddCommMonoid R] (O : OneSetup t setup seed A k) (hl : l ∈ members A) (rid : Bytes) (G : Region) (o : Owns G.family l)
    (piece : Bytes → R) : overSets (k l) rid G (fun _ κ => piece κ) = overAll t setup seed rid G piece := by
  have := held_sum O hl fun U s => if InFamily G.family U then piece (kappa s G.stream setup U rid) else 0
  simp only [overSets, sum_filter, (O.2 l hl).2.2.2.1, this, all_eq]
  refine sum_congr rfl fun U _ => ite_eq_right_iff.2 fun b => (if_neg ?_).symm
  revert o
  cases G.family <;> simp only [Owns, InFamily]
  · exact False.elim
  · rintro rfl h; exact h.1 b
  · rintro h rfl; simp [h] at b
theorem phi_mem [CommRing R] [Finite R] (S : Subring R) {x : ℕ → R} {a : R} (hx : ∀ j, x j ∈ S) (ha : a ∈ S) (U j : ℕ) : phi x a U j ∈ S :=
  prod_mem fun _ _ => mul_mem (sub_mem (hx _) (hx _)) (inverse_mem _ (sub_mem ha (hx _)))
theorem values_of (hm : Degree m) (h : Wide.Told m ring c v) : Values ring c v := ⟨_, h.reads hm⟩
theorem Values.told (h : Values ring c v) (hr : RingOk ring) : Wide.Told m ring c v := h.elim fun _ e => .of_decode hr e
theorem curve_lanes [CommRing R] (B : Batch.Reading R) {s S d y} {Y : ℕ → ℕ → R} {e : ℕ → R}
    (hy : ∀ j ∈ members S, B.lanes (y j) = (List.range c).map (Y j)) (hv : B.lanes v = (List.range c).map e)
    (h : ∀ i < c, Batch.OnCurve B.point (B.slot s) S d (Y · i) (e i)) : B.Shares c s S d y ((B.lanes v).getD · 0) :=
  Wide.shares_of B hy fun i hi => (h i hi).congr (fun _ _ => rfl) (by rw [hv, Bridge.getD_range _ hi])

theorem draws_share : DrawsShare := by
  intro aes P setup seed A k rid D x h O w hw r a ho hD n G y v On
  have hm := h.toFramed.degree
  have hv := h.toFramed.terms
  have N := h.draw.1.nodes w hw
  simp only [PieceOk, ho] at N
  have lt : r.val < P.regions.val.length := N.1.2.2.1
  have hs : G.slot.val < P.terms.slots.val := (h.draw.1.regions _ (region_eq lt ▸ List.getElem_mem lt : region P r.val ∈ _)).1
  have pts : ∀ j ∈ members A, (y j).points w = Batch.total aes (k j) rid G n a.val (heldBits P w) id (phis P.terms G.slot.val j) ∧
      (k j).terms.long = P.terms.long := fun j hj =>
    ⟨by simp only [y, drawnOn, ho, hD, if_true, (O.2 j hj).2.2.1, G, n], by rw [(O.2 j hj).2.1]⟩
  have wide (c b : Usize) (e : n.ring = .Z c) (p : 1 ≤ b.val) (le : b.val ≤ heldBits P w) : On (.Z b) := by
    have top : heldBits P w ≤ 41 := by
      have := h.draw.1.bits.1
      have := (RingOk.bits (.inl (e ▸ N.2.1))).2
      simp only [heldBits, show (node P w).ring = _ from e, held]
      split <;> split <;> omega
    have ls (j) (hj : j ∈ members A) : ((y j).points w).ls b.val = (List.range n.count.val).map fun i => down le (overSets (k j) rid G fun U κ =>
        (phis P.terms G.slot.val j U).l (heldBits P w) * (cellAt aes P.terms.long κ G (a.val + i) : Lam (heldBits P w))) := by
      rw [(pts j hj).1]
      simp only [Batch.total, e, (pts j hj).2, Vec.ls, List.map_map, Function.comp_def, down_eq, id]
    refine ⟨values_of hm ?_, fun j hj => ⟨by simp only [(pts j hj).1, Batch.total, e]; exact le, fun u hu => ?_⟩,
      curve_lanes (readZ P b.val) ls (Vec.ls_two _) fun i _ => ?_⟩
    · convert Pair.told_numbers (m := deg P) (c := n.count.val) p (le.trans top) (l := (List.range n.count.val).map fun i =>
        overAll P.terms setup seed rid G fun κ => cellAt aes P.terms.long κ G (a.val + i)) (by simp) using 1
      simp only [v, allPieces, Codes.numbersOf_eq, List.map_map, Function.comp_def, overAll, Nat.cast_list_sum]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (ls j hj ▸ hu)
      have p' := p.trans le
      have fin := finite_L (heldBits P w)
      obtain ⟨f, ef⟩ := (Wide.img_iff hm p').2 (show (overSets (k j) rid G fun U κ => (phis P.terms G.slot.val j U).l (heldBits P w) *
          (cellAt aes P.terms.long κ G (a.val + i) : Lam (heldBits P w))) ∈ _ from sum_mem fun _ _ => mul_mem (phi_mem _
        (fun _ => Wide.img_digits hm p' _) ⟨_, embedL_slot p' hm _⟩ _ _) (natCast_mem _ _))
      exact ⟨f, by rw [ef, down_eq, readAt_point hm p le]⟩
    · refine (Wide.carry (down le) (down_zeta hm p le) (over_curve O rid G _ _ (fun u hu => Wide.slotZ_apart hv (p.trans le) hs hu)
        fun κ => (cellAt aes P.terms.long κ G (a.val + i) : Lam (heldBits P w)))).congr (fun _ _ => rfl) ?_
      simp only [overAll, map_list_sum, List.map_map, Function.comp_def, map_natCast]
  have free (f : Pair.Free n.ring) (e : (v n.ring).Has n.ring n.count.val) : Values n.ring n.count.val (v n.ring) := values_of hm (Pair.told_of_has f e)
  refine ⟨?_, wide, fun j hj o => ?_⟩
  · have cE := over_curve O rid G _ _ fun u hu => slotE_apart hv hs hu
    have cQ := over_curve O rid G _ _ fun u hu => slotQ_apart hv hs hu
    have cS := over_curve O rid G _ _ fun u hu => Later.slotS_apart hv hs hu
    have cF := over_curve O rid G _ _ fun u hu => (lensF hv).slot _ hs u hu
    have cP := over_curve O rid G _ _ fun u hu => (lensP hv).slot _ hs u hu
    rcases (node_eq hw ▸ h.rings.2 _ (List.getElem_mem hw) : FirmRing _ n.ring) with (e | e | e | e) | (e | e) | ⟨b, p, ⟨e, le⟩ | ⟨e, le⟩⟩
    · rw [e]
      refine ⟨values_of hm (.inl ⟨.inl rfl, by simp, .inr ⟨rfl, fun u hu => ?_⟩⟩), fun j hj u hu => ?_,
        curve_lanes (readE P) (fun j hj => by rw [(pts j hj).1]; simp only [Batch.total, e, (pts j hj).2]; rfl) rfl fun i _ => cE _⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
        exact HonestDraw.bit_sum _ fun y hy => by obtain ⟨U, -, rfl⟩ := List.mem_map.1 hy; exact ⟨_, if_pos rfl⟩
      · simp only [(pts j hj).1, Batch.total, e, Vec.ks, List.mem_map] at hu
        obtain ⟨i, -, rfl⟩ := hu
        exact Lies.sum fun b _ => (HonestDraw.lies_phi hm (HonestDraw.lies_slot hm _) _ _).mul hm (by rw [pieceK, if_pos rfl]; exact .bit hm _)
    · rw [e] at free ⊢
      exact ⟨free (.inl rfl) ⟨rfl, by simp [v, allPieces, Vec.qs]⟩, fun _ _ => trivial,
        curve_lanes readQ (fun j hj => by rw [(pts j hj).1]; simp only [Batch.total, e, (pts j hj).2]; rfl) rfl fun i _ => cQ _⟩
    · rw [e] at free ⊢
      exact ⟨free (.inr (.inl rfl)) ⟨rfl, by simp [v, allPieces, Vec.ks]⟩, fun _ _ => trivial,
        curve_lanes (readE P) (fun j hj => by rw [(pts j hj).1]; simp only [Batch.total, e, (pts j hj).2]; rfl) rfl fun i _ => cE _⟩
    · rw [e] at free ⊢
      exact ⟨free (.inr (.inr (.inl rfl))) ⟨rfl, by simp [v, allPieces, Vec.fs]⟩, fun _ _ => trivial,
        curve_lanes readF (fun j hj => by
          rw [(pts j hj).1]; simp only [Batch.total, e, (pts j hj).2, phis, Draw.pointed.1, pieceF, Nat.add_assoc]; rfl) rfl fun i _ => cF _⟩
    · rw [e] at free ⊢
      exact ⟨free (.inr (.inr (.inr (.inl (.inl rfl))))) ⟨rfl, by simp [v, allPieces, Vec.ss]⟩, fun _ _ => trivial,
        curve_lanes readS (fun j hj => by rw [(pts j hj).1]; simp only [Batch.total, e, (pts j hj).2]; rfl) rfl fun i _ => cS _⟩
    · rw [e] at free ⊢
      exact ⟨free (.inr (.inr (.inr (.inl (.inr rfl))))) ⟨rfl, by simp [v, allPieces, Vec.ts]⟩, fun _ _ => trivial,
        curve_lanes readT (fun j hj => by
          rw [(pts j hj).1]; simp only [Batch.total, e, (pts j hj).2, phis, Later.inP_phi, Nat.add_assoc]; rfl) rfl fun i _ => cP _⟩
    · refine e ▸ wide b b e p ?_
      have := h.rings.1
      simp only [heldBits, show (node P w).ring = _ from e, held]
      split <;> split <;> omega
    · have eh : heldBits P w = b.val := by simp [heldBits, show (node P w).ring = _ from e]
      have := h.rings.1
      rw [e] at free ⊢
      refine ⟨free (.inr (.inr (.inr (.inr ⟨b, rfl, p, by omega⟩)))) (two_has _ (by simp)),
        fun j hj => by simp only [(pts j hj).1, Batch.total, e]; exact eh.symm, curve_lanes (readZ P b.val) (fun j hj => ?_) (Vec.ls_two _)
          fun i _ => over_curve O rid G _ _ (fun u hu => Wide.slotZ_apart hv p hs hu) _⟩
      rw [(pts j hj).1, eh]
      simp only [Batch.total, e, (pts j hj).2, readZ, Vec.ls_two, Nat.add_assoc]
      rfl
  · have val : (y j).values w = Batch.total aes (k j) rid G n a.val 0 id 1 := by
      simp only [y, drawnOn, ho, hD, (O.2 j hj).2.2.1, show Owns (region P r.val).family j from o, and_self, if_true, G, n]
    have all (b) (e : Numbered b G.unit ∨ G.unit = .Up ∨ G.unit = .Small) : False := by
      have : G.family = .All := by
        rcases h.draw.1.units _ lt with u | u | u | u | u
        case inr.inr.inr.inl => exact u.2.1 fun d => by rcases e with ⟨_, e, -⟩ | e | e <;> cases e.symm.trans d
        all_goals rcases e with ⟨_, e, -⟩ | e | e <;> first | cases e.symm.trans u | cases e.symm.trans u.1
      rw [this] at o
      exact o
    have fit : FitsUnit n.ring G.unit := N.2.2
    rw [val]
    rcases (node_eq hw ▸ h.rings.2 _ (List.getElem_mem hw) : FirmRing _ n.ring) with (e | e | e | e) | (e | e) | ⟨b, p, ⟨e, le⟩ | ⟨e, le⟩⟩
    rotate_left 6
    · rw [e] at fit; exact (all b.val (Or.imp_right And.right fit)).elim
    · rw [e] at fit; exact (all b.val (.inl fit)).elim
    all_goals simp only [v, Batch.total, allPieces, e, Pi.one_apply, one_mul, (pts j hj).2, show inF 1 = 1 from map_one toF,
      show inP 1 = 1 from map_one Later.toT, over_owned O hj rid _ o, id, pieceF, show (1 : Weights).k = 1 from rfl,
      show (1 : Weights).q = 1 from rfl, show (1 : Weights).s = 1 from rfl, Nat.add_assoc]

end Refine.SeedEngineFirm.Honest.Round
