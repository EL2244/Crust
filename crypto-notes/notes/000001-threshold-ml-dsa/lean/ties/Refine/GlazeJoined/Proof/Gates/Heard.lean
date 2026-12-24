import Refine.GlazeJoined.Proof.Gates.Stages
import Refine.GlazeJoined.Proof.Gates.Keep
import Refine.MoulinUnaided.Proof.Program.Runs
/-! # What the program has heard, and the final check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh
open Refine.MoulinUnaided.Wire (Walks Box Seat Holding)
variable {r : Request} {s : ℕ}
attribute [local irreducible] shownSlots

/-! ## Forms at single places -/
theorem place_inj {u v} (hu : Inside r u) (hv : Inside r v) (e : placeOf r u = placeOf r v) : u = v := by
  rcases u with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases v with ⟨c, d⟩ | ⟨c, d⟩ <;> have := b.2 <;> have := d.2 <;> simp only [Inside, placeOf] at hu hv e
  · rw [show a = c from Fin.ext (by omega), show b = d from Fin.ext (by omega)]
  · omega
  · omega
  · rw [show a = c from Fin.ext (by omega), show b = d from Fin.ext (by omega)]
theorem val_single (f : Form) {v} (hv : Inside r v) : val r f (Pi.single (placeOf r v) 1) = f.1 v := by
  show ∑ u, f.1 u * (if Inside r u then (Pi.single (placeOf r v) 1 : ℕ → Fp) (placeOf r u) else 0) + f.2 * (Pi.single (placeOf r v) 1 : ℕ → Fp) (oneOf r) = _
  rw [Pi.single_eq_of_ne (place_lt hv).ne', mul_zero, add_zero, Fintype.sum_eq_single v fun u ne => ?_, if_pos hv, Pi.single_eq_same, mul_one]
  split_ifs with hu
  · rw [Pi.single_eq_of_ne fun e => ne (place_inj hu hv e), mul_zero]
  · exact mul_zero _
theorem val_constant (f : Form) : val r f (Pi.single (oneOf r) 1) = f.2 := by
  show ∑ u, f.1 u * (if Inside r u then (Pi.single (oneOf r) 1 : ℕ → Fp) (placeOf r u) else 0) + f.2 * (Pi.single (oneOf r) 1 : ℕ → Fp) (oneOf r) = _
  rw [Pi.single_eq_same, mul_one, sum_eq_zero fun u _ => ?_, zero_add]
  split_ifs with hu
  · rw [Pi.single_eq_of_ne (place_lt hu).ne, mul_zero]
  · exact mul_zero _
/-- The opened squares as forms. -/
def ones (r : Request) : List Form := (shownSlots r).map fun x => Moulin.Engine.one (.inr x)
theorem shown_inside (h : Fits r) {x} (hx : x ∈ shownSlots r) : Inside r (.inr x) := by
  obtain ⟨k, hk, a, ha, rfl⟩ := mem_shown.1 hx
  exact (product_at h hk (paired_self ha)).1
theorem ones_val (h : Fits r) : (shownAt r).map cell = (ones r).map (val r) := by
  rw [shownAt, ones, List.map_map, List.map_map]
  exact List.map_congr_left fun x hx => (val_one (shown_inside h hx)).symm
theorem shown_nodup : (shownSlots r).Nodup := by
  unfold shownSlots; exact ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _

/-! ## What the model reads of the replies -/
/-- The values V begin with y. -/
def Fit (y : List Fp) (V : ℕ → Fp) : Prop := ∀ i < y.length, V i = y.getD i 0
theorem Fit.own (y : List Fp) : Fit y (y.getD · 0) := fun _ _ => rfl
theorem Fit.split {y z : List Fp} {V} (h : Fit (y ++ z) V) : Fit y V ∧ ∀ i < z.length, V (y.length + i) = z.getD i 0 :=
  ⟨fun i hi => (h i (by rw [List.length_append]; omega)).trans (List.getD_append _ _ _ _ hi), fun i hi =>
    (h _ (by rw [List.length_append]; omega)).trans (by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left])⟩
theorem squares_eq {o V} (len : o.length = (shownSlots r).length) (h : Fit o V) : squares r V = cells r o := by
  funext a c
  unfold squares cells
  split_ifs with m
  · exact h _ (len ▸ List.idxOf_lt_length_of_mem m)
  · rw [List.idxOf_eq_length m, List.getD_eq_default _ _ len.le]
/-- Under V, the model has these squares, has heard t and has seen this before round s. -/
structure Heard (r : Request) (s : ℕ) (y : List Fp) (q : Fin 192 → Moulin.Engine.Cell → Fp) (t : Fresh × ℕ → Fp) (seen : List (Form × Fp)) (V : ℕ → Fp) : Prop where
  squares : squares r V = q
  told : ∀ z, t z = if z ∈ before r s then told r V z else 0
  seen : seen = (ones r ++ (before r s).map (masked r V)).zip y
variable {y x : List Fp} {q t seen V}
theorem Heard.forms (fit : Fits r) (hs : s < r.R) (h : Heard r s y q t seen V) :
    (round r s).map (fun z => let w := r.wires q t z.2; w.carried r.n r.far r.w z.1 - w.x z.1) = (round r s).map (masked r V) := by
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨m, hk⟩ := mem_round.1 hz
  have := (reading r.far (wires r V z.2) fit.2.1 ⟨hs, m⟩).2 (fun a => t (a, z.2)) fun s' lt a ha =>
    (h.told _).trans (if_pos ((mem_before (z := (a, z.2))).2 ⟨s', lt, ha.2, hk⟩))
  rw [← h.squares]
  exact congrArg (· - _) this
theorem Heard.next (fit : Fits r) (hs : s < r.R) (len : y.length = (shownSlots r).length + (before r s).length) (lx : x.length = (round r s).length)
    (hV : Fit (y ++ x) V) (h : Heard r s y q t seen V) :
    Heard r (s + 1) (y ++ x) q (Request.note (round r s) x t) (seen ++ ((round r s).map (masked r V)).zip x) V := by
  obtain ⟨rest, e⟩ : before r s ++ round r s <+: order r := before_succ ▸ before_prefix (by omega)
  refine ⟨h.squares, fun z => ?_, ?_⟩
  · rw [before_succ, Request.note]
    split_ifs with a b b
    · have nd := (e ▸ order_nodup fit).of_append_left
      have out : z ∉ before r s := fun c => List.disjoint_of_nodup_append nd c a
      rw [Prog.told, if_pos (e ▸ List.mem_append_left _ b), number, ← e, List.idxOf_append_of_mem b, List.idxOf_append_of_notMem out, ← Nat.add_assoc, ← len]
      exact (hV.split.2 _ (lx ▸ List.idxOf_lt_length_of_mem a)).symm
    · exact absurd (List.mem_append_right _ a) b
    · exact (h.told z).trans (if_pos ((List.mem_append.1 b).resolve_right a))
    · exact (h.told z).trans (if_neg fun c => b (List.mem_append_left _ c))
  · rw [h.seen, before_succ, List.map_append, ← List.append_assoc, List.zip_append (by simp [ones, len])]
theorem St.pending {mine p ls ms c u} (st : St r ⟨V, shares r mine⟩ p (ls ++ ms) ls.length c)
    (h : Words u (((Prog.opens ⟨V, shares r mine⟩ p).drop p.values.val.length).map fun f => f (shares r mine))) :
    Holding u ((ms.map (masked r V)).map (holder r mine).share) := by
  rw [st.opens, st.heard, List.map_append, ← List.append_assoc,
    List.drop_left' (by rw [List.length_append, List.length_map, List.length_map, shownAt, List.length_map])] at h
  simp only [List.map_map, Function.comp_def, share_eq] at h ⊢
  exact h

variable [X : glaze_joined.Ext]
theorem weighs (w : Wide) {R : Prog.Run} {p : program.Program} {seen : List (Form × Fp)} (g : Formed R p) (hone : oneAt p = oneOf r)
    (all : p.values.val.length = p.count.val) (ho : Prog.opens R p = seen.map (val r ·.1))
    (hv : ∀ i : Fin seen.length, R.vals i = seen[i].2) : Weighs r p seen := by
  intro f p' shed
  have keep : Formed R p' ∧ Prog.opens R p' = Prog.opens R p ∧ p'.layout = p.layout ∧ p'.count = p.count ∧ p'.values = p.values := by
    induction shed with
    | refl => exact ⟨g, rfl, rfl, rfl, rfl⟩
    | tail _ e ih =>
      obtain ⟨a, b, c, d, f⟩ := (spec_ok _).1 (e ▸ shed_spec ih.1)
      exact ⟨a, b.trans ih.2.1, c.trans ih.2.2.1, d.trans ih.2.2.2.1, f.trans ih.2.2.2.2⟩
  obtain ⟨g', o', l', c', v'⟩ := keep
  have len : p'.count.val = seen.length := by rw [← g'.opens_length, o', ho, List.length_map]
  have one' : oneAt p' = oneOf r := by rw [oneAt, l']; exact hone
  let c (i : ℕ) : Fp := if h : i < seen.length then Wire.filled P seen.length f ⟨i, h⟩ else 0
  refine spec_mono (weigh_spec g' (by rw [v', c', all]) w f (c := c) fun i => ?_) fun y ⟨u, κ, hw, ht, e⟩ => ?_
  · simp only [c, dif_pos (i.2.trans_eq len), Wire.filled, len]
  rw [one', len, o', ho] at *
  rw [show ∑ i, Wire.filled P seen.length f i • seen[i] = ∑ i : Fin seen.length, c i • seen[i] from
    sum_congr rfl fun i _ => by simp only [c, dif_pos i.2]]
  clear_value c
  set sum := ∑ i : Fin seen.length, c i • seen[i] with hsum
  have s1 : sum.1 = ∑ i : Fin seen.length, c i • seen[i].1 := by rw [hsum, Prod.fst_sum]; rfl
  have s2 : sum.2 = ∑ i ∈ range seen.length, c i * R.vals i := by
    rw [hsum, Prod.snd_sum, sum_range]; exact sum_congr rfl fun i _ => by rw [hv]; rfl
  have at' (σ) : val r sum.1 σ = ∑ j ∈ range (oneOf r), u j * σ j + κ * σ (oneOf r) := by
    rw [← e, s1, map_sum, Finset.sum_apply, sum_range]
    exact sum_congr rfl fun i _ => by simp
  refine ⟨hw.1, fun v hv => (hw.2 _ (place_lt hv)).congr ?_, ht.congr ?_⟩
  · have lt := place_lt hv
    rw [← val_single _ hv, at', Pi.single_eq_of_ne lt.ne', mul_zero, add_zero,
      sum_eq_single (s := range (oneOf r)) (placeOf r v) (fun j _ e => by rw [Pi.single_eq_of_ne e, mul_zero])
        (fun h => absurd (mem_range.2 lt) h), Pi.single_eq_same, mul_one]
  · rw [s2, ← val_constant (r := r), at', Pi.single_eq_same, mul_one,
      sum_eq_zero (s := range (oneOf r)) fun j hj => by rw [Pi.single_eq_of_ne (mem_range.1 hj).ne, mul_zero], zero_add]

end Refine.JoinedGates.Prog
