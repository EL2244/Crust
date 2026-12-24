import Refine.SeedEngineFirm.Proof.Honest.Whole.Rings
import Refine.SeedEngineFirm.Proof.Honest.Rows.Track
import Refine.SeedEngineFirm.Proof.HonestSearch.Same
/-! # Claims on other memories and on later plans -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngine.Batch.Check (ListOn keptAt dotAt)
open Slots (Claims TestOk Twins order head)
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P Q : Plan} {t : Test} {x x' : ℕ → Mem} {v v' m m' : Mem} {A : Table}

/-! ## Other memories -/
theorem wireOn_congr {now now' L s w} (h : WireOn C pt slot P t now v L s w) (a : ∀ j ∈ members (preparers P), now j w = now' j w)
    (b : v.points w = v'.points w) : WireOn C pt slot P t now' v' L s w := by
  obtain ⟨l, z, c, d⟩ := h
  rw [b] at l c
  exact ⟨l, z, c, fun j hj => by rw [← d j hj]; simp only [a j hj]⟩
theorem rowsOn_congr (h : RowsOn C pt slot P t x v) (a : ∀ j ∈ members (preparers P), Twins P t (x j) (x' j)) (b : Twins P t v v') :
    RowsOn C pt slot P t x' v' := by
  refine ⟨fun i hi => ?_, fun u hu => (h.2 u hu).congr (fun j hj => by simp only [head, (a j hj).2 u hu]) (by simp only [head, b.2 u hu])⟩
  have := h.1 i hi
  dsimp only at this ⊢
  split at this
  · exact ⟨fun w hw => wireOn_congr (this.1 w hw) (fun j hj => ((a j hj).1 i hi).1 w hw) ((b.1 i hi).1 w hw), this.2.1,
      fun u hu j hj => (((a j hj).1 i hi).2 u hu).symm.trans ((this.2.2 u hu j hj).trans ((b.1 i hi).2 u hu))⟩
  · exact fun u hu s hs => (this u hu s hs).congr (fun j hj => by rw [((a j hj).1 i hi).1 _ (Rows.row_linear hu)])
      (by rw [(b.1 i hi).1 _ (Rows.row_linear hu)])
theorem rowsHold_congr (h : RowsHold C P t v) (b : Twins P t v v') : RowsHold C P t v' := fun i hi => by
  have := h i hi
  have s := b.1 i hi
  have r := Slots.same_row (D := ringOf C (line P i)) (l := (line P i, [])) s
  have p := Slots.same_plain (D := ringOf C (line P i)) (l := (line P i, [])) s
  dsimp only at this r p ⊢
  rw [← r, ← p]
  split at this
  swap
  · exact this
  refine fun n hn => Eq.trans (congrArg₂ (fun a b => _ * (a + b)) (Rows.elim_congr fun d hd => ?_) (congrArg _ (List.map_congr_left fun u hu => ?_))) (this n hn)
  · have a := s.1 d.left.wire.val (by simp [rowWires, nats, show _ = some d from hd])
    have b := s.1 d.right.wire.val (by simp [rowWires, nats, show _ = some d from hd])
    simp only [dotAt, a, b]
  · rw [s.1 _ (Rows.row_part hu)]
theorem groups_of (ht : TestOk C P t) (h : RowsOn C pt slot P t x v) {l now}
    (e : Slots.Waits t l → ∀ j ∈ members (preparers P), ∀ w, Slots.Factor P t w → (x j).points w = now j w) : GroupsOn C pt slot P t l now v := by
  intro wt i hi L p hp w hw
  have := h.1 i (List.mem_append_left _ hi)
  obtain ⟨s, es⟩ := Option.ne_none_iff_exists'.1 (ht.small i hi).2.2
  simp only [es] at this
  have rd : w ∈ reads L.form := List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hw⟩))
  have q := this.1 w (List.mem_append_left _ rd)
  rw [show (if w ∈ nats (line P i).parts.val then (node P w).slot.val else s.val) = s.val from ite_eq_right_iff.2 fun c =>
    congrArg _ ((this.2.1 w c).resolve_left fun n => n (List.mem_append_left _ rd))] at q
  rw [show L.slot = some s from es]
  exact wireOn_congr q (fun j hj => e wt j hj w ⟨i, hi, p, hp, by simpa using hw⟩) rfl
/-- The values of the table, where the wires that come after the weights of t take what their points give. -/
def valued (C : Field R T) (P : Plan) (t : Test) (A : Table) : Mem :=
  { A.mem with points := fun w => if t.weighed.val < (node P w).ready.val then interp C P A w else A.values w }
theorem valued_twins (F : FirmOk P) {c} (I : TestIn P c t) : Twins P t A.mem (valued C P t A) := by
  refine ⟨fun i hi => ⟨fun w hw => (if_neg (Nat.not_lt.2 ((I.rows i hi).2.1 w hw))).symm, fun _ _ => rfl⟩, fun a ha => (if_neg ?_).symm⟩
  have lt := (Safe.test_facts I).2.2.1 a ha
  obtain ⟨G, i, e, -⟩ := early_drawn F lt (I.lasts a ha).2.2.2.2.1
  have := (F.nodes _ lt).2.2.2.2
  rw [e] at this
  omega

/-! ## What the table holds of a memory -/
theorem from_eq {w u u'} (a : DrawnFrom P w u) (b : DrawnFrom P w u') : u = u' := by
  obtain ⟨G, i, e, rfl⟩ := a
  obtain ⟨G', i', e', rfl⟩ := b
  rcases e with e | e <;> rcases e' with e' | e' <;> cases e.symm.trans e' <;> rfl
theorem early_off {w} (h : Safe.Early P w) : ¬ Blind P w := by
  unfold Safe.Early at h
  split at h
  exacts [fun b => b.elim (nomatch from_eq h ·) (nomatch from_eq h ·), fun b => h.elim (fun h => b.elim (nomatch from_eq h ·) (nomatch from_eq h ·))
    fun h => b.elim (nomatch from_eq h ·) (nomatch from_eq h ·)]
theorem free_off {w} (h : SeedEngineFirm.Proof.Safe.Free P w) : ¬ Blind P w := fun b => early_off (h.2.2 (b.elim Safe.drawn_of Safe.drawn_of)) b
/-- All points of m but those of blinds, and all its public vectors, stand in m'. -/
def Near (P : Plan) (m m' : Mem) : Prop := (∀ w, ¬ Blind P w → (m.points w).There → m'.points w = m.points w) ∧
  ∀ u, (m.publics u).There → m'.publics u = m.publics u
theorem Posted.near {aes k w z y} (h : Posted aes k w z y) (c : Within y.mem m) : Near z.plan z.mem m :=
  ⟨fun a n t => (c.1 a ((h.mem.2 a n).symm ▸ t)).trans (h.mem.2 a n), fun u t => (c.2 u (h.mem.1.symm ▸ t)).trans (congrFun h.mem.1 u)⟩

/-! ## Later plans -/
section
variable (L : Later Q P) (F : FirmOk Q) {c} (I : TestIn Q c t)
include L F I
theorem row_free {i} (hi : i ∈ order t) : rowWires (line P i) = rowWires (line Q i) ∧ (line P i).public = (line Q i).public ∧
    (line P i).form = (line Q i).form ∧ ∀ w ∈ rowWires (line Q i), ¬ Blind Q w := by
  have lt := (Safe.test_facts I).1 i hi
  obtain ⟨u, e⟩ := L.line i lt
  exact ⟨by rw [e]; rfl, by rw [e], by rw [e], fun w hw => free_off (Safe.free_line F (line_mem lt) hw)⟩
theorem near_twins (N : Near Q m m') (h : Slots.RowsThere Q t m) : Twins P t m' m := by
  obtain ⟨a, b⟩ := Rows.lined_of h
  refine ⟨fun i hi => ?_, fun u hu => N.1 _ (early_off (Safe.early_mask (I.lasts u hu).2.2.2.2.1)) (a u hu)⟩
  obtain ⟨e1, e2, -, n⟩ := row_free L F I hi
  rw [Slots.SameOn, e1, e2]
  exact ⟨fun w hw => N.1 w (n w hw) ((b i hi).1 w hw), fun u hu => N.2 _ ((b i hi).2 u hu)⟩
theorem near_factor (N : Near Q m m') {l} (h : Slots.GroupsThere Q t m l) (wt : Slots.Waits t l) {w} (f : Slots.Factor P t w) :
    m'.points w = m.points w := by
  obtain ⟨i, hi, f⟩ := f
  obtain ⟨-, -, e, n⟩ := row_free L F I (List.mem_append_left _ hi)
  rw [e] at f
  obtain ⟨p, hp, f⟩ := f
  refine N.1 w (n w (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩))))) (h wt w ⟨i, hi, p, hp, f⟩)
  rcases f with rfl | rfl <;> simp
theorem first_later (τ) : (Slots.first C Q t m false τ 0).map (·.1) = (Slots.first C P t m false τ 0).map (·.1) := by
  cases r : Q.run
  · rw [L.same r]
  have sees {P} (L : Later Q P) : Rows.Sees Q P t m m := ⟨⟨L.fixed.1, L.fixed.2.1⟩, fun i hi =>
    have lt := (Safe.test_facts I).1 i hi
    let ⟨a, b, _⟩ := Rows.line_wires F r lt
    ⟨L.line i lt, a, fun _ _ => rfl, fun u hu => by rw [(L.node _ (b _ (Rows.row_part hu))).2], fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [Rows.first_seen (sees L), Rows.first_seen (sees .refl)]
omit F in
theorem fold_later {l} (hl : l < t.blocks.val.length) (σ τ i) : Slots.fold C Q t σ m l τ i = Slots.fold C P t σ m l τ i := by
  simp only [Slots.fold, keptAt, (L.step _ (I.levels l hl).1.1.1).2]
omit F I in
theorem values_later (σ l j) : Slots.values C Q t σ m l j = Slots.values C P t σ m l j := by simp only [Slots.values, L.fixed.1, L.fixed.2.1]
omit F in
theorem opened_later {a} (ha : a ∈ t.lasts.val) : Slots.opened C Q m a = Slots.opened C P m a := by
  simp only [Slots.opened, Check.shownAt, (L.step _ (I.lasts a ha).1.1.1).2]
omit F in
theorem total_later (σ j gap word) : Spread.totalIn Q t m C σ j gap word = Spread.totalIn P t m C σ j gap word := by
  have r : Slots.rowsAt C Q t σ m = Slots.rowsAt C P t σ m := funext fun s => by
    unfold Slots.rowsAt
    rw [List.map_congr_left fun u hu => by rw [opened_later L I (List.mem_of_mem_filter hu)]]
  simp only [Spread.totalIn, Slots.terms, Slots.blinded, r, L.fixed.1, L.prep]
  rw [List.map_congr_left fun u hu => by rw [opened_later L I hu]]
end

end Refine.SeedEngineFirm.Honest.Whole
