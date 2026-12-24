import Refine.SeedEngineFirm.Proof.Dispute.RowFactor
import Refine.SeedEngine.Proof.Bundle.Form
import Refine.SeedEngine.Proof.Dots.Plain
/-! # The points of the rows of a line on bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- Row i of a small line in its own slot, where g reads vectors. -/
def ownBy {S : Type} [CommRing S] (g : Vec → List S) (x : Mem) (L : Line) (i : ℕ) : S :=
  L.dot.elim 0 (fun d => (dotLanes d (g (x.points d.left.wire.val)) (g (x.points d.right.wire.val))).getD i 0) +
    (L.form.products.val.map fun p => (g (x.points p.1.val)).getD i 0 * (g (x.points p.2.val)).getD i 0).sum +
    L.form.linear.elim 0 (fun a => (g (x.points a.val)).getD i 0) - L.wire.elim 0 (fun a => (g (x.points a.val)).getD i 0) -
    L.public.elim 0 fun a => (g (x.publics a.val)).getD i 0
/-- A line with a slot and no star, whose vectors are there. -/
structure RowThere (P : Plan) (x : Mem) (L : Line) : Prop where
  plan : Framed P
  ok : Slots.LineOk P L
  star : L.form.star = none
  slot : L.slot ≠ none
  count : L.count.val < cap
  form : ∀ w ∈ formWires L.form, (x.points w).There
  wire : ∀ a ∈ L.wire, (x.points a.val).There
  shown : ∀ a ∈ L.public, (x.publics a.val).There
  values : ∀ a ∈ L.public, ∀ l, x.publics a.val ≠ .lanes l
  parts : ∀ a ∈ L.parts.val, (x.points a.val).There
  dot : ∀ d ∈ L.dot, (x.points d.left.wire.val).There ∧ (x.points d.right.wire.val).There
variable {P : Plan} {s : store.Store} {x : Mem} {L : Line}
theorem RowThere.formOk (h : RowThere P x L) : FormOk P L.form L.ring L.count.val := by
  have := h.ok.2.2.2
  cases e : L.slot with
  | none => exact absurd e h.slot
  | some a => rw [e] at this; exact this.2.1
theorem RowThere.products (h : RowThere P x L) : ∀ p ∈ L.form.products.val,
    (IsWire P p.1.val L.ring L.count.val ∧ (x.points p.1.val).There) ∧ IsWire P p.2.val L.ring L.count.val ∧ (x.points p.2.val).There := fun _ m =>
  ⟨⟨h.formOk.2.2 _ (formWires_mem m).1, h.form _ (formWires_mem m).1⟩, h.formOk.2.2 _ (formWires_mem m).2, h.form _ (formWires_mem m).2⟩
theorem RowThere.linear (h : RowThere P x L) : ∀ a ∈ L.form.linear, IsWire P a.val L.ring L.count.val ∧ (x.points a.val).There := fun a m =>
  have : a.val ∈ formWires L.form := List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.2 m))
  ⟨h.formOk.2.2 _ this, h.form _ this⟩
theorem RowThere.point (_ : RowThere P x L) (hs : Stands P s x) {w : Wire} (hw : IsWire P w.val L.ring L.count.val) :
    store.Store.point s w ⦃ d => IsVec (deg P) (deg P) L.ring L.count.val d (x.points w.val) ⦄ :=
  spec_mono (point_is hs w hw.1) fun _ e => by rwa [hw.2.1, hw.2.2] at e
theorem RowThere.public (h : RowThere P x L) (hs : Stands P s x) {a : Public} (ha : a ∈ L.public) :
    store.Store.public s a ⦃ d => IsVec (deg P) 1 L.ring L.count.val d (x.publics a.val) ⦄ :=
  have g := (line_sizes h.plan h.ok).2.2.2.2.2.1 a ha
  spec_mono (public_any hs a g.1) fun _ e => g.2.1 ▸ g.2.2 ▸ e.resolve_right fun ⟨_, _, _, _, k⟩ => h.values a ha _ k
theorem getD_map0 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (l : List S) (i : ℕ) : (l.map φ).getD i 0 = φ (l.getD i 0) := by
  rw [← map_zero φ, List.getD_map]
theorem dotLanes_map {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (d : Dot) (a c : List S) :
    dotLanes d (a.map φ) (c.map φ) = (dotLanes d a c).map φ := by
  have side (l : List S) (v n i b o) : sideLane (l.map φ) v n i b o = φ (sideLane l v n i b o) := by
    unfold sideLane
    rw [List.length_map]
    cases Batch.entryOf v (l.length / n) i b <;> simp only [Option.elim, map_zero, getD_map0]
  simp only [dotLanes, dotLane, side, List.map_map, Function.comp_def, map_sum, map_mul]
theorem ownBy_map {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (g : Vec → List S) (i : ℕ) :
    ownBy (fun v => (g v).map φ) x L i = φ (ownBy g x L i) := by
  simp only [ownBy, dotLanes_map, getD_map0, map_sub, map_add, map_list_sum, List.map_map, Function.comp_def, map_mul]
  cases L.dot <;> cases L.form.linear <;> cases L.wire <;> cases L.public <;> simp only [Option.elim, map_zero]

/-! ## Bits -/
theorem xor_eq : rows.xor = check.dots.add_words := rfl
theorem has_bits (hP : Framed P) (hs : Stands P s x) {d : Dot} {a : program.View} (h : SideOk P .Bit d a) (t : (x.points a.wire.val).There) :
    HasBits (deg P) s a.wire (x.points a.wire.val).ks ∧ d.outer.val ∣ (x.points a.wire.val).ks.length := by
  obtain ⟨h1, h2, h3⟩ := h
  have g := hs.points.2 _ (hs.points.1 ▸ h1)
  rw [h2] at g
  obtain ⟨l, e, -, p⟩ := g.bit t
  rw [HasBits, p.length]
  exact ⟨⟨(hP.nodes _ h1).2.2.1, l, by rw [← e]; exact List.getElem?_eq_getElem _, p⟩, h3⟩
theorem xor_step {m p c f y} (o : alloc.vec.Vec U64) (ho : Dots.Lanes m ((c + 63) / 64) o.val f) {get : Result store.Data} (hp : p ≤ m)
    (hg : get ⦃ d => IsVec m p .Bit c d y ⦄) (t : y.There) : (do
      let (s, back) ← lift (alloc.vec.Vec.deref_mut o)
      let d ← get
      let s1 ← store.Data.words d
      let s2 ← rows.xor s s1
      ok (back s2)) ⦃ r => Dots.Lanes m ((c + 63) / 64) r.val fun i => f i + y.ks.getD i 0 ⦄ := by
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, xor_eq]
  refine spec_bind hg fun d hd => spec_bind (words_spec d) fun l hl => ?_
  exact spec_bind (Dots.add_words_spec o.slice l ho (hl ▸ hd.wordsOf t) hp) fun _ e => (spec_ok _).2 e
theorem ks_past {m p c d y i} (h : IsVec m p .Bit c d y) (t : y.There) (hi : c ≤ i) : y.ks.getD i 0 = 0 :=
  getD_past ((h.wordsOf t).length ▸ hi)
theorem bit_points_spec (W : Words64) (hs : Stands P s x) (h : RowThere P x L) (r : L.ring = .Bit) (base : field.Base) (he : IsSmall base.e (deg P)) :
    rows.bit_points s base L ⦃ o => Planes (deg P) (deg P) L.count.val o.val ((List.range L.count.val).map (ownBy Vec.ks x L)) ⦄ := by
  have cnt := h.count
  obtain ⟨d2, d8⟩ := h.plan.deg_bounds
  obtain ⟨-, -, -, -, s5, s6, -⟩ := line_sizes h.plan h.ok
  rw [cap_eq] at cnt
  have hm := he.2.1
  have past {w : ℕ} {i} (g : IsWire P w L.ring L.count.val) (t : (x.points w).There) (hi : L.count.val ≤ i) : (x.points w).ks.getD i 0 = 0 := by
    have := hs.point g.1
    rw [g.2.1, g.2.2, r] at this
    exact ks_past this t hi
  unfold rows.bit_points
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun w hw => ?_
  have hw : w.val = (L.count.val + 63) / 64 := by simpa using hw
  refine spec_bind (mul_ok W _ _ (by rw [hm, hw]; nlinarith [Nat.div_le_self (L.count.val + 63) 64])) fun n hn => ?_
  refine spec_bind (fromElem_spec _ _ rfl n) fun o ho => ?_
  rw [hn, hm, hw] at ho
  have zero := Planes.zero (deg P) (deg P) L.count.val
  rw [← ho] at zero
  refine spec_bind (Pₘ := fun o1 : alloc.vec.Vec U64 => Dots.Lanes (deg P) ((L.count.val + 63) / 64) o1.val fun i => L.dot.elim 0 fun d =>
    (dotLanes d (x.points d.left.wire.val).ks (x.points d.right.wire.val).ks).getD i 0) ?_ fun o1 ⟨l1, g1⟩ => ?_
  · cases ed : L.dot with
    | none => exact (spec_ok _).2 ⟨zero.words, fun i hi => by rw [zero.lane_getD hi, getD_zeros]; rfl⟩
    | some d =>
      obtain ⟨⟨-, ok, -, -, l⟩, l', c, -⟩ := h.ok.2.1 d ed
      rw [r] at l l'
      have left := has_bits h.plan hs l (h.dot d ed).1
      have right := has_bits h.plan hs l' (h.dot d ed).2
      have len : (dotLanes d (x.points d.left.wire.val).ks (x.points d.right.wire.val).ks).length = L.count.val := by simp [dotLanes, c]
      have all := (Dots.dotsBits_holds W base.e _ s d _ _ he ok left.1 right.1 left.2 right.2).1 o.slice (by rw [len]; exact ho)
      simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind all fun r q => (spec_ok _).2 ?_
      rw [len] at q
      exact ⟨q.words, fun i hj => q.lane_getD hj⟩
  refine spec_bind (Product.products_spec hs base.e he o1 L.form.products l1 (r ▸ h.products)) fun o2 g2 => ?_
  refine spec_bind (Pₘ := fun o3 : alloc.vec.Vec U64 => Dots.Lanes (deg P) ((L.count.val + 63) / 64) o3.val fun i =>
    lane (deg P) ((L.count.val + 63) / 64) o2.val i + L.form.linear.elim 0 fun a => (x.points a.val).ks.getD i 0) ?_ fun o3 g3 => ?_
  · cases e : L.form.linear with
    | none => exact (spec_ok _).2 ⟨g2.1, by simp⟩
    | some a => exact xor_step o2 ⟨g2.1, fun _ _ => rfl⟩ le_rfl (r ▸ h.point hs (h.linear a e).1) (h.linear a e).2
  refine spec_bind (Pₘ := fun o4 : alloc.vec.Vec U64 => Dots.Lanes (deg P) ((L.count.val + 63) / 64) o4.val fun i =>
    lane (deg P) ((L.count.val + 63) / 64) o3.val i + L.wire.elim 0 fun a => (x.points a.val).ks.getD i 0) ?_ fun o4 g4 => ?_
  · cases e : L.wire with
    | none => exact (spec_ok _).2 ⟨g3.1, by simp⟩
    | some a => exact xor_step o3 ⟨g3.1, fun _ _ => rfl⟩ le_rfl (r ▸ h.point hs (s5 a e)) (h.wire a e)
  refine spec_mono (P₀ := fun o5 : alloc.vec.Vec U64 => Dots.Lanes (deg P) ((L.count.val + 63) / 64) o5.val fun i =>
    lane (deg P) ((L.count.val + 63) / 64) o4.val i + L.public.elim 0 fun a => (x.publics a.val).ks.getD i 0) ?_ fun o5 g5 => ?_
  · cases e : L.public with
    | none => exact (spec_ok _).2 ⟨g4.1, by simp⟩
    | some a => exact xor_step o4 ⟨g4.1, fun _ _ => rfl⟩ (by omega) (r ▸ h.public hs e) (h.shown a e)
  refine Planes.of_lanes he.1 g5.1 (by simp) fun i hi => ?_
  have all : lane (deg P) ((L.count.val + 63) / 64) o5.val i = ownBy Vec.ks x L i := by
    simp only [g5.2 i hi, g4.2 i hi, g3.2 i hi, g2.2 i hi, g1 i hi, ownBy, CharTwo.sub_eq_add]; rfl
  rw [all, getD_range_map]
  split
  · rfl
  have hi : L.count.val ≤ i := by omega
  have a1 : (L.dot.elim 0 fun d => (dotLanes d (x.points d.left.wire.val).ks (x.points d.right.wire.val).ks).getD i 0) = 0 := by
    cases e : L.dot with
    | none => rfl
    | some d => exact getD_past (by simp [dotLanes, ← (h.ok.2.1 d e).2.2.1, hi])
  have a2 : (L.form.products.val.map fun p => (x.points p.1.val).ks.getD i 0 * (x.points p.2.val).ks.getD i 0).sum = 0 :=
    List.sum_eq_zero fun _ m => by
      obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
      rw [past (h.products p m').1.1 (h.products p m').1.2 hi, zero_mul]
  have a3 : (L.form.linear.elim 0 fun a => (x.points a.val).ks.getD i 0) = 0 := by
    cases e : L.form.linear with
    | none => rfl
    | some a => exact past (h.linear a e).1 (h.linear a e).2 hi
  have a4 : (L.wire.elim 0 fun a => (x.points a.val).ks.getD i 0) = 0 := by
    cases e : L.wire with
    | none => rfl
    | some a => exact past (s5 a e) (h.wire a e) hi
  have a5 : (L.public.elim 0 fun a => (x.publics a.val).ks.getD i 0) = 0 := by
    cases e : L.public with
    | none => rfl
    | some a =>
      obtain ⟨d, -, g⟩ := spec_imp_exists (h.public hs e)
      exact ks_past (r ▸ g) (h.shown a e) hi
  rw [ownBy, a1, a2, a3, a4, a5]; simp

end Refine.SeedEngineFirm.Dispute
