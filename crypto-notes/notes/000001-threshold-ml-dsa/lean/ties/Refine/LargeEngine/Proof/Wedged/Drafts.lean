import Refine.LargeEngine.Proof.Wedged.List
import Refine.LargeEngine.Proof.Wedged.Extend
import Refine.LargeEngine.Proof.Wedged.Blocks
import Refine.LargeEngine.Proof.Supply.Mix
/-! Points, spans and the drafts of each block. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {p : Pool} [L : Laws B p.ρ] (hp : p.Ok)

section
variable {ρ : Ring} [L' : Laws B ρ]
include L'
theorem nodes_spec {t : Terms} (v : Valid t) {slots : ℕ} (hs : slots ≤ t.slots.val) (nodes e : Usize) (hn : nodes.val ≤ t.n.val)
    (he : e.val = t.n.val + slots) : wedge.deal_loop0 B ⟨0#usize, e⟩ t.n t.f t.slots t.base t.numbers nodes (.new _) (.new _) ⦃ a b =>
      AreElems ρ a.val ((pointsOf t ρ).take nodes.val) ∧ AreElems ρ b.val ((pointsOf t ρ).drop nodes.val ++ slotsAt ρ slots) ⦄ := by
  have sz := sizes v
  have big := @usize_big
  have lp : (pointsOf t ρ).length = t.n.val := by simp [pointsOf]
  have ls : (slotsAt ρ slots).length = slots := by simp [slotsAt]
  unfold wedge.deal_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Element × alloc.vec.Vec Element) =>
    AreElems ρ s.1.val (((pointsOf t ρ ++ slotsAt ρ slots).take k).take nodes.val) ∧
    AreElems ρ s.2.val (((pointsOf t ρ ++ slotsAt ρ slots).take k).drop nodes.val)) _ _ _ _ (by simp) (by simp [AreElems]) ?_ ?_
  · rintro j it it' ⟨a, b⟩ hj nx ⟨p1, p2⟩
    have lt : j.val < (pointsOf t ρ ++ slotsAt ρ slots).length := by rw [List.length_append]; omega
    have lj : ((pointsOf t ρ ++ slotsAt ρ slots).take j.val).length = j.val := by rw [List.length_take]; omega
    have l1 := elems_length p1
    have l2 := elems_length p2
    rw [List.length_take, lj] at l1
    rw [List.length_drop, lj] at l2
    simp only [wedge.deal_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, List.take_succ_eq_append_getElem lt]
    refine spec_bind (Pₘ := fun x => IsElem ρ x (pointsOf t ρ ++ slotsAt ρ slots)[j.val]) ?_ fun x hx => ?_
    · split <;> rename_i c
      · have c : j.val < t.n.val := by scalar_tac
        rw [List.getElem_append_left (by omega)]
        simpa [pointsOf] using Calls.Terms.point_spec B t j (point_lt v c)
      · have c : ¬ j.val < t.n.val := by scalar_tac
        step as ⟨i, hi⟩
        rw [List.getElem_append_right (by omega)]
        simpa [slotsAt, lp, hi] using Calls.Terms.slot_spec B t i (by omega)
    split <;> rename_i c <;> refine spec_bind (alloc.vec.Vec.push_spec _ _ (by dsimp only at l1 l2; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have c : j.val < nodes.val := by scalar_tac
      rw [List.take_of_length_le (by omega)] at p1
      rw [List.take_of_length_le (by simp only [List.length_append, lj]; simp; omega), hu]
      exact List.rel_append p1 (.cons hx .nil)
    · have c : j.val < nodes.val := by scalar_tac
      rw [List.drop_of_length_le (by omega)] at p2
      rwa [List.drop_of_length_le (by simp only [List.length_append, lj]; simp; omega)]
    · rwa [List.take_append_of_le_length (by scalar_tac)]
    · rw [List.drop_append_of_le_length (by scalar_tac), hu]
      exact List.rel_append p2 (.cons hx .nil)
  · rintro it it' ⟨a, b⟩ nx p
    simp only [wedge.deal_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (l := _ ++ _) (by rw [List.length_append]; omega), List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)] at p
    exact (spec_ok _).2 ⟨_, rfl, p⟩
omit L' in
theorem spans_spec [Fact Words64] (deals : Usize) (blocks : alloc.vec.Vec (Usize × Usize)) (h : blocks.val.length * deals.val < 2 ^ 44) :
    wedge.deal_loop1 ⟨0#usize, blocks.len⟩ deals blocks (.new _) ⦃ r => r.val.map (fun z => (z.1.val, z.2.1.val, z.2.2.val)) =
      (blocks.val.map pairOf).zipIdx.map fun b => (b.2 * deals.val, deals.val, b.1.1) ⦄ := by
  have big := Calls.wide
  have := blocks.property
  unfold wedge.deal_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize × Usize)) => s.val.map (fun z => (z.1.val, z.2.1.val, z.2.2.val)) =
    ((blocks.val.map pairOf).zipIdx.take k).map fun b => (b.2 * deals.val, deals.val, b.1.1)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' s hk nx q
    have hk : k.val < blocks.val.length := by simpa using hk
    have l := congrArg List.length q
    have := succ_mul_le (n := deals.val) hk
    simp only [List.length_map, List.length_take, List.length_zipIdx] at l
    simp only [wedge.deal_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget blocks k hk, Frames.unc]
    refine spec_bind (Usize.mul_spec (by omega)) fun i hi => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu, List.take_succ_eq_append_getElem (by simpa), List.map_append, List.map_append, q]
    simp [hi, pairOf, hk]
  · rintro it it' s nx q
    simp only [wedge.deal_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩
theorem words_spec (ne : ρ ≠ .Huge) {drafts : Planes Self (UScalar ty)} {D : Grid} (hD : Holds ρ drafts D) {s w words nodes deals k c : Usize}
    {tied : alloc.vec.Vec Usize} (hs : 0 < s.val) (hl : s.val ≤ tied.val.length) (hT : ∀ i < s.val, nodes.val ≤ (nats tied.val).getD i 0 ∧
      ((nats tied.val).getD i 0 - nodes.val) * w.val + c.val < D.planes) (hd : deals.val = upTo words.val s.val)
    (hk : k.val * deals.val + deals.val ≤ D.count) {x : Slice (UScalar ty)} {f : ℕ → ℤ} (hx : Plane ρ words.val x.val f) :
    wedge.deal_loop2_loop0_loop0 B ⟨0#usize, words⟩ s w nodes deals drafts k tied c x ⦃ r => Plane ρ words.val r.val fun q =>
      f q + D.val (((nats tied.val).getD (q % s.val) 0 - nodes.val) * w.val + c.val) (k.val * deals.val + q / s.val) ⦄ := by
  have big := Calls.wide
  have caps := hD.caps
  unfold wedge.deal_loop2_loop0_loop0
  refine index_loop _ (fun j (y : Slice (UScalar ty)) => Plane ρ words.val y.val fun q => f q + if q < j then
    D.val (((nats tied.val).getD (q % s.val) 0 - nodes.val) * w.val + c.val) (k.val * deals.val + q / s.val) else 0) _ _ _ _ (by simp)
    (hx.congr (by simp)) ?_ ?_
  · rintro q it it' y hq nx p
    have m := Nat.mod_lt q.val hs
    have h := hT _ m
    have lt : q.val / s.val < deals.val := by rw [hd, upTo_lt hs]; exact (Nat.div_mul_le_self ..).trans_lt hq
    simp only [wedge.deal_loop2_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, e0⟩
    simp only [vget' tied i (by omega), bind_tc_ok, e0]
    rw [nats_getD!] at h
    step as ⟨i2, e2⟩
    refine spec_bind (Usize.mul_spec (by rw [e2]; omega)) fun i3 e3 => ?_
    rw [e2] at e3
    step as ⟨i4, e4⟩
    refine spec_bind (Calls.Planes.plane_spec B drafts _ hD i4 (by omega)) fun z hz => spec_bind (Usize.mul_spec (by omega)) fun i5 e5 => ?_
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    refine spec_bind (get_plane B ne z i7 hz (by omega)) fun u hu => spec_bind (put_plane B y q p hq hu) fun y' hy =>
      (spec_ok _).2 ⟨_, rfl, hy.congr fun a _ => congrArg _ ?_⟩
    simp only [e7, e6, e5, e4, e3, nats_getD!]
    split_ifs <;> first | omega | (subst_vars; omega)
  · rintro it it' y nx p
    simp only [wedge.deal_loop2_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p.congr fun a ha => by rw [if_pos ha]⟩
end

include L hp
theorem block_spec (ne : p.ρ ≠ .Huge) {drafts all : Planes Self (UScalar ty)} {D G g : Grid} (hD : Holds p.ρ drafts D)
    {me s w words nodes deals k j a : Usize} {tied : alloc.vec.Vec Usize} (hw : w.val = coords p.ρ) (hs : 0 < s.val) (hl : s.val ≤ tied.val.length)
    (hT : ∀ i < s.val, nodes.val ≤ (nats tied.val).getD i 0 ∧ ((nats tied.val).getD i 0 - nodes.val) * coords p.ρ + coords p.ρ ≤ D.planes)
    (hd : deals.val = upTo words.val s.val) (hk : k.val * deals.val + deals.val ≤ D.count) (ew : words.val = p.words) (hG : Holds p.ρ all G)
    (hc : G.count = p.words) (ha : a.val * coords p.ρ + coords p.ρ ≤ G.planes) (hj : j.val < p.t.n.val ∧ p.Deals j.val)
    (zero : j.val ≠ me.val → ∀ c < coords p.ρ, ∀ i, G.val (a.val * coords p.ρ + c) i = 0) {d : supply.Dealt Self (UScalar ty)}
    (hg : IsDealt d p (coords p.ρ) g) : let y : Grid := ⟨coords p.ρ, p.words, fun c q =>
      D.val (((nats tied.val).getD (q % s.val) 0 - nodes.val) * coords p.ρ + c) (k.val * deals.val + q / s.val)⟩
    wedge.deal_loop2_loop0 B ⟨0#usize, w⟩ me p.t.n p.t.f p.t.slots p.t.base p.t.numbers d s w words nodes deals drafts all k j a tied ⦃ d' all' =>
      IsDealt d' p (coords p.ρ) (if j.val ≠ me.val then p.add g j.val y else g) ∧
      Holds p.ρ all' (if j.val = me.val then G.addRows (a.val * coords p.ρ) 0 y else G) ⦄ := by
  intro y
  have big := Calls.wide
  have caps := hG.caps
  unfold wedge.deal_loop2_loop0
  refine index_loop _ (fun c (z : supply.Dealt Self (UScalar ty) × Planes Self (UScalar ty)) =>
    IsDealt z.1 p (coords p.ρ) (if j.val ≠ me.val then p.add g j.val (y.rows 0 c) else g) ∧
    Holds p.ρ z.2 (if j.val = me.val then G.addRows (a.val * coords p.ρ) 0 ⟨c, p.words, y.val⟩ else G)) _ _ _ _ (by simp) ⟨?_, ?_⟩ ?_ ?_
  · split
    exacts [dealt_congr hg rfl rfl fun _ _ _ => add_zero_planes .., hg]
  · split
    exacts [hG.congr_int rfl rfl fun c _ i _ => by simp [Grid.addRows]; omega, hG]
  · rintro c it it' ⟨d, x⟩ hc' nx ⟨p1, p2⟩
    simp only [wedge.deal_loop2_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i4 e4 => ?_
    rw [hw] at e4
    step as ⟨i5, e5⟩
    have put {f} (z : Slice (UScalar ty)) (hz : Plane p.ρ G.count z.val f) := words_spec B ne hD (w := w) (c := c) hs hl
      (fun i hi => ⟨(hT i hi).1, by have := (hT i hi).2; rw [hw]; omega⟩) hd hk (ew ▸ hc ▸ hz)
    rw [hw, ew] at put
    by_cases e : j.val = me.val
    · simp only [e, ne_eq, not_true, if_true, if_false] at p1 p2 ⊢
      refine spec_bind (Calls.Planes.plane_mut_spec B x _ p2 i5 (show _ < G.planes by omega)) fun ⟨pl, back⟩ ⟨h1, h2⟩ => spec_bind (put pl h1) fun u hu => ?_
      rw [if_neg (by rw [bne_val]; omega)]
      refine (spec_ok _).2 ⟨_, rfl, p1, (back_add (n := G.count) h2 (by rw [hc]; exact hu)).congr_int rfl rfl fun r _ l hl => ?_⟩
      rw [addRows_succ, e5, e4, if_pos (show 0 ≤ l ∧ l < 0 + p.words by dsimp only [Grid.addRows] at hl; omega)]; rfl
    · simp only [e, ne_eq, not_false_eq_true, if_true, if_false] at p1 p2 ⊢
      refine spec_bind (Calls.Planes.plane_mut_spec B x _ p2 i5 (by omega)) fun ⟨pl, back⟩ ⟨h1, h2⟩ => spec_bind (put pl h1) fun u hu => ?_
      rw [if_pos (by rwa [bne_val])]
      refine spec_bind (add_next B hp j c p1 hj.1 hj.2 (by omega) u (hu.congr fun i _ => by rw [e5, e4, zero e _ (by omega), zero_add])) fun d' hd' =>
        spec_bind L.zero fun z hz => spec_bind (clear_plane B u hz (hc ▸ hu.length)) fun u' hu' =>
        (spec_ok _).2 ⟨_, rfl, hd', (h2 u' _ hu').congr_int rfl rfl fun r _ l _ => ?_⟩
      rw [setPlane_val]
      split
      · subst_vars; rw [e5, e4, zero e _ (by omega)]
      · rfl
  · rintro it it' ⟨d, x⟩ nx q
    simp only [wedge.deal_loop2_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hw, show p.add g j.val (y.rows 0 (coords p.ρ)) = _ from add_rows p g j.val y] at q
    exact (spec_ok _).2 ⟨_, rfl, q⟩

end Refine.LargeEngine.Proof.Wedge
