import Refine.GlazeJoined.Proof.Gates.Follow
import Refine.GlazeJoined.Statement.PoolCalls
import Refine.MoulinUnaided.Proof.HonestMet
import Refine.MoulinUnaided.Proof.BoxesMet
/-! # The lattice engine meets the box on the layout of a pool -/
noncomputable section
namespace Refine.JoinedGates.Boxes
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Fits
open _root_.Glaze.Game.Joined.OnEngine (Request)
open _root_.Moulin.Engine (Scene Cell)
open Refine.MoulinUnaided.Engine (shape bt slotted)
open Refine.MoulinUnaided.Prog (LayoutIs)
open Refine.MoulinUnaided.Met (At scene WeighsAs Claims shape_few shape_fine plain_shape shape_congr slotted_len sent_len sent_len'
  multiply_len commit_len respond_len ends_mono)
open Refine.JoinedGates.Prog (shownAt Fits)
export Refine.GlazeJoined.Pooled (cts placeOf shownSlots shown held Sits Seats Weighs)
variable {r : Request} {G : Moulin.Engine.Setup} {D : Scene G} {j : Moulin.Engine.Party G} {σ : Seat} {L : layout.Layout}
theorem _root_.Refine.GlazeJoined.Pooled.Sits.length (S : Sits r D j σ) : σ.signers.length = D.T := by
  rw [S.signers.1, List.length_map, Engine.signers, Finset.length_sort]; rfl
theorem _root_.Refine.GlazeJoined.Pooled.Sits.cts (S : Sits r D j σ) : D.L.cts = cts r := by rw [S.layout]; exact if_pos trivial
theorem _root_.Refine.GlazeJoined.Pooled.Sits.count (S : Sits r D j σ) : D.L.pairs.length = r.pairs.length := by rw [S.layout]; simp [Request.layout]
theorem pairs_pos (h : Fits r) : 0 < r.pairs.length := by
  have := h.1
  rw [Request.length_pairs]
  simp only [Request.groups, Glaze.Game.Joined.OnEngine.Kind.units]
  omega
theorem shown_le : (shown r).length ≤ 192 * 16384 := by
  rw [shown, List.length_map, shownSlots]
  exact (List.length_filter_le ..).trans (List.length_product ..).le |>.trans (by rw [List.length_finRange, List.length_finRange])
theorem held_le (i n) : (held r i n).length ≤ 16384 * r.pairs.length := (List.length_filter_le ..).trans List.length_range.le
attribute [local irreducible] shownSlots

theorem seats : Seats := fun r σ up inside lt => by
  have few : σ.signers.length ≤ 128 := by
    have : σ.signers.toFinset ⊆ Finset.Icc 1 128 := fun i hi => Finset.mem_Icc.2 (inside i (List.mem_toFinset.1 hi))
    simpa [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.1 up).nodup] using Finset.card_le_card this
  let G : Moulin.Engine.Setup := ⟨σ.signers.length, 0, 0, 0, 0, ∅, 0, fun i => σ.signers[i], 0⟩
  let D : Scene G := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨.batch Finset.univ 0 0 0⟩, r.layout True G, 0, 0, 0, 0⟩
  have e : Engine.signers D = List.finRange _ := Fin.sort_univ _
  exact ⟨G, D, ⟨σ.place, lt⟩, rfl, ⟨by rw [e, ← List.ofFn_eq_map]; exact List.ofFn_getElem.symm,
    (Finset.card_fin _).trans_le few⟩, by rw [e]; simp [G, lt]⟩
theorem _root_.Refine.GlazeJoined.Pooled.Sits.pos (h : Sits r D j σ) : 0 < D.T := by
  have := (List.getElem?_eq_some_iff.1 h.place).1
  rw [show (Engine.signers D).length = D.T from Finset.length_sort _] at this; omega
theorem _root_.Refine.GlazeJoined.Pooled.Sits.pairs (h : Sits r D j σ) : D.L.pairs = r.pairs.map fun p => (.ofNat 176 p.1, .ofNat 176 p.2) := by
  rw [h.layout]; exact if_pos trivial
theorem shown_back : shownAt r = (shown r).map (16384 * cts r + ·) := by
  rw [shownAt, shown, List.map_map]
  exact List.map_congr_left fun x _ => by simp only [placeOf, Function.comp]; omega
theorem mem_shown {i : ℕ} (h : 16384 * cts r ≤ i) : i - 16384 * cts r ∈ shown r ↔ i ∈ shownAt r := by
  rw [shown_back, List.mem_map]
  exact ⟨fun m => ⟨_, m, by omega⟩, fun ⟨a, m, e⟩ => by rwa [← e, Nat.add_sub_cancel_left]⟩
theorem _root_.Refine.GlazeJoined.Pooled.Sits.opened (h : Sits r D j σ) (p c) : D.L.shown p c ↔ 16384 * (GlazeJoined.Pooled.cts r + p.val) + c.val ∈ shownAt r := by
  have iff : D.L.shown p c ↔ (p, c) ∈ shownSlots r := by
    unfold shownSlots
    simp only [List.mem_filter, decide_eq_true_eq, h.layout, Request.layout, true_and, iff_and_self]
    exact fun _ => List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
  refine iff.trans ⟨fun m => List.mem_map.2 ⟨_, m, rfl⟩, fun m => ?_⟩
  obtain ⟨⟨q, d⟩, m, e⟩ := List.mem_map.1 m
  have := d.2; have := c.2; simp only [placeOf] at e
  rwa [show p = q from Fin.ext (by omega), show c = d from Fin.ext (by omega)]
theorem held_lt {i n a : ℕ} (h : a ∈ held r i n) : a < 16384 * r.pairs.length := List.mem_range.1 (List.mem_of_mem_filter h)
theorem held_back (i n : ℕ) : MoulinUnaided.Prog.heldBy (cts r) r.pairs.length (shownAt r) i n = (held r i n).map (16384 * cts r + ·) := by
  rw [MoulinUnaided.Prog.heldBy, held, List.range'_eq_map_range, List.filter_map]
  refine congrArg _ (List.filter_congr fun a _ => decide_eq_decide.2 ?_)
  rw [← mem_shown (Nat.le_add_right ..), Nat.add_sub_cancel_left, show (16384 * cts r + a) / 16384 - cts r = a / 16384 by omega]
theorem slotted_get {m n : ℕ} (hn : n ≤ m) (F : Fin m → Cell → Fp) {i : ℕ} (hi : i < 16384 * n) :
    (slotted n F)[i]? = some (F ⟨i / 16384, by omega⟩ ⟨i % 16384, Nat.mod_lt _ (by decide)⟩) := by
  have at' := (Engine.Op.flat_at 16384 (Moulin.Engine.nth F) n).2 (i / 16384) (by omega) ⟨_, Nat.mod_lt i (by decide)⟩
  rwa [Nat.div_add_mod, Moulin.Engine.nth, dif_pos (show i / 16384 < m by omega)] at at'

variable [X : glaze_joined.Ext] (fits : Fits r) (S : Sits r D j σ) (hL : LayoutIs L (cts r) r.pairs (shownAt r))
include fits S in
theorem weighs_as {p seen} (h : Weighs r p seen) : WeighsAs D p (Met.read seen) := fun f p' s => by
  refine spec_mono (h f p' s) fun y ⟨len, each, last⟩ => ⟨?_, last⟩
  obtain ⟨-, -, c, n⟩ := fits
  rw [S.cts, S.count]
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < 16384 * (cts r + r.pairs.length)
  swap
  · rw [List.getElem?_eq_none (by simp [nats]; omega), List.getElem?_eq_none (by simp [slotted_len]; omega)]
  have own : (nats y.1.val)[i]? = some y.1.val[i]!.val := by
    rw [nats, List.getElem?_map, List.getElem?_eq_getElem (len ▸ lt), getElem!_pos y.1.val i (len ▸ lt)]; rfl
  rw [own, List.getElem?_map]
  by_cases lo : i < 16384 * cts r
  · rw [List.getElem?_append_left (by rwa [slotted_len]), slotted_get c _ lo]
    have := each (.inl (⟨i / 16384, by omega⟩, ⟨i % 16384, Nat.mod_lt _ (by decide)⟩)) (show i / 16384 < _ by omega)
    rw [placeOf, Nat.div_add_mod] at this
    exact congrArg some this
  · rw [List.getElem?_append_right (by rw [slotted_len]; omega), slotted_len, slotted_get n _ (by omega)]
    have := each (.inr (⟨(i - 16384 * cts r) / 16384, by omega⟩, ⟨(i - 16384 * cts r) % 16384, Nat.mod_lt _ (by decide)⟩))
      (show (i - 16384 * cts r) / 16384 < _ by omega)
    rw [placeOf, show 16384 * (cts r + (i - 16384 * cts r) / 16384) + (i - 16384 * cts r) % 16384 = i by omega] at this
    exact congrArg some this
omit X in
include hL in
theorem shown_lt {i : ℕ} (h : i ∈ shown r) : i < 16384 * r.pairs.length := by
  have m : 16384 * cts r + i ∈ shownAt r := shown_back (r := r) ▸ List.mem_map_of_mem h
  rw [← hL.ranges, List.mem_flatMap] at m
  obtain ⟨x, hx, m⟩ := m
  have := hL.nonempty x hx; have := List.mem_range'_1.1 m; omega
omit X in
include hL in
theorem shown_rises : (shown r).IsChain (· < ·) := by
  have h := hL.rising
  rw [shown_back, List.pairwise_map] at h
  exact List.isChain_iff_pairwise.2 (h.imp fun h => by omega)
/-- The counts of slots that the places are handed. -/
def counts (r : Request) (n : ℕ) : List ℕ := (List.range n).map fun i => (held r i n).length
include hL in
theorem products_at : L.products ⦃ x => x.start.val = 16384 * cts r ∧ x.end.val = 16384 * cts r + 16384 * r.pairs.length ⦄ := by
  have len := hL.pairs_len; have c := hL.cts_eq
  refine spec_mono (MoulinUnaided.Prog.products_spec ⟨c ▸ hL.small.1, len ▸ hL.small.2⟩) fun r h => ?_
  rw [c, len] at h; omega
include fits S hL in
theorem laid : Engine.Laid L D (shown r).length (counts r D.T) := by
  have pos := S.pos; have len := hL.pairs_len; obtain ⟨-, -, c, n⟩ := fits
  refine ⟨⟨S.cts ▸ c, S.count ▸ n, fun p hp => ?_⟩,
    by rw [S.cts, S.count]; exact ⟨(spec_ok _).2 hL.cts_eq, (spec_ok _).2 (by simpa using len)⟩,
    spec_mono (products_at hL) fun r h => S.cts ▸ h.1, fun p hp i hi => ?_, fun p hp i hi => ?_,
    spec_mono (MoulinUnaided.Prog.shown_count_spec hL) fun n h => by rw [h, shown_back, List.length_map], by simp [counts], fun i n hi hn => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (S.pairs ▸ hp)
    have := hL.inside x hx
    simp only [Engine.Op.mem_cts, S.cts, Fin.ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have lt : p.val < r.pairs.length := by simpa [Scene.pairs, S.count] using hp
    have A : L.pair i ⦃ a => r.pairs[i.val]? = some (a.val[0]!.val, a.val[1]!.val) ⦄ := by
      unfold layout.Layout.pair
      rw [alloc.vec.Vec.index_slice_index]
      refine spec_mono (alloc.vec.Vec.index_usize_spec L.pairs i (by simpa [len, hi] using lt)) fun y e => ?_
      rw [← hL.pairs_eq, List.getElem?_map, List.getElem?_eq_getElem (by rw [len, hi]; exact lt), e]
      simp
    refine spec_mono A fun a ha => ?_
    rw [hi, List.getElem?_eq_getElem lt, Option.some.injEq] at ha
    have := hL.inside _ (List.getElem_mem lt)
    obtain ⟨x, y, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
    rw [Scene.pair, S.pairs, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map]
    rw [ha] at this ⊢
    simp only [e, Fin.ofNat] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · have lt : p.val < r.pairs.length := by simpa [Scene.pairs, S.count] using hp
    refine spec_mono (MoulinUnaided.Prog.opened_in_spec hL (hi ▸ lt)) fun r hr => ?_
    rw [hr, S.cts, hi]
    refine ⟨fun x hx => ?_, fun c => ?_⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      have := hL.nonempty x h1; have := of_decide_eq_true h2; omega
    · have lc := c.2
      rw [Moulin.Engine.Layout.Shown, S.opened, ← hL.ranges, List.mem_flatMap]
      refine exists_congr fun x => ?_
      rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq, and_assoc]
      exact and_congr_right fun h => by have := hL.nonempty x h; omega
  · refine spec_mono (MoulinUnaided.Prog.held_count_spec hL (place := i) (parties := n) (by omega)) fun x hx => ?_
    rw [hx, held_back, counts, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, hn, List.length_map]
attribute [local irreducible] Engine.strOf shown held
def signer (r : Request) (D : Scene G) (j : Moulin.Engine.Party G) (s : engine.Setting) : Engine.Signer G := ⟨s, j, (shown r).length, counts r D.T⟩
include fits S hL in
theorem in_place (wide : Wide) {s} (h : At L σ s) (x) : Engine.InPlace (signer r D j s) (scene D x) := by
  have S' : Sits r (scene D x) j σ := ⟨S.layout, S.signers, S.place⟩
  obtain ⟨rfl, e⟩ := h
  exact ⟨laid fits S' hL, ⟨(congrArg Seat.signers e).symm.trans S.signers.1, S.signers.2⟩,
    (show σ.place = s.place.val from congrArg Seat.place e) ▸ S.place, wide⟩
include S in
theorem came {s R l i e x} (h : Came R l σ.signers.length i.val ((Engine.lattice calls j D (shown r) (held r)).fields e σ.signers.length)) :
    Engine.Came (signer r D j s) (scene D x) e R i l := by
  rw [S.length] at h
  refine ⟨h.landed, h.signers, ?_⟩
  rw [shape_congr (E := scene D x) (D := D) rfl rfl]; exact h.fits
/-- The box of the lattice engine. -/
def latticeBox (C : Claims) (wide : Wide) :
    Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine L (Engine.lattice calls j D (shown r) (held r)) σ :=
  have M {s} (h : At L σ s) := (C.runs G calls _ _ rfl (in_place fits S hL wide h (Engine.strOf calls σ.crs))).choose_spec
  have c : D.L.cts ≤ 176 ∧ D.L.pairs.length ≤ 192 := by rw [S.cts, S.count]; exact fits.2.2
  { nf := 16384 * cts r, np := 16384 * r.pairs.length
    Is := fun n e x => ∃ s, ∃ h : At L σ s, (C.runs G calls _ _ rfl (in_place fits S hL wide h (Engine.strOf calls σ.crs))).choose n e x ∧
      (n ≤ 2 → x.D.t = D.t ∧ x.D.L = D.L)
    Ready := fun c => ∀ s, At L σ s → Engine.CrsIs (signer r D j s) (scene D (Engine.strOf calls σ.crs)) c
    Pad := fun p l => Ring.Residues p .Q2 16384 (Engine.padOf l)
    Weighed := WeighsAs D
    fields := fun s n ps hn hp _ => by
      rw [S.length] at hn
      refine spec_mono (C.fields G D L _ _ s n (laid fits S hL) hn ⟨S.pos, S.signers.2⟩) fun v hv => ?_
      have e : (Engine.lattice calls j D (shown r) (held r)).fields (stepOf s) n = shape D (shown r).length (counts r D.T) (Engine.stepOf s) := by
        rw [hn]; cases s <;> rfl
      rw [e]
      refine ⟨hv, (shape_few c.1 _).trans (by norm_num), shape_fine ⟨c.2, S.signers.2⟩ (by simp [counts, hp, hn])
        (fun m hm => ?_) _, fun f hf n e => ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · have := shown_le (r := r); omega
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
          have := held_le (r := r) i D.T; have := fits.2.2.2; omega
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hv ▸ List.mem_map_of_mem (f := fieldOf) hf)
        have := plain_shape _ i _ hi
        have r : ∃ t, (fieldOf f).route = .echo t := ⟨_, by rw [fieldOf, e]⟩
        obtain ⟨t, r⟩ := r
        split_ifs at this
        · rw [this] at r; cases r
        · rcases this.route with q | q <;> rw [q] at r <;> cases r
    shape := fun s => ⟨(shape_few c.1 s).trans (by norm_num), fun i f h => by
      have := plain_shape s i f h
      split_ifs at this ⊢
      · subst this; exact ⟨rfl, rfl, rfl, _, by rw [S.count]; rfl⟩
      · exact ⟨this.src, this.dst, this.route⟩⟩
    places := ⟨Nat.mul_pos (by norm_num) (pairs_pos fits), by have := fits.2.2; omega, List.cons_ne_nil _ _, shown_rises hL, fun _ => shown_lt hL,
      fun _ _ _ => held_lt⟩
    products := products_at hL
    shown := fun i lo hi => spec_mono (MoulinUnaided.Prog.shown_spec hL (by omega)) fun b hb => hb.trans (mem_shown lo).symm
    held := fun i n hn => spec_mono (MoulinUnaided.Prog.held_spec hL hn) fun r h => ⟨⟨h.1.1, h.1.2.trans (held_back _ _)⟩,
      fun x hx => by have := h.2 x hx; omega⟩
    slots := fun n x b f hn hf he hx lt => by
      rw [S.length] at hn
      obtain rfl := Option.some.inj hf
      have eb : bt D.T = b := congrArg Form.bits (List.singleton_injective he)
      refine spec_mono (C.decodes n x (hn ▸ ⟨S.pos, S.signers.2⟩) (by have := fits.2.2.2; omega) (by rw [hn, eb]; exact lt)) fun v hv => ⟨hv, ?_⟩
      have := congrArg List.length hv
      rw [nats, List.length_map, List.length_map, Engine.decoded, slotted_len, nats, List.length_map, hx] at this
      omega
    zero := C.pads.1
    add := fun p l s a t ps neg hp hs => C.pads.2 p l s _ neg hp hs
    shed := fun p => by
      have e : ∃ q, program.Program.shed p = ok q := ⟨_, by rw [program.Program.shed, secret_new, bind_tc_ok]⟩
      obtain ⟨q, e⟩ := e
      exact e ▸ (spec_ok _).2 fun w h f p' r => h f p' (.head e r)
    upload := fun c s d f r e1 e2 hd => spec_mono ((M ⟨e1, e2⟩).upload c d f (r s ⟨e1, e2⟩) hd) fun _ h =>
      ⟨⟨s, ⟨e1, e2⟩, h.1, fun _ => MoulinUnaided.Met.upload_keeps _ f⟩, h.2⟩
    jointKey := fun e x R l i d f p pad ⟨s, a, is, stays⟩ cm hd hp => spec_mono ((M a).jointKey e x R i l d f p _ is (came S cm) hd hp)
      fun _ h => ⟨⟨s, a, h.1, fun _ => stays (by decide)⟩, h.2⟩
    multiply := fun e x c R l i t d f ⟨s, a, is, _⟩ r cm hd => spec_mono ((M a).multiply e x c R i l t d f is (r s a) (came S cm) hd)
      fun _ h => ends_mono h fun _ _ h => ⟨⟨s, a, h.1, nofun⟩, h.2⟩
    projected := fun e x R l i ⟨s, a, is, _⟩ cm => spec_mono ((M a).projected e x R i l is (came S cm)) fun _ h =>
      ends_mono h fun _ _ h => ⟨s, a, h, nofun⟩
    commit := fun e x c t p w d f ⟨s, a, is, _⟩ r hw hd => spec_mono ((M a).commit e x c t p w d f is (r s a) (hw.weighed _ _) hd)
      fun _ h => ends_mono h fun _ _ h => ⟨⟨s, a, h.1, nofun⟩, h.2⟩
    respond := fun e x R l i t ⟨s, a, is, _⟩ cm => spec_mono ((M a).respond e x R i l t is (came S cm)) fun _ h =>
      ends_mono h fun _ _ h => ⟨⟨s, a, h.1, nofun⟩, h.2⟩
    check := fun e x c R l i ⟨s, a, is, _⟩ r cm => (M a).check e x c R i l is (r s a) (came S cm)
    sizes := ⟨fun f => by
        dsimp only [Engine.lattice, Engine.Held.upload]
        exact ⟨sent_len (by rfl) (by rfl) _ _ _ .upload, (slotted_len ..).trans (congrArg _ S.cts)⟩,
      fun x l i f pad => by dsimp only [Engine.lattice, Engine.Held.jointKey]; exact sent_len' (s := .jointKey) _ _ _ _ ⟨nofun, nofun⟩,
      fun e x l i t f o ⟨_, _, _, stays⟩ h => S.count ▸ multiply_len (stays le_rfl) h,
      fun x t w f o h => commit_len (D := D) (opened := (shown r).length) (held := counts r σ.signers.length) h,
      fun x l i t o h => respond_len (D := D) (opened := (shown r).length) (held := counts r σ.signers.length) h⟩ }
end Refine.JoinedGates.Boxes
