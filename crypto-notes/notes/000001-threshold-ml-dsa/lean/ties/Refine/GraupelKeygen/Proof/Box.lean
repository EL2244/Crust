import Refine.GraupelKeygen.Statement.Met
import Refine.GraupelKeygen.Proof.Program.Follow
import Refine.MoulinUnaided.Proof.BoxesMet
import Refine.MoulinUnaided.Proof.Lent
/-! # The lattice engine meets the box on the layout of key generation -/
noncomputable section
namespace Refine.GraupelKeygen.Met
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire Layout
open _root_.Moulin.Engine (Scene Cell)
open Refine.MoulinUnaided.Engine (shape forms sent bt prBits modOf slotted)
open Refine.MoulinUnaided.Prog (LayoutIs)
open Refine.MoulinUnaided.Met (At scene WeighsAs Claims shape_few shape_fine plain_shape shape_congr slotted_len sent_len sent_len'
  multiply_len commit_len respond_len ends_mono)
open Refine.GraupelKeygen.Program (pairs_len)
variable {G : Moulin.Engine.Setup} {D : Scene G} {j : Moulin.Engine.Party G} {σ : Seat} {L : layout.Layout}
attribute [local irreducible] Layout.shown Layout.hidden Layout.pairs

theorem seats : Seats := fun σ up inside lt => by
  have few : σ.signers.length ≤ 128 := by
    have : σ.signers.toFinset ⊆ Finset.Icc 1 128 := fun i hi => Finset.mem_Icc.2 (inside i (List.mem_toFinset.1 hi))
    simpa [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.1 up).nodup] using Finset.card_le_card this
  let G : Moulin.Engine.Setup := ⟨σ.signers.length, 0, 0, 0, 0, ∅, 0, fun i => σ.signers[i], 0⟩
  let D : Scene G := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨.batch Finset.univ 0 0 0⟩, ⟨95, pairs.map fun p => (.ofNat 176 p.1, .ofNat 176 p.2),
    fun _ => (0, 0), fun p c => 16384 * (95 + p.val) + c.val ∈ Layout.shown, fun _ _ => .done none⟩, 0, 0, 0, 0⟩
  have e : Engine.signers D = List.finRange _ := Fin.sort_univ _
  exact ⟨G, D, ⟨σ.place, lt⟩, ⟨rfl, rfl, fun _ _ => Iff.rfl⟩, ⟨by rw [e, ← List.ofFn_eq_map]; exact List.ofFn_getElem.symm,
    (Finset.card_fin _).trans_le few⟩, by rw [e]; simp [G, lt]⟩
theorem Sits.count (h : Sits D j σ) : D.L.pairs.length = 108 := by rw [h.layout.2.1, List.length_map, pairs_len]
theorem Sits.length (h : Sits D j σ) : σ.signers.length = D.T := by rw [h.signers.1, List.length_map]; exact Finset.length_sort _
theorem Sits.pos (h : Sits D j σ) : 0 < D.T := by
  have := (List.getElem?_eq_some_iff.1 h.place).1
  rw [show (Engine.signers D).length = D.T from Finset.length_sort _] at this; omega
theorem shown_in {a : ℕ} (h : a ∈ Layout.shown) : 16384 * 95 ≤ a ∧ a < 16384 * 95 + 16384 * 108 := by
  unfold Layout.shown at h; exact List.mem_range'_1.1 (List.mem_of_mem_filter h)
theorem hidden_in {i n a : ℕ} (h : a ∈ Layout.hidden i n) : 16384 * 95 ≤ a ∧ a < 16384 * 95 + 16384 * 108 := by
  unfold Layout.hidden at h; exact List.mem_range'_1.1 (List.mem_of_mem_filter h)
theorem back {b : ℕ} {l : List ℕ} (h : ∀ a ∈ l, b ≤ a) : (l.map (· - b)).map (b + ·) = l := by
  rw [List.map_map]; exact (List.map_congr_left fun a ha => by have := h a ha; simp only [Function.comp, id]; omega).trans (List.map_id _)
theorem hidden_eq (i n : ℕ) : Prog.heldBy 95 pairs.length Layout.shown i n = Layout.hidden i n := by
  rw [pairs_len]; unfold Prog.heldBy Layout.hidden; congr
theorem opened_few : opened.length ≤ 2 ^ 28 := by
  rw [opened, List.length_map]; unfold Layout.shown
  exact (List.length_filter_le ..).trans (by rw [List.length_range']; norm_num)
theorem held_few (i n : ℕ) : (held i n).length ≤ 2 ^ 28 := by
  rw [held, List.length_map]; unfold Layout.hidden
  exact (List.length_filter_le ..).trans (by rw [List.length_range']; norm_num)
theorem opened_lt {i : ℕ} (h : i ∈ opened) : i < 16384 * 108 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  have := shown_in hb; omega
theorem held_lt {i n a : ℕ} (h : a ∈ held i n) : a < 16384 * 108 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  have := hidden_in hb; omega
theorem opened_rises (h : Layout.shown.Pairwise (· < ·)) : opened.IsChain (· < ·) := by
  rw [← back fun a ha => (shown_in ha).1, List.pairwise_map] at h
  exact List.isChain_iff_pairwise.2 (h.imp fun h => by omega)
theorem held_back (i n : ℕ) : Prog.heldBy 95 pairs.length Layout.shown i n = (held i n).map (16384 * 95 + ·) :=
  (hidden_eq _ _).trans (back fun _ ha => (hidden_in ha).1).symm
theorem mem_opened {i : ℕ} (h : 16384 * 95 ≤ i) : i - 16384 * 95 ∈ opened ↔ i ∈ Layout.shown := by
  refine ⟨fun m => ?_, fun m => List.mem_map.2 ⟨i, m, rfl⟩⟩
  obtain ⟨a, ha, e⟩ := List.mem_map.1 m
  have := shown_in ha
  rwa [show i = a by omega]

/-! ## Weights -/
theorem slotted_eq {m n : ℕ} (hn : n ≤ m) (F : Fin m → Cell → Fp) (g : ℕ → Fp)
    (h : ∀ k : Fin m, k.val < n → ∀ c : Cell, F k c = g (16384 * k.val + c.val)) :
    slotted n F = (List.range (16384 * n)).map g := by
  refine List.ext_getElem? fun i => ?_
  by_cases c : i < 16384 * n
  · have m' : i % 16384 < 16384 := Nat.mod_lt _ (by decide)
    have at' := (Engine.Op.flat_at 16384 (Moulin.Engine.nth F) n).2 (i / 16384) (by omega) ⟨_, m'⟩
    rw [Nat.div_add_mod, Moulin.Engine.nth, dif_pos (show i / 16384 < m by omega)] at at'
    rw [slotted, at', h _ (show i / 16384 < n by omega), List.getElem?_map, List.getElem?_range c]
    exact congrArg (some ∘ g) (Nat.div_add_mod i 16384)
  · rw [List.getElem?_eq_none (by rw [slotted_len]; omega), List.getElem?_eq_none (by simpa using c)]
def formL : Program.Val →ₗ[Fp] Moulin.Engine.Form where
  toFun := formOf
  map_add' f g := Prod.ext (funext fun v => by
    show (formOf (f + g)).1 v = (formOf f).1 v + (formOf g).1 v
    rcases v with x | x <;> simp only [formOf] <;> split_ifs <;> simp) rfl
  map_smul' c f := Prod.ext (funext fun v => by
    show (formOf (c • f)).1 v = c • (formOf f).1 v
    rcases v with x | x <;> simp only [formOf] <;> split_ifs <;> simp) rfl
theorem read_eq (seen : List (Program.Val × Fp)) (f : Stream) :
    read seen f = formL.prodMap LinearMap.id (∑ i, filled P seen.length f i • seen[i]) := by
  rw [map_sum, read]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
theorem places_eq (g : Program.Val) : (List.range one).map (fun w => g (Pi.single w 1)) =
    slotted 95 (fun (k : Fin 176) c => (formOf g).1 (.inl (k, c))) ++ slotted 108 fun (k : Fin 192) c => (formOf g).1 (.inr (k, c)) := by
  have e1 := slotted_eq (by norm_num : 95 ≤ 176) (fun k c => (formOf g).1 (.inl (k, c))) (fun w => g (Pi.single w 1))
    fun k hk c => if_pos hk
  have e2 := slotted_eq (by norm_num : 108 ≤ 192) (fun k c => (formOf g).1 (.inr (k, c))) (fun w => g (Pi.single (16384 * 95 + w) 1))
    fun k hk c => (if_pos hk).trans (by rw [Nat.mul_add, Nat.add_assoc])
  refine Eq.trans ?_ (congrArg₂ (· ++ ·) e1 e2).symm
  rw [one, Nat.mul_add, List.range_add, List.map_append, List.map_map]
  rfl

variable [X : graupel_keygen.Ext] (S : Sits D j σ) (hL : LayoutIs L 95 pairs Layout.shown)
include S in
theorem weighs_as (wide : Wide) {p seen} (h : Program.Weighs p seen) : WeighsAs D p (read seen) := fun f p' r => by
  refine spec_mono (h wide f p' r) fun y hy => ?_
  rw [read_eq, S.layout.1, S.count]
  exact ⟨places_eq _ ▸ hy.1, hy.2⟩
/-- The counts of slots that the places are handed. -/
def counts (n : ℕ) : List ℕ := (List.range n).map fun i => (held i n).length
include hL in
theorem products_at : L.products ⦃ r => r.start.val = 16384 * 95 ∧ r.end.val = 16384 * 95 + 16384 * 108 ⦄ := by
  have len := hL.pairs_len; have c := hL.cts_eq
  refine spec_mono (Prog.products_spec ⟨c ▸ hL.small.1, len ▸ hL.small.2⟩) fun r h => ?_
  rw [c, len, pairs_len] at h; omega
include S hL in
theorem laid : Engine.Laid L D opened.length (counts D.T) := by
  have pos := S.pos; have len := hL.pairs_len; have n := pairs_len
  refine ⟨⟨by rw [S.layout.1]; norm_num, by rw [S.count]; norm_num, fun p hp => ?_⟩,
    by rw [S.layout.1, S.count]; exact ⟨(spec_ok _).2 hL.cts_eq, (spec_ok _).2 (by simpa [n] using len)⟩,
    spec_mono (products_at hL) fun r h => S.layout.1 ▸ h.1, fun p hp i hi => ?_, fun p hp i hi => ?_,
    spec_mono (Prog.shown_count_spec hL) fun n h => by rw [h, opened, List.length_map], by simp [counts], fun i n hi hn => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (S.layout.2.1 ▸ hp)
    have := hL.inside x hx
    simp only [Engine.Op.mem_cts, S.layout.1, Fin.ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have lt : p.val < pairs.length := by simpa [Scene.pairs, S.count, n] using hp
    have A : L.pair i ⦃ a => pairs[i.val]? = some (a.val[0]!.val, a.val[1]!.val) ⦄ := by
      unfold layout.Layout.pair
      rw [alloc.vec.Vec.index_slice_index]
      refine spec_mono (alloc.vec.Vec.index_usize_spec L.pairs i (by simpa [len, hi] using lt)) fun y e => ?_
      rw [← hL.pairs_eq, List.getElem?_map, List.getElem?_eq_getElem (by rw [len, hi]; exact lt), e]
      simp
    refine spec_mono A fun a ha => ?_
    rw [hi, List.getElem?_eq_getElem lt, Option.some.injEq] at ha
    have := hL.inside _ (List.getElem_mem lt)
    obtain ⟨x, y, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
    rw [Scene.pair, S.layout.2.1, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map]
    rw [ha] at this ⊢
    simp only [e, Fin.ofNat] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · have lt : p.val < pairs.length := by simpa [Scene.pairs, S.count, n] using hp
    refine spec_mono (Prog.opened_in_spec hL (hi ▸ lt)) fun r hr => ?_
    rw [hr, S.layout.1, hi]
    refine ⟨fun x hx => ?_, fun c => ?_⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      have := hL.nonempty x h1; have := of_decide_eq_true h2; omega
    · have lc := c.2
      rw [Moulin.Engine.Layout.Shown, S.layout.2.2, ← hL.ranges, List.mem_flatMap]
      refine exists_congr fun x => ?_
      rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq, and_assoc]
      exact and_congr_right fun h => by have := hL.nonempty x h; omega
  · refine spec_mono (Prog.held_count_spec hL (place := i) (parties := n) (by omega)) fun x hx => ?_
    rw [hx, hidden_eq, counts, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, hn, held,
      List.length_map]
attribute [local irreducible] Engine.strOf opened held
def signer (D : Scene G) (j : Moulin.Engine.Party G) (s : engine.Setting) : Engine.Signer G := ⟨s, j, opened.length, counts D.T⟩
include S hL in
theorem in_place (wide : Wide) {s} (h : At L σ s) (x) : Engine.InPlace (signer D j s) (scene D x) := by
  have S' : Sits (scene D x) j σ := ⟨S.layout, S.signers, S.place⟩
  obtain ⟨rfl, e⟩ := h
  exact ⟨laid S' hL, ⟨(congrArg Seat.signers e).symm.trans S.signers.1, S.signers.2⟩,
    (show σ.place = s.place.val from congrArg Seat.place e) ▸ S.place, wide⟩
include S in
theorem came {s R l i e x} (h : Came R l σ.signers.length i.val ((Engine.lattice calls j D opened held).fields e σ.signers.length)) :
    Engine.Came (signer D j s) (scene D x) e R i l := by
  rw [S.length] at h
  refine ⟨h.landed, h.signers, ?_⟩
  rw [shape_congr (E := scene D x) (D := D) rfl rfl]; exact h.fits
/-- The box of the lattice engine. -/
def latticeBox (C : Claims) (wide : Wide) :
    Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine L (Engine.lattice calls j D opened held) σ :=
  have M {s} (h : At L σ s) := (C.runs G calls _ _ rfl (in_place S hL wide h (Engine.strOf calls σ.crs))).choose_spec
  have c : D.L.cts ≤ 176 ∧ D.L.pairs.length ≤ 192 := by rw [S.layout.1, S.count]; norm_num
  { nf := 16384 * 95, np := 16384 * 108
    Is := fun n e x => ∃ s, ∃ h : At L σ s, (C.runs G calls _ _ rfl (in_place S hL wide h (Engine.strOf calls σ.crs))).choose n e x ∧
      (n ≤ 2 → x.D.t = D.t ∧ x.D.L = D.L)
    Ready := fun c => ∀ s, At L σ s → Engine.CrsIs (signer D j s) (scene D (Engine.strOf calls σ.crs)) c
    Pad := fun p l => Ring.Residues p .Q2 16384 (Engine.padOf l)
    Weighed := WeighsAs D
    fields := fun s n ps hn hp _ => by
      rw [S.length] at hn
      refine spec_mono (C.fields G D L _ _ s n (laid S hL) hn ⟨S.pos, S.signers.2⟩) fun v hv => ?_
      have e : (Engine.lattice calls j D opened held).fields (stepOf s) n = shape D opened.length (counts D.T) (Engine.stepOf s) := by
        rw [hn]; cases s <;> rfl
      rw [e]
      refine ⟨hv, (shape_few c.1 _).trans (by norm_num), shape_fine ⟨c.2, S.signers.2⟩ (by simp [counts, hp, hn])
        (fun m hm => ?_) _, fun f hf n e => ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact opened_few
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
          exact held_few _ _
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
    places := ⟨by norm_num, by norm_num, List.cons_ne_nil _ _, opened_rises hL.rising, fun _ => opened_lt, fun _ _ _ => held_lt⟩
    products := products_at hL
    shown := fun i lo hi => spec_mono (Prog.shown_spec hL (by rw [pairs_len]; omega)) fun b hb => hb.trans (mem_opened lo).symm
    held := fun i n hn => spec_mono (Prog.held_spec hL hn) fun r h => ⟨⟨h.1.1, h.1.2.trans (held_back _ _)⟩,
      fun x hx => by have := h.2 x hx; rw [pairs_len] at this; omega⟩
    slots := fun n x b f hn hf he hx lt => by
      rw [S.length] at hn
      obtain rfl := Option.some.inj hf
      have eb : bt D.T = b := congrArg Form.bits (List.singleton_injective he)
      refine spec_mono (C.decodes n x (hn ▸ ⟨S.pos, S.signers.2⟩) (by omega) (by rw [hn, eb]; exact lt)) fun v hv => ⟨hv, ?_⟩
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
        exact ⟨sent_len (by rfl) (by rfl) _ _ _ .upload, (slotted_len ..).trans (congrArg _ S.layout.1)⟩,
      fun x l i f pad => by dsimp only [Engine.lattice, Engine.Held.jointKey]; exact sent_len' (s := .jointKey) _ _ _ _ ⟨nofun, nofun⟩,
      fun e x l i t f o ⟨_, _, _, stays⟩ h => S.count ▸ multiply_len (stays le_rfl) h,
      fun x t w f o h => commit_len (D := D) (opened := opened.length) (held := counts σ.signers.length) h,
      fun x l i t o h => respond_len (D := D) (opened := opened.length) (held := counts σ.signers.length) h⟩ }
theorem placed {pl} (h : graupel_keygen.layout.placement = ok pl) : Program.PlacementIs pl :=
  (spec_ok _).1 (h ▸ Program.placement_spec)
theorem boxed : Boxed := fun wide pl e G D j σ S => by
  have hp := placed e
  have C : Claims := ⟨Engine.runs, Engine.fields_spec, Engine.decodes, Engine.pads, Engine.strings⟩
  have m₀ := Program.meet
  rw [Program.Meet, e] at m₀
  have m := ((spec_ok _).1 m₀).2 _ _ _ _ _ σ read (latticeBox S hp.layout C wide) fun p seen _ w => weighs_as S wide w
  refine ⟨latticeBox S hp.layout C wide, fun c' ex sv s h => ?_, m⟩
  have one := ((C.strings calls rfl).2 c' ex).1 G _ _ (in_place S hp.layout wide h _) (congrArg (Engine.strOf calls) (congrArg Seat.crs h.2))
  obtain ⟨y, y1, y2⟩ := Runs.same one (holds_spec' wide c' s.seed s.parties.deref s.layout ⟨0, 0, [], σ.signers, [], []⟩ (by
    rw [deref_val]; exact (congrArg Seat.signers h.2).symm))
  exact y1 (y2.2 (by rw [h.1, ← show σ.crs = s.seed.map (bytes ·.val) from congrArg Seat.crs h.2]; exact sv))
theorem lends : Lends := fun w com t ht few inside => by
  obtain ⟨pl, e, h⟩ := spec_imp_exists Program.placement_spec
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (Engine.strings calls rfl).1
  have none : c.keys.val = [] := by
    unfold crs.Crs.new at ec
    repeat obtain ⟨_, -, ec⟩ := Prog.bind_ok ec
    rw [← Result.ok_injective ec]; rfl
  unfold graupel_keygen.reference_string
  simp only [ec, ht, e, bind_tc_ok, graupel_keygen.placement.Placement.impl.layout]
  have w' := w
  unfold Wide at w'
  refine spec_mono (((Engine.strings calls rfl).2 c hc).2.2 .none t.signers.deref pl.layout _ (by simpa using inside) rfl
    (h.layout.cts_eq ▸ (by norm_num)) (by simp [none])) fun c' ⟨h1, h2⟩ => ⟨h1, fun pl' e' => ?_⟩
  obtain rfl := Result.ok_injective e'
  have := holds_spec' w c' .none t.signers.deref pl.layout ⟨0, 0, [], _, [], []⟩ rfl
  rw [h2] at this
  simpa [Serves, nats] using ((spec_ok _).1 this).1 rfl
end Refine.GraupelKeygen.Met
