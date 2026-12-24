import Refine.MoulinUnaided.Proof.BoxesShape
import Refine.MoulinUnaided.Proof.Engine.OpenNew
import Refine.MoulinUnaided.Proof.Program.Runs
import Refine.MoulinUnaided.Proof.StoredCode
/-! # The lattice engine meets the box on the model's layouts -/
noncomputable section
namespace Refine.MoulinUnaided.Met
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Wire
open _root_.MoulinUnaided.Layout (Kind placing)
open _root_.Moulin.Engine (Setup Scene Party Cell)
open Refine.MoulinUnaided.Engine (shape forms sent bt prBits modOf slotted)
open Refine.MoulinUnaided.Prog (LayoutIs shownOf mem_shownSlots inside_shown)
variable {G : Setup} {D : Scene G} {j : Party G} {σ : Seat} {k : Kind} {L : layout.Layout}

theorem seats : Seats := fun k σ up inside lt => by
  have few : σ.signers.length ≤ 128 := by
    have : σ.signers.toFinset ⊆ Finset.Icc 1 128 := fun i hi => Finset.mem_Icc.2 (inside i (List.mem_toFinset.1 hi))
    simpa [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.1 up).nodup] using Finset.card_le_card this
  let G : Setup := ⟨σ.signers.length, 0, 0, 0, 0, ∅, 0, fun i => σ.signers[i], 0⟩
  let D : Scene G := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨.batch Finset.univ 0 0 0⟩, (placing k).layout k (Runs.row .small) none, 0, 0, 0, 0⟩
  have e : Engine.signers D = List.finRange _ := Fin.sort_univ _
  exact ⟨G, D, ⟨σ.place, lt⟩, ⟨_, _, rfl⟩, ⟨by rw [e, ← List.ofFn_eq_map]; exact List.ofFn_getElem.symm,
    (Finset.card_fin _).trans_le few⟩, by rw [e]; simp [G, lt]⟩
theorem Sits.cts (h : Sits k D j σ) : D.L.cts = k.cts := by obtain ⟨_, _, e⟩ := h.layout; rw [e]; rfl
theorem Sits.pairs (h : Sits k D j σ) : D.L.pairs = k.pairs.map fun p => (.ofNat 176 p.1, .ofNat 176 p.2) := by
  obtain ⟨_, _, e⟩ := h.layout; rw [e]; rfl
theorem Sits.count (h : Sits k D j σ) : D.L.pairs.length = k.pairs.length := by rw [h.pairs, List.length_map]
theorem Sits.shows (h : Sits k D j σ) {p c} : D.L.Shown D.t p c ↔ (p, c) ∈ shownSlots k := by
  obtain ⟨_, _, e⟩ := h.layout; rw [mem_shownSlots, Moulin.Engine.Layout.Shown, e]; rfl
theorem Sits.length (h : Sits k D j σ) : σ.signers.length = D.T := by rw [h.signers.1, List.length_map]; exact Finset.length_sort _
theorem Sits.pos (h : Sits k D j σ) : 0 < D.T := by
  have := (List.getElem?_eq_some_iff.1 h.place).1
  rw [show (Engine.signers D).length = D.T from Finset.length_sort _] at this; omega
theorem shown_eq : shownOf k = (shown k).map (16384 * k.cts + ·) := by
  simp only [shownOf, shown, List.map_map]; exact List.map_congr_left fun x _ => by simp only [place, Function.comp]; ring
theorem mem_shown {x : Fin 192 × Cell} : 16384 * x.1.val + x.2.val ∈ shown k ↔ x ∈ shownSlots k :=
  ⟨fun h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    have := x.2.2; have := y.2.2
    rwa [show x = y from Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))], fun h => List.mem_map.2 ⟨x, h, rfl⟩⟩
theorem shown_lt (hk : k.Valid) : ∀ i ∈ shown k, i < 16384 * k.pairs.length := fun i hi => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  have : x.1.val < k.pairs.length := inside_shown hk hx
  have := x.2.2; omega
theorem hidden_in {i n a : ℕ} (h : a ∈ hidden k i n) : 16384 * k.cts ≤ a ∧ a < 16384 * k.cts + 16384 * k.pairs.length := by
  simpa using List.mem_range'_1.1 (List.mem_of_mem_filter h)
theorem held_eq (i n : ℕ) : (held k i n).map (16384 * k.cts + ·) = hidden k i n := by
  rw [held, List.map_map]; exact (List.map_congr_left fun a h => by have := hidden_in h; simp; omega).trans (List.map_id _)
theorem holding_of {l : List U64} {a b : ℕ} (ha : a ≤ 176) (hb : b ≤ 192) (e : k.cts = a ∧ k.pairs.length = b) {f : Moulin.Engine.Var → Fp}
    (h : Spans k l 0 (16384 * (k.cts + k.pairs.length)) f) :
    Holding l (slotted a (fun (k : Fin 176) c => f (.inl (k, c))) ++ slotted b fun (p : Fin 192) c => f (.inr (p, c))) := by
  obtain ⟨rfl, rfl⟩ := e
  have len : l.length = 16384 * (k.cts + k.pairs.length) := h.1
  refine List.ext_getElem? fun i => ?_
  by_cases c : i < l.length
  swap
  · rw [List.getElem?_eq_none (by simpa [nats] using c), List.getElem?_eq_none (by
      rw [List.length_map, List.length_append, slotted_len, slotted_len]; omega)]
  have w (v) (hv : Inside k v) (e : place k v = i) : (nats l)[i]? = some (f v).val := by
    have := h.2 v hv (Nat.zero_le _) (by omega)
    rw [e, Nat.sub_zero, getElem!_pos l i c] at this
    rw [nats, List.getElem?_map, List.getElem?_eq_getElem c]; exact congrArg some this
  have m : i % 16384 < 16384 := Nat.mod_lt _ (by decide)
  rw [List.getElem?_map]
  by_cases q : i < 16384 * k.cts
  · have at' := (Engine.Op.flat_at 16384 (Moulin.Engine.nth fun (k : Fin 176) c => f (.inl (k, c))) k.cts).2 (i / 16384) (by omega) ⟨_, m⟩
    rw [Nat.div_add_mod, Moulin.Engine.nth, dif_pos (show i / 16384 < 176 by omega)] at at'
    rw [List.getElem?_append_left (by rw [slotted_len]; exact q), slotted, at']
    exact w (.inl (_, _)) (show i / 16384 < _ by omega) (Nat.div_add_mod i 16384)
  · have at' := (Engine.Op.flat_at 16384 (Moulin.Engine.nth fun (p : Fin 192) c => f (.inr (p, c))) k.pairs.length).2 (i / 16384 - k.cts)
      (by omega) ⟨_, m⟩
    rw [Moulin.Engine.nth, dif_pos (show i / 16384 - k.cts < 192 by omega)] at at'
    rw [List.getElem?_append_right (by rw [slotted_len]; omega), slotted_len, slotted,
      show i - 16384 * k.cts = 16384 * (i / 16384 - k.cts) + i % 16384 by omega, at']
    exact w (.inr (_, _)) (show i / 16384 - k.cts < _ by omega) (by simp only [place]; omega)

variable [X : Ext] (hk : k.Valid) (S : Sits k D j σ) (hL : LayoutIs L k.cts k.pairs (shownOf k)) (A : Answers k L)
/-- The counts of slots that the places are handed. -/
def counts (k : Kind) (n : ℕ) : List ℕ := (List.range n).map fun i => (held k i n).length
include hk S hL A in
theorem laid : Engine.Laid L D (shown k).length (counts k D.T) := by
  have c := And.intro (Prog.cts_le hk) (Prog.pairs_le hk); have pos := S.pos
  refine ⟨⟨S.cts ▸ c.1, S.count ▸ c.2, fun p hp => ?_⟩, by rw [S.cts, S.count]; exact A.sizes,
    spec_mono A.products fun r h => S.cts ▸ h.1, fun p hp i hi => ?_, fun p hp i hi => ?_,
    spec_mono A.count fun n h => by rw [h, shown, List.length_map], by simp [counts], fun i n hi hn => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (S.pairs ▸ hp)
    have := hL.inside x hx
    simp only [Engine.Op.mem_cts, S.cts, Fin.ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have lt : p.val < k.pairs.length := by simpa [Scene.pairs, S.count] using hp
    refine spec_mono (A.pair i (hi ▸ lt)) fun a ha => ?_
    rw [hi, List.getElem?_eq_getElem lt, Option.some.injEq] at ha
    have := hL.inside _ (List.getElem_mem lt)
    obtain ⟨x, y, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
    rw [Scene.pair, S.pairs, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map]
    rw [ha] at this ⊢
    simp only [e, Fin.ofNat] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · have lt : p.val < k.pairs.length := by simpa [Scene.pairs, S.count] using hp
    refine spec_mono (Prog.opened_in_spec hL (hi ▸ lt)) fun r hr => ?_
    rw [hr, S.cts, hi]
    refine ⟨fun x hx => ?_, fun c => ?_⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      have := hL.nonempty x h1; have := of_decide_eq_true h2; omega
    · have lc := c.2
      rw [S.shows, ← mem_shown, ← List.mem_map_of_injective (add_right_injective (16384 * k.cts)), ← shown_eq, ← hL.ranges, List.mem_flatMap]
      refine exists_congr fun x => ?_
      rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq, and_assoc]
      exact and_congr_right fun h => by have := hL.nonempty x h; dsimp only; omega
  · refine spec_mono (A.held i n (by omega)).2 fun x hx => ?_
    rw [hx, counts, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, hn, held, List.length_map]
attribute [local irreducible] Engine.strOf shownSlots hidden
/-- The setting of the code at the seat. -/
def At (L : layout.Layout) (σ : Seat) (s : engine.Setting) : Prop :=
  s.layout = L ∧ σ = ⟨nats s.parties.val, s.place.val, s.seed.map (bytes ·.val)⟩
def signer (k : Kind) (D : Scene G) (j : Party G) (s : engine.Setting) : Engine.Signer G := ⟨s, j, (shown k).length, counts k D.T⟩
/-- The scene with the reference string x. -/
def scene (D : Scene G) (x : Moulin.Engine.Crs G) : Scene G := { D with s := x }
include hk S hL A in
theorem in_place (wide : Wide) {s} (h : At L σ s) (x) : Engine.InPlace (signer k D j s) (scene D x) := by
  have S' : Sits k (scene D x) j σ := ⟨S.layout, S.signers, S.place⟩
  obtain ⟨rfl, e⟩ := h
  exact ⟨laid hk S' hL A, ⟨(congrArg Seat.signers e).symm.trans S.signers.1, S.signers.2⟩, (show σ.place = s.place.val from congrArg Seat.place e) ▸ S.place, wide⟩
include S in
theorem came {s R l i e x} (h : Came R l σ.signers.length i.val ((Engine.lattice calls j D (shown k) (held k)).fields e σ.signers.length)) :
    Engine.Came (signer k D j s) (scene D x) e R i l := by
  rw [S.length] at h
  refine ⟨h.landed, h.signers, ?_⟩
  rw [shape_congr (E := scene D x) (D := D) rfl rfl]; exact h.fits
/-- The program weighs as w on each unread stream, also after calls that wipe its shares. -/
def WeighsAs (D : Scene G) (p : program.Program) (w : Stream → Moulin.Engine.Form × Fp) : Prop :=
  ∀ f p', Relation.ReflTransGen (fun a b => program.Program.shed a = ok b) p p' →
    program.Program.weigh p' (moulin_core.hash.opened 136#usize f) ⦃ r => Holding r.1.val (slotted D.L.cts (fun k c => (w f).1.1 (.inl (k, c))) ++
      slotted D.L.pairs.length fun k c => (w f).1.1 (.inr (k, c))) ∧ Word r.2 ((w f).2 - (w f).1.2) ⦄
theorem WeighsAs.weighed {p w} (h : WeighsAs D p w) (x t) : Engine.Weighed calls (scene D x) p t w := fun _ => h _ p .refl
theorem upload_keeps (x f) : (Engine.Held.upload calls j f (scene D x)).1.D.t = D.t ∧ (Engine.Held.upload calls j f (scene D x)).1.D.L = D.L :=
  ⟨rfl, rfl⟩
omit X in
theorem ends_mono {α β : Type} {R R' : α → β → Prop} {x y} (h : Wire.Ends R x y) (m : ∀ a b, R a b → R' a b) : Wire.Ends R' x y := by
  rcases x with a | a <;> rcases y with b | b
  exacts [h, m _ _ h, h, h]
/-- The claims on the engine. -/
structure Claims : Prop where
  (runs : Engine.Runs) (fields : Engine.Fields) (decodes : Engine.Decodes) (pads : Engine.Pads) (strings : Engine.Strings)
/-- The box of the lattice engine. -/
def latticeBox (C : Claims) (wide : Wide) : Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine L (Engine.lattice calls j D (shown k) (held k)) σ :=
  have M {s} (h : At L σ s) := (C.runs G calls _ _ rfl (in_place hk S hL A wide h (Engine.strOf calls σ.crs))).choose_spec
  have c := And.intro (Prog.cts_le hk) (Prog.pairs_le hk)
  { nf := 16384 * k.cts, np := 16384 * k.pairs.length
    Is := fun n e x => ∃ s, ∃ h : At L σ s, (C.runs G calls _ _ rfl (in_place hk S hL A wide h (Engine.strOf calls σ.crs))).choose n e x ∧
      (n ≤ 2 → x.D.t = D.t ∧ x.D.L = D.L)
    Ready := fun c => ∀ s, At L σ s → Engine.CrsIs (signer k D j s) (scene D (Engine.strOf calls σ.crs)) c
    Pad := fun p l => Ring.Residues p .Q2 16384 (Engine.padOf l)
    Weighed := WeighsAs D
    fields := fun s n ps hn hp _ => by
      rw [S.length] at hn
      refine spec_mono (C.fields G D L _ _ s n (laid hk S hL A) hn ⟨S.pos, S.signers.2⟩) fun v hv => ?_
      have e : (Engine.lattice calls j D (shown k) (held k)).fields (stepOf s) n = shape D (shown k).length (counts k D.T) (Engine.stepOf s) := by
        rw [hn]; cases s <;> rfl
      rw [e]
      refine ⟨hv, (shape_few (S.cts ▸ c.1) _).trans (by norm_num), shape_fine ⟨S.count ▸ c.2, S.signers.2⟩ (by simp [counts, hp, hn])
        (fun m hm => ?_) _, fun f hf n e => ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · have := Prog.shown_few (k := k); rw [shown_eq, List.length_map] at this; omega
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
          rw [held, List.length_map]
          unfold hidden
          exact (List.length_filter_le ..).trans (by rw [List.length_range']; omega)
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hv ▸ List.mem_map_of_mem (f := fieldOf) hf)
        have := plain_shape _ i _ hi
        have r : ∃ t, (fieldOf f).route = .echo t := ⟨_, by rw [fieldOf, e]⟩
        obtain ⟨t, r⟩ := r
        split_ifs at this
        · rw [this] at r; cases r
        · rcases this.route with q | q <;> rw [q] at r <;> cases r
    shape := fun s => ⟨(shape_few (S.cts ▸ c.1) s).trans (by norm_num), fun i f h => by
      have := plain_shape s i f h
      split_ifs at this ⊢
      · subst this; exact ⟨rfl, rfl, rfl, _, by rw [S.count]; rfl⟩
      · exact ⟨this.src, this.dst, this.route⟩⟩
    places := by
      refine ⟨?_, by omega, List.cons_ne_nil _ _, List.isChain_iff_pairwise.2 ?_, shown_lt hk, fun i n a h => ?_⟩
      · have : 0 < k.pairs.length := by
          rcases MoulinUnaided.Proof.Placing.ten hk with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide +kernel
        omega
      · show (shown k).Pairwise _
        simpa [shown_eq, List.pairwise_map] using hL.rising
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
        have := hidden_in hb; omega
    products := spec_mono A.products fun r h => ⟨h.1, h.2.trans (mul_add ..)⟩
    shown := fun i lo hi => by
      let x : Fin 192 × Cell := (⟨i / 16384 - k.cts, by omega⟩, ⟨i % 16384, Nat.mod_lt _ (by decide)⟩)
      refine spec_mono (A.opens i x (show i / 16384 - k.cts < _ by omega) (by simp only [place, x]; omega)) fun b hb => ?_
      rw [hb, ← mem_shown, show 16384 * x.1.val + x.2.val = i - 16384 * k.cts by simp only [x]; omega]; rfl
    held := fun i n hn => spec_mono (A.held i n hn).1 fun r h => ⟨⟨h.1.1, h.1.2.trans (held_eq i n).symm⟩, mul_add 16384 _ _ ▸ h.2⟩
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
      ⟨⟨s, ⟨e1, e2⟩, h.1, fun _ => upload_keeps _ f⟩, h.2⟩
    jointKey := fun e x R l i d f p pad ⟨s, a, is, kept⟩ cm hd hp => spec_mono ((M a).jointKey e x R i l d f p _ is (came S cm) hd hp) fun _ h =>
      ⟨⟨s, a, h.1, fun _ => kept (by decide)⟩, h.2⟩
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
      fun x l i f pad => by dsimp only [Engine.lattice, Engine.Held.jointKey]; exact sent_len' (s := .jointKey) _ _ _ _ ⟨nofun, nofun⟩, fun e x l i t f o ⟨_, _, _, kept⟩ h => S.count ▸ multiply_len (kept le_rfl) h,
      fun x t w f o h => commit_len (D := D) (opened := (shown k).length) (held := counts k σ.signers.length) h,
      fun x l i t o h => respond_len (D := D) (opened := (shown k).length) (held := counts k σ.signers.length) h⟩ }
theorem Placed.is {pl} (placed : Placed pl k) : k.Valid ∧ Prog.PlacementIs k pl := by
  rcases k with _ | nb | _
  · exact ⟨trivial, (spec_ok _).1 (placed ▸ Prog.placement_keygen)⟩
  · obtain ⟨h1, h8, n, hn, e⟩ := placed
    exact ⟨⟨h1, h8⟩, (spec_ok _).1 (e ▸ Prog.placement_batch h1 h8 hn)⟩
  · exact ⟨trivial, (spec_ok _).1 (placed ▸ Prog.placement_reshare)⟩
theorem seated : Seated := fun wide _ _ placed _ D _ _ e S =>
  in_place placed.is.1 S placed.is.2.layout (Prog.answers placed.is.2.layout placed.is.2.laid) wide ⟨e, rfl⟩ D.s
theorem boxed_of (C : Claims) : Boxed := fun wide k pl placed G D j σ S => by
  obtain ⟨hk, hp⟩ := placed.is
  have A := Prog.answers hp.layout hp.laid
  have c := And.intro (Prog.cts_le hk) (Prog.pairs_le hk)
  obtain ⟨a, b, r⟩ := Runs.meet G _ _ _ _ _ σ read pl (latticeBox hk S hp.layout A C wide) k fun p seen _ w f p' h =>
    spec_mono (w wide f p' h) fun r hr => ⟨holding_of (S.cts ▸ c.1) (S.count ▸ c.2) ⟨S.cts.symm, S.count.symm⟩ hr.1, hr.2⟩
  refine ⟨latticeBox hk S hp.layout A C wide, fun c' job ex sv hj s h => ?_, fun nb size e => ?_, fun size e => b size e (by subst e; exact placed),
    fun x e => r x e (by subst e; exact placed)⟩
  · have one := ((C.strings calls rfl).2 c' ex).1 G _ _ (in_place hk S hp.layout A wide h _) (congrArg (Engine.strOf calls) (congrArg Seat.crs h.2))
    obtain ⟨y, y1, y2⟩ := Runs.same one (holds_spec' wide c' s.seed s.parties.deref s.layout job (by
      rw [deref_val, hj]; exact (congrArg Seat.signers h.2).symm))
    exact y1 (y2.2 (by rw [h.1, ← show σ.crs = s.seed.map (bytes ·.val) from congrArg Seat.crs h.2]; exact sv))
  · subst e
    obtain ⟨h1, h8, n, hn, e⟩ := placed
    exact a nb n size h1 h8 hn rfl e
end Refine.MoulinUnaided.Met
