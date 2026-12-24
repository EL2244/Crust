import Refine.Frazil.Proof.List.Seeds.Hand
import Refine.Frazil.Proof.List.Seeds.Keepers
/-! # The values of the kits that wait -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

theorem kit_facts {p : Profile} {m : Store} {x : Ident} {k} (hm : FitStock p m) (h : m.kit x = some k) :
    m.held x.1 = some k.2 ∧ x.1 <+: bytes k.2.digest.val ∧ x.2 < 512 ∧ k.1.1.slot.val < p.slots.val := by
  obtain ⟨H, e1, e2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨b, e4, e5⟩ := Option.bind_eq_some_iff.1 e1
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 e5
  obtain ⟨_, e6, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e4
  obtain ⟨hi, e7⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 e3)
  have fit := (hm.2 _ (List.getElem_mem hb)).kits
  refine ⟨e1, by simpa using e6, ?_, (fit.2 y (e7 ▸ List.getElem_mem hi)).slot⟩
  have := fit.1
  split at this <;> omega

/-- Waiting position n. -/
def waitAt (aes : Cipher) (s : Signer) (m : Store) (o : Opened) (told : List ℕ) (n : ℕ) : Option Waiting :=
  (m.kit (o.kitAt (o.accept.length + n))).map fun k => ⟨k.1.1, ofBatch aes (seedKeys s) (bytes k.2.rid.val), (o.kitAt (o.accept.length + n)).2, told[n]!⟩
theorem mapM_some {α β : Type} (f : α → Option β) (l : List α) (h : ∀ a ∈ l, (f a).isSome) :
    ∃ v, l.mapM f = some v ∧ v.length = l.length ∧ ∀ i (h : i < l.length), f l[i] = v[i]? := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨v, e, e1, e2⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    refine ⟨b :: v, by simp [List.mapM_cons, e, eb], by simp [e1], fun i hi => ?_⟩
    cases i with
    | zero => simpa using eb
    | succ i => simpa using e2 i (by simpa using hi)
theorem mapM_none {α β : Type} (f : α → Option β) (l : List α) {a} (ha : a ∈ l) (h : f a = none) : l.mapM f = none := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [List.mapM_cons, h]
    · cases e : f b <;> simp [List.mapM_cons, e, ih ha]
theorem waiting_none {aes s m o told n} (hn : n < told.length) (h : waitAt aes s m o told n = none) : o.waiting aes s m told = none :=
  mapM_none _ _ (a := (told[n], n)) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hn)) (by simpa [waitAt] using h)
theorem waiting_some {aes s m o told} (h : ∀ n < told.length, (waitAt aes s m o told n).isSome) :
    ∃ v, o.waiting aes s m told = some v ∧ v.length = told.length ∧ ∀ n < told.length, waitAt aes s m o told n = v[n]? := by
  obtain ⟨v, e, e1, e2⟩ := mapM_some (fun x : ℕ × ℕ => let y := o.kitAt (o.accept.length + x.2)
      (m.kit y).map fun k => (⟨k.1.1, ofBatch aes (seedKeys s) (bytes k.2.rid.val), y.2, x.1⟩ : Waiting)) told.zipIdx fun a ha => by
    have := h a.2 (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 ha)).1
    simpa [waitAt] using this
  refine ⟨v, e, by simpa using e1, fun n hn => ?_⟩
  rw [← e2 n (by simpa using hn), waitAt, getElem!_pos told n hn]
  simp
theorem kitAt_eq (l : list.List) {i : ℕ} (h : i < l.positions.val.length) : (opened l).kitAt i = ident l.positions.val[i].2 := by
  simp [Opened.kitAt, opened, h]

variable [X : Ext]
theorem waits_eq (st : stock.Stock) (x : view.Name) (g : Digest) (b : Bool) : list.waits st x g b =
    ok (if b = false ∧ x.batch = g then (Store.kit st.val (ident x)).map (·.1.1.slot) else none) := by
  unfold list.waits
  rw [kit_eq]
  rcases Store.kit st.val (ident x) with _ | ⟨⟨_, _⟩, _⟩
  · simp
  · cases b <;> by_cases c : x.batch = g <;> simp [array_eq, c]

/-- Position i holds its values. -/
def Given (aes : Cipher) (s : Signer) (m : Store) (l : list.List) (told : List ℕ) (out : List Seeds) (i : ℕ) : Prop :=
  ∃ y ∈ out[i]?, ∃ w ∈ waitAt aes s m (opened l) told i, IsSeeds s.share.group.profile s.share.me.val l.signers.val (i = 0) y w

theorem pass_spec {aes} (hX : Real X aes) (s : Signer) (hs : ServedSigner s) (l : list.List) (st : stock.Stock) (first : Usize) (told : List ℕ)
    (done : Slice Bool) (out : Slice Seeds) (hS : Signs s.share.group.profile s.share.me.val l.signers.val)
    (hm : FitStock s.share.group.profile st.val) (hd : done.val.length = out.val.length) (hf : first.val < done.val.length)
    (hl : l.accept.val.length + done.val.length ≤ l.positions.val.length) (h16 : l.positions.val.length ≤ 16)
    (h : ∀ i, done.val[i]? = some true → Given aes s st.val l told out.val i) :
    list.List.pass l s st first done out ⦃ r done' out' => done'.val.length = done.val.length ∧ out'.val.length = out.val.length ∧ match r with
      | .Ok () => (∀ i, done'.val[i]? = some true → Given aes s st.val l told out'.val i) ∧ done'.val[first.val]? = some true ∧
          ∀ i : ℕ, done.val[i]? = some true → done'.val[i]? = some true
      | .Err e => e = .Used ∧ waitAt aes s st.val (opened l) told first.val = none ⦄ := by
  have W := hX.words
  have hu := umax W
  have hp := hs.share.group.row
  have hr := wide_sizes hp
  have ea : (opened l).accept.length = l.accept.val.length := by simp [opened]
  have slots : (seedKeys s).terms.slots = s.share.group.profile.slots := hs.seeded.2.2.2
  set p := s.share.group.profile with ep
  set S := l.signers.val with eS
  unfold list.List.pass
  refine spec_bind (members_spec l.signers) fun all hall => ?_
  step as ⟨i, hi⟩
  have hi : i.val = l.accept.val.length + first.val := by simpa using hi
  have hi' : i.val < l.positions.val.length := by omega
  obtain ⟨⟨n0, n⟩, en⟩ : ∃ a, l.positions.val[i.val] = a := ⟨_, rfl⟩
  have nm : (opened l).kitAt ((opened l).accept.length + first.val) = ident n := by rw [ea, ← hi, kitAt_eq l hi', en]
  simp only [Shelf.index_eq' _ _ hi', bind_tc_ok, en, uncurry_apply_pair, kit_eq]
  rcases e0 : Store.kit st.val (ident n) with _ | ⟨k0, held⟩
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl, by rw [waitAt, nm, e0]; rfl⟩
  obtain ⟨f1, f2, -, -⟩ := kit_facts hm e0
  have nb : n.batch = held.digest := Shelf.bytes_eq.1 (f2.eq_of_length (by simp [ident, bytes]))
  let σ := ofBatch aes (seedKeys s) (bytes held.rid.val)
  let w (a : ℕ) : Waiting := (waitAt aes s st.val (opened l) told a).getD ⟨k0.1, σ, 0, 0⟩
  let kS (a : ℕ) := kSpots (rising S) (w a).index (w a).kit.slot.val
  let pS (a : ℕ) := pSpots ((rising S).take (late p + 1)) (w a).index (a = 0)
  have lk (a) : (kS a).length = 2 * p.t.val := by rw [kSpots_length, hS.1]
  have lp (a) : (pS a).length ≤ 64 := by rw [pSpots_length, keepers_length hp hS]; split <;> omega
  have lP (T : List ℕ) : (T.flatMap pS).length ≤ 64 * T.length := by
    induction T with
    | nil => simp
    | cons a b ih => have := lp a; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  let I (c : ℕ) (d : Slice Bool) (x : Pass) : Prop := d.val.length = done.val.length ∧
    (∀ a, d.val[a]? = some true ↔ done.val[a]? = some true ∨ a ∈ nats x.these.val) ∧
    (∀ a ∈ nats x.these.val, a < done.val.length ∧ waitAt aes s st.val (opened l) told a = some (w a) ∧ (w a).σ = σ ∧ (w a).index < 512 ∧
      (w a).kit.slot.val < p.slots.val) ∧ x.over_k.val.map spot = (nats x.these.val).flatMap kS ∧
    x.over_p.val.map spot = (nats x.these.val).flatMap pS ∧ x.these.val.length ≤ c ∧ (first.val < c → d.val[first.val]? = some true)
  simp only [uncurry_apply_pair]
  unfold list.List.pass_loop
  refine spec_bind (Pₘ := fun z : Slice Bool × stock.Held × Pass => z.2.1 = held ∧ I done.val.length z.1 z.2.2) ?_ ?_
  · refine span_loop stepsSize _ (fun c (z : Slice Bool × Pass) => I c z.1 z.2) _ _ _ _
      ⟨rfl, by simp [nats], by simp [nats], by simp [nats], by simp [nats], by simp, by simp⟩ ?_ ?_
    · rintro c it it' ⟨d, x⟩ hc0 hc e ⟨h1, h2, h3, h4, h5, h6, h7⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7
      have hc : c.val < done.val.length := by simpa using hc
      have lw := lateWord_val p
      simp only [list.List.pass_loop.body, e, late_run, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a, ha⟩
      have ha : a.val = l.accept.val.length + c.val := by simpa using ha
      have ha' : a.val < l.positions.val.length := by omega
      have hdc : c.val < d.val.length := by omega
      obtain ⟨⟨y0, y⟩, ey⟩ : ∃ b, l.positions.val[a.val] = b := ⟨_, rfl⟩
      have nm' : (opened l).kitAt ((opened l).accept.length + c.val) = ident y := by rw [ea, ← ha, kitAt_eq l ha', ey]
      simp only [Shelf.index_eq' _ _ ha', bind_tc_ok, ey, uncurry_apply_pair, Shelf.slice_index_eq _ _ hdc, waits_eq]
      have skip (hh : c.val = first.val → d.val[c.val] = true) : I (c.val + 1) d x :=
        ⟨h1, h2, h3, h4, h5, by omega, fun hh' => by
          by_cases z : c.val = first.val
          · rw [← z, List.getElem?_eq_getElem hdc, hh z]
          · exact h7 (by omega)⟩
      have same (z : c.val = first.val) : y = n := Shelf.ident_inj.1 (by rw [← nm', z, nm])
      split
      · rename_i c0
        refine (spec_ok _).2 (.inl ⟨_, rfl, skip fun z => ?_⟩)
        by_contra q
        rw [same z, if_pos ⟨by simpa using q, nb⟩, e0] at c0
        cases c0
      · rename_i slot c0
        have c1 : d.val[c.val] = false ∧ y.batch = held.digest := by
          by_contra q
          rw [if_neg q] at c0
          cases c0
        rw [if_pos c1] at c0
        obtain ⟨k, ek, rfl⟩ := Option.map_eq_some_iff.1 c0
        obtain ⟨g1, -, g3, g4⟩ := kit_facts hm ek
        have eh : k.2 = held := Option.some.inj (by rw [← g1, ← f1]; simp only [ident, c1.2, nb])
        have ew : waitAt aes s st.val (opened l) told c.val = some ⟨k.1.1, σ, y.index.val, told[c.val]!⟩ := by
          rw [waitAt, nm', ek, Option.map_some, eh]; rfl
        have ew' : w c.val = ⟨k.1.1, σ, y.index.val, told[c.val]!⟩ := by simp only [w, ew, Option.getD_some]
        have la : all.val.length = p.t.val := by rw [← hS.1, ← hall, nats_length]
        have n1 := congrArg List.length h4
        have n2 := congrArg List.length h5
        have n3 := lP (nats x.these.val)
        rw [List.length_map, flat_length kS _ lk, nats_length] at n1
        rw [List.length_map] at n2
        rw [nats_length] at n3
        have n4 : 2 * p.t.val * x.these.val.length ≤ 42 * 16 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨b, hb⟩
        refine spec_bind (add_spec W x all.deref b c y.index k.1.1.slot
          (fun a ha => (mem_rising.1 (show a.val ∈ rising l.signers.val from hall ▸ List.mem_map_of_mem (by simpa using ha))).1)
          (by simp; omega) (by rw [deref_val, hb, la, ← ep]; omega)
          (by have : y.index.val < 512 := g3; omega) (by omega) (by omega) (by omega)) fun x' ⟨a1, a2, a3⟩ => ?_
        step as ⟨d', hd'⟩
        have et : nats x'.these.val = nats x.these.val ++ [c.val] := by rw [a3]; simp [nats]
        refine .inl ⟨_, rfl, by simpa [hd'] using h1, fun a => ?_, fun a ha => ?_, ?_, ?_, by rw [a3]; simp; omega, fun hh => ?_⟩
        · dsimp only
          rw [et, hd', Slice.set_val_eq, List.mem_append, List.mem_singleton, ← or_assoc, ← h2]
          by_cases z : a = c.val
          · simp [z, hdc]
          · simp [z, List.getElem?_set_ne (Ne.symm z)]
        · rcases List.mem_append.1 (et ▸ ha) with q | q
          · exact h3 a q
          · obtain rfl := List.mem_singleton.1 q
            rw [ew']
            exact ⟨hc, ew, rfl, g3, g4⟩
        · dsimp only
          rw [a1, h4, et, List.flatMap_append, deref_val, hall]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, kS, ew', ← eS]
        · dsimp only
          rw [a2, h5, et, List.flatMap_append, deref_val, hall, hb, lw]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pS, ew', ← eS]
        · dsimp only
          rw [hd', Slice.set_val_eq]
          by_cases z : c.val = first.val
          · rw [← z, List.getElem?_set_self hdc]
          · rw [List.getElem?_set_ne z]; exact h7 (by omega)
    · rintro it it' ⟨d, x⟩ e hI
      simp only [list.List.pass_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, by rwa [max_eq_right (by simp; omega), show done.len.val = done.val.length by simp] at hI⟩
  rintro ⟨d, held1, x⟩ ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  simp only [uncurry_apply_pair, alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i c
    have c : nats x.these.val = [] := by simpa [nats] using c
    exact (spec_ok _).2 ⟨h1, rfl, fun a ha => h a (by simpa [c] using (h2 a).1 ha), h7 hf, fun a ha => (h2 a).2 (.inl ha)⟩
  have n1 := congrArg List.length h4
  have n2 := congrArg List.length h5
  have n3 := lP (nats x.these.val)
  rw [List.length_map, flat_length kS _ lk, nats_length] at n1
  rw [List.length_map] at n2
  rw [nats_length] at n3
  have n4 : 2 * p.t.val * x.these.val.length ≤ 42 * 16 := Nat.mul_le_mul (by omega) (by omega)
  have wk : Wanted (seedKeys s) x.over_k.deref.val := by
    refine ⟨by simp; omega, fun a ha => ?_⟩
    obtain ⟨b, hb, q⟩ := List.mem_flatMap.1 (h4 ▸ List.mem_map_of_mem (f := spot) (by simpa using ha))
    obtain ⟨-, -, -, q1, q2⟩ := h3 b hb
    obtain ⟨c, hc, q⟩ := List.mem_flatMap.1 q
    have := (mem_rising.1 hc).1
    have := kitAt_lt (y := (w b).index) (by omega)
    simp only [spot, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, seedAt] at q
    rw [slots]; omega
  have wp : Wanted (seedKeys s) x.over_p.deref.val := by
    refine ⟨by simp; omega, fun a ha => ?_⟩
    obtain ⟨b, hb, q⟩ := List.mem_flatMap.1 (h5 ▸ List.mem_map_of_mem (f := spot) (by simpa using ha))
    obtain ⟨-, -, -, q1, q2⟩ := h3 b hb
    have := kitAt_lt (y := (w b).index) (by omega)
    rw [slots]
    rcases List.mem_append.1 q with q | q
    · obtain ⟨c, hc, q⟩ := List.mem_map.1 q
      have := (mem_rising.1 (List.mem_of_mem_take hc)).1
      simp only [spot, Prod.mk.injEq, keeperBlindAt] at q
      omega
    · split at q
      · obtain ⟨c, hc, q⟩ := List.mem_map.1 q
        have := (mem_rising.1 (List.mem_of_mem_take hc)).1
        simp only [spot, Prod.mk.injEq, keeperKeyAt] at q
        omega
      · cases q
  obtain ⟨w1, w2, ew⟩ : ∃ a b, s.without = (a, b) := ⟨_, _, rfl⟩
  simp only [ew, seeds_eq, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (expand_spec hX (seedKeys s) hs.seeded.1 held1.rid _ _ w1 wk wp) fun dr ⟨d1, d2, d3, d4, d5, d6⟩ =>
    spec_bind (rank_spec s hs l.signers hS) fun rank hrank => ?_
  have dd : Drawn p S σ w (nats x.these.val) dr :=
    ⟨by erw [d1, ← h4]; simp [spot, σ], by erw [d2, ← h4]; simp [spot, σ], ⟨d3, by erw [d4, ← h5]; simp [spot, σ]⟩,
      d5, by erw [d6, ← h5]; simp [spot, σ]⟩
  refine spec_bind (hand_spec W x p dr rank out hp hS hrank dd (fun a ha => ⟨hd ▸ (h3 a ha).1, (h3 a ha).2.2.1⟩) (by omega))
    fun o ⟨o1, o2⟩ => (spec_ok _).2 ⟨h1, o1, fun a ha => ?_, h7 hf, fun a ha => (h2 a).2 (.inl ha)⟩
  have := o2 a
  by_cases c : a ∈ nats x.these.val
  · rw [if_pos c] at this
    obtain ⟨y, ey, hy⟩ := this
    exact ⟨y, ey, _, (h3 a c).2.1, hy⟩
  · rw [if_neg c] at this
    have q := h a (((h2 a).1 ha).resolve_right c)
    rwa [Given, ← this] at q

theorem seeds_spec {aes} (hX : Real X aes) (s : Signer) (hs : ServedSigner s) (l : list.List) (st : stock.Stock) (count : Usize) (told : List ℕ)
    (hS : Signs s.share.group.profile s.share.me.val l.signers.val) (hm : FitStock s.share.group.profile st.val) (hc : told.length = count.val)
    (hl : l.accept.val.length + count.val ≤ l.positions.val.length) (h16 : l.positions.val.length ≤ 16) :
    list.List.seeds l s st count ⦃ r => Matches (fun v w => AreSeeds s.share.group.profile s.share.me.val l.signers.val v.val w) r
      (orElse .Used ((opened l).waiting aes s st.val told)) ⦄ := by
  have hu := umax hX.words
  unfold list.List.seeds list.List.seeds_loop0 list.List.seeds_loop1
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun done hdone => ?_
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Seeds => v.val.length = count.val) ?_ fun out hout => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec Seeds) => v.val.length = k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' v hk e hv
      simp only [list.List.seeds_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by simp [hv', hv]⟩
    · intro it it' v e hv
      simp only [list.List.seeds_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hv⟩
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec Seeds × core.result.Result Unit Abort => z.1.val.length = count.val ∧ match z.2 with
    | .Ok () => ∀ i < count.val, Given aes s st.val l told z.1.val i
    | .Err e => e = .Used ∧ ∃ i < count.val, waitAt aes s st.val (opened l) told i = none) ?_ ?_
  · refine index_loop _ (fun k (z : alloc.vec.Vec Seeds × alloc.vec.Vec Bool × core.result.Result Unit Abort) =>
      z.1.val.length = count.val ∧ z.2.1.val.length = count.val ∧ match z.2.2 with
      | .Ok () => (∀ i, z.2.1.val[i]? = some true → Given aes s st.val l told z.1.val i) ∧ ∀ i < k, z.2.1.val[i]? = some true
      | .Err e => e = .Used ∧ ∃ i < count.val, waitAt aes s st.val (opened l) told i = none) _ _ _ _ (by simp)
      ⟨hout, by simp [hdone.1], fun i hi => by simp [hdone.1, List.getElem?_replicate] at hi, by simp⟩ ?_ ?_
    · rintro k it it' ⟨o, d, r⟩ hk e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [list.List.seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      cases r with
      | Err a =>
        simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
        exact ⟨_, rfl, h1, h2, h3⟩
      | Ok u =>
        simp only [core.result.Result.is_ok, bind_tc_ok, if_true, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
        refine spec_bind (pass_spec hX s hs l st k told d.slice o.slice hS hm (h2.trans h1.symm) (h2 ▸ hk) (h2 ▸ hl) h16 h3.1)
          fun ⟨r, d', o'⟩ ⟨q1, q2, q3⟩ => (spec_ok _).2 ⟨_, rfl, q2.trans h1, q1.trans h2, ?_⟩
        cases r with
        | Err a => exact ⟨q3.1, k.val, hk, q3.2⟩
        | Ok u =>
          refine ⟨q3.1, fun i hi => ?_⟩
          by_cases c : i = k.val
          · exact c ▸ q3.2.1
          · exact q3.2.2 i (h3.2 i (by omega))
    · rintro it it' ⟨o, d, r⟩ e ⟨h1, -, h3⟩
      simp only [list.List.seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, h1, ?_⟩
      cases r with
      | Err a => exact h3
      | Ok u => exact fun i hi => h3.1 i (h3.2 i hi)
  rintro ⟨o, r⟩ ⟨h1, h2⟩
  cases r with
  | Err a =>
    obtain ⟨rfl, i, hi, e⟩ := h2
    rw [waiting_none (hc ▸ hi) e]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Matches, orElse]
  | Ok u =>
    obtain ⟨v, e, e1, e2⟩ := waiting_some (aes := aes) (s := s) (m := st.val) (o := opened l) (told := told) fun n hn => by
      obtain ⟨_, -, w, ew, -⟩ := h2 n (hc ▸ hn)
      rw [show waitAt aes s st.val (opened l) told n = some w from ew]; rfl
    rw [e]
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
    refine ⟨h1.trans (hc.symm.trans e1.symm), fun n a b => ?_⟩
    obtain ⟨y, ey, w, ew, q⟩ := h2 n (h1 ▸ a)
    rw [Option.mem_def, List.getElem?_eq_getElem a] at ey
    rw [Option.mem_def, e2 n (e1 ▸ b), List.getElem?_eq_getElem b] at ew
    rwa [Option.some.inj ey, Option.some.inj ew]

end Refine.Frazil.Proof.Lists
