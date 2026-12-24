import Refine.MoulinMajority.Proof.Packed.CoordinatorDeal
import Refine.MoulinMajority.Proof.Packed.CoordinatorMix
open Moulin MoulinMajority MoulinMajority.Packed
/-! # desk.rs: what the coordinator computes in a packed batch -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Coordinator (CutsAre givenTo)
open Refine.Moulin.Audit (Tab IsP tab_p tab_iff)
variable {G : Setup} {t : MoulinMajority.Task G} {d : packed.desk.Desk} {p : RoundLog G}

/-- The opened part of the nonce of attempt τ, which the coordinator reads in round 6. -/
def openedNonce (t : MoulinMajority.Task G) (p : RoundLog G) (τ g : ℕ) : Fp := p.read t 6 (p.rounds[5]?.elim (fun _ => {}) (·.1))
  (polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t)
/-- The coordinator's state after the rounds p. -/
structure CoordinatorIs (d : packed.desk.Desk) (t : MoulinMajority.Task G) (p : RoundLog G) : Prop where
  layout : ∃ l, d.layout = some l ∧ LayoutIs l t
  covers : 2 ≤ p.rounds.length → Fps d.covers.val (Packed.width t * ((t.slots - 1) * coverDealings t))
    fun x => (outputs t (fun i => p.rounds[1]?.elim 0 fun y => (y.1 i).toCoordinator) x).1
  nonces : if 6 ≤ p.rounds.length then HoldsQ d.nonces.val (2816 * t.attempts)
    (ofQ fun n => (flat (rounded t (openedNonce t p (n / 2816)) 0) (n % 2816) : ℤ)) else d.nonces.val = []

theorem read_congr {p' : RoundLog G} {x} (e : p'.rounds = p.rounds ++ [x]) (h : 3 ≤ p.rounds.length) : p'.read t = p.read t := by
  funext n b j s
  simp only [RoundLog.read, e, List.getElem?_append_left (show 1 < p.rounds.length by omega), List.getElem?_append_left (show 2 < p.rounds.length by omega)]
/-- A round other than 2 and 6 changes nothing that the coordinator holds. -/
theorem CoordinatorIs.keep (D : CoordinatorIs d t p) {d' : packed.desk.Desk} (h1 : d'.layout = d.layout) (h2 : d'.covers = d.covers) (h3 : d'.nonces = d.nonces)
    (n2 : p.rounds.length ≠ 1) (n6 : p.rounds.length ≠ 5) (p' : RoundLog G) {x} (e : p'.rounds = p.rounds ++ [x]) : CoordinatorIs d' t p' := by
  have len : p'.rounds.length = p.rounds.length + 1 := by simp [e]
  refine ⟨h1 ▸ D.layout, fun a => ?_, ?_⟩
  · rw [h2, e, List.getElem?_append_left (by omega)]; exact D.covers (by omega)
  · have := D.nonces
    rw [h3]
    by_cases c : 6 ≤ p.rounds.length
    · rw [if_pos c] at this
      rw [if_pos (by omega)]
      unfold openedNonce at *
      rwa [read_congr e (by omega), e, List.getElem?_append_left (by omega)]
    · rw [if_neg c] at this; rwa [if_neg (by omega)]
theorem got_none (j : Party G) (n : ℕ) (b h : Bool) : gotAt t j n (b, h, 0) = [] := rfl
theorem pack_none (h : Bool) (z : Vals) : MoulinMajority.pack [(h, 0)] z = [] := by simp [MoulinMajority.pack, Form.size, le]
theorem coordinator_new {c : committee.Task} {parts} (hc : BatchTaskIs c t parts) (hk : t.slots ≠ 0) :
    packed.desk.Desk.new c ⦃ d => ∀ p : RoundLog G, p.rounds = [] → CoordinatorIs d t p ⦄ :=
  spec_mono (coordinator_new' hc hk) fun _ h p e => ⟨h.1, by simp [e], by simpa [e] using h.2⟩
/-- What the coordinator gives for the messages m of round n: nothing if a square fails its test, and else the values in
clear and a piece for each party. -/
theorem give_spec (D : CoordinatorIs d t p) (e : prepare.Early) (n : Usize) (hn : n.val = p.rounds.length + 1) {l : Link G} (ok : RoundOk l)
    (ht : l.task = t) (hl : l.n + 1 = n.val) (h0 : l.attempts = 0) (hg : GroupIs e.ch.group t) (hf : n.val = 2 → FieldsAre l e.ch.fields.val)
    {parts} (hc : BatchTaskIs e.task t parts) (hp : ClassReads e.params (G.params t.committee))
    (h6 : n.val = 6 → LayoutIs.Lives t (p.rounds[2]?.elim {} (·.2.broadcast)) e.audit.live.val) (cuts : Slice wire.Cut)
    {m : Party G → ByteBlame.Parts G} (hm : CutsAre l cuts.val m) : let b (j : Party G) := (m j).body t j
    packed.desk.Desk.give d e n cuts ⦃ z => if n.val = 3 ∧ ¬ p.SquaresOk t b then z.1 = none else ∃ clear given, z.1 = some (clear, given) ∧
      bytes clear.val = (if n.val = 11 then MoulinMajority.pack [(false, t.slots * openedIn t 11)] (p.clear t b) else []) ∧
      (if 2 ≤ n.val ∧ n.val ≤ 11 then List.Forall₂ (fun (v : alloc.vec.Vec U8) j => bytes v.val = givenTo l (p.gives t n.val b) j n.val)
        given.val (partyList t) else given.val = []) ∧
      ∀ p' : RoundLog G, (∃ v, p'.rounds = p.rounds ++ [(b, v)]) → CoordinatorIs z.2 t p' ⦄ := by
  intro b
  obtain ⟨y, ey, hy⟩ := D.layout
  have F := hy.facts; have mx := hy.max; have k2 := F.k2; have k63 := F.k63; have ek := hy.k
  unfold packed.desk.Desk.give
  rw [ey]
  dsimp only
  have idle (c : ¬ (2 ≤ n.val ∧ n.val ≤ 11)) : (Result.ok (some (alloc.vec.Vec.new U8, alloc.vec.Vec.new (alloc.vec.Vec U8)), d) : Result _) ⦃ z =>
      if n.val = 3 ∧ ¬ p.SquaresOk t b then z.1 = none else ∃ clear given, z.1 = some (clear, given) ∧
      bytes clear.val = (if n.val = 11 then MoulinMajority.pack [(false, t.slots * openedIn t 11)] (p.clear t b) else []) ∧
      (if 2 ≤ n.val ∧ n.val ≤ 11 then List.Forall₂ (fun (v : alloc.vec.Vec U8) j => bytes v.val = givenTo l (p.gives t n.val b) j n.val)
        given.val (partyList t) else given.val = []) ∧
      ∀ p' : RoundLog G, (∃ v, p'.rounds = p.rounds ++ [(b, v)]) → CoordinatorIs z.2 t p' ⦄ := by
    rw [spec_ok, if_neg (by omega)]
    exact ⟨_, _, rfl, by rw [if_neg (by omega)]; rfl, by rw [if_neg c]; rfl, fun p' ⟨_, e⟩ => D.keep rfl rfl rfl (by omega) (by omega) p' e⟩
  split
  swap
  · exact idle (by scalar_tac)
  split
  swap
  · exact idle (by scalar_tac)
  clear idle
  have hn2 : 2 ≤ n.val ∧ n.val ≤ 11 := by scalar_tac
  refine spec_bind hg.size_spec fun i ei => spec_bind (alloc.vec.from_elem_spec _ (alloc.vec.Vec.new U8) i (vec_clone_any _ (fun _ => rfl) _)) fun testVal eg => ?_
  have g0 : Pieces t testVal.val fun _ => [] := by
    rw [eg.1, ei, Pieces, List.forall₂_iff_get]; exact ⟨by simp, fun _ _ _ => by simp⟩
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, if_pos hn2]
  split
  · have e2 : n.val = 2 := by scalar_tac
    refine spec_bind (coordinator_deal_spec hy ht h0 (by omega) ok hm hg (hf e2) d (given := testVal.slice) g0 p) ?_
    rintro ⟨d', s⟩ ⟨a1, a2, a3, a4⟩
    refine (spec_ok _).2 ?_
    rw [if_neg (by omega), e2]
    refine ⟨_, _, rfl, rfl, a4, fun p' ⟨v, e⟩ => ⟨⟨y, a1.trans ey, hy⟩, fun _ => ?_, ?_⟩⟩
    · rw [e, List.getElem?_append_right (by omega), show 1 - p.rounds.length = 0 by omega]; exact a3
    · have := D.nonces; rw [if_neg (by omega)] at this
      rw [if_neg (by simp [e]; omega)]; exact a2 ▸ this
  have n3 : 3 ≤ n.val := by scalar_tac
  have sl := shown_le F (mem_Icc.2 ⟨n3, hn2.2⟩)
  refine spec_bind (read_spec hy ht h0 n hl ⟨n3, hn2.2⟩ hm (D.covers (by omega)) e hg h6) fun vs hv => ?_
  split
  · have e11 : n.val = 11 := by scalar_tac
    have : t.slots * openedIn t n.val ≤ 63 * 2 ^ 22 := Nat.mul_le_mul k63 sl
    rw [e11] at hv this
    refine spec_bind (side_p.write_spec (s := vs.deref) (z := p.clear t b) (by rw [deref_val]; exact (tab_iff (h := false)).1 hv) (by omega)) fun o eo =>
      (spec_ok _).2 ?_
    rw [if_neg (by omega), if_pos e11, e11]
    exact ⟨_, _, rfl, eo, g0.congr fun j _ => by simp [givenTo, ht, vectors, gives, got_none, pack_none],
      fun p' ⟨_, e⟩ => D.keep rfl rfl rfl (by omega) (by omega) p' e⟩
  have n10 : n.val ≤ 10 := by scalar_tac
  have plain (w : alloc.vec.Vec field.Fp) {N : ℕ} {Y : ℕ → ℕ → Fp} (hN : N ≤ 2 ^ 24) (hw : Tab IsP w.val (t.slots * N) fun x => Y (x / t.slots) (x % t.slots))
      (n6 : n.val ≠ 6) (ns : ¬ (n.val = 3 ∧ ¬ p.SquaresOk t b)) (hY : ∀ j, givenTo l (p.gives t n.val b) j n.val = MoulinMajority.pack [(false, (gotAt t j n.val (false, false, N)).length)]
        fun e => ofP (fun c => givenPoint t false t.slots (Y c) c j) ((gotAt t j n.val (false, false, N)).getD e 0)) :
      (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) w { start := 0#usize }
          let s2 ← packed.desk.share e.ch.group y 0#usize y.k s testVal.slice
          Result.ok (some (alloc.vec.Vec.new U8, (⟨s2⟩ : alloc.vec.Vec (alloc.vec.Vec U8))), { d with layout := some y })) ⦃ z =>
        if n.val = 3 ∧ ¬ p.SquaresOk t b then z.1 = none else ∃ clear given, z.1 = some (clear, given) ∧
        bytes clear.val = (if n.val = 11 then MoulinMajority.pack [(false, t.slots * openedIn t 11)] (p.clear t b) else []) ∧
        List.Forall₂ (fun (v : alloc.vec.Vec U8) j => bytes v.val = givenTo l (p.gives t n.val b) j n.val) given.val (partyList t) ∧
        ∀ p' : RoundLog G, (∃ v, p'.rounds = p.rounds ++ [(b, v)]) → CoordinatorIs z.2 t p' ⦄ := by
    refine spec_bind (Pts.vec_from w 0#usize (by simp)) fun s es => spec_bind (share_spec hy hg 0#usize y.k (b := false) (by simp) (by omega) (Y := Y) hN
      (by rw [es, ek]; exact hw) (given := testVal.slice) g0 (by simp) (n := n.val) (by omega)) fun r hr => (spec_ok _).2 ?_
    rw [if_neg ns, if_neg (by omega)]
    exact ⟨_, _, rfl, rfl, hr.congr fun j _ => by rw [hY, ek]; rfl, fun p' ⟨_, e⟩ => D.keep (d' := { d with layout := some y }) ey.symm rfl rfl (by omega) (by omega) p' e⟩
  split
  · have e3 : n.val = 3 := by scalar_tac
    have s3 : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
    rw [e3, s3] at hv sl
    refine spec_bind (coordinator_roots_spec mx ⟨by omega, k63⟩ sl vs.deref (by rw [deref_val]; exact hv)) fun o ho => ?_
    by_cases q : p.SquaresOk t b
    · obtain ⟨w, rfl, hw⟩ := (if_pos q).mp ho
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, if_neg (show ¬ n = 6#usize by scalar_tac)]
      exact plain w (Y := fun g s => if g < roots t then sqrtLow (p.read t 3 b g s) else (sqrtLow (p.read t 3 b (g - roots t) s))⁻¹)
        (by omega) hw (by omega) (fun c => c.2 q) fun j => by
          simp [givenTo, ht, vectors, gives, got_none, pack_none, e3, RoundLog.gives]
    · obtain rfl : o = none := (if_neg q).mp ho
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
      exact (spec_ok _).2 (by rw [if_pos ⟨e3, q⟩])
  have n4 : 4 ≤ n.val := by scalar_tac
  by_cases e5 : n = 5#usize
  · have e5' : n.val = 5 := by scalar_tac
    have s5 : openedIn t 5 = zeroed t 5 + polysPerVector t := by simp [openedIn, Packed.ahead, Nat.add_comm]
    rw [e5', s5] at hv sl
    simp only [if_pos e5, if_neg (show ¬ n = 6#usize by scalar_tac), bind_tc_ok]
    refine spec_bind (Pₘ := fun w : alloc.vec.Vec field.Fp => Tab IsP w.val _ _)
      (spec_bind (mix_units_spec hy (by omega) sl vs.slice hv) fun w hw => (spec_ok _).2 hw) fun w hw => ?_
    exact plain w (Y := fun g s => if g < polysPerVector t then mixedAt t (p.read t 5 b) g s else p.read t 5 b g s) (by omega) hw (by omega) (by omega) fun j => by
      simp [givenTo, ht, vectors, gives, got_none, pack_none, e5', RoundLog.gives, mixedAt]
  by_cases e6 : n = 6#usize
  swap
  · simp only [if_neg e5, if_neg e6, bind_tc_ok]
    have : n.val = 4 ∨ n.val = 7 ∨ n.val = 8 ∨ n.val = 9 ∨ n.val = 10 := by scalar_tac
    refine plain vs (Y := p.read t n.val b) (by omega) hv (by omega) (by omega) fun j => ?_
    rcases this with c | c | c | c | c <;> simp [givenTo, ht, vectors, gives, got_none, pack_none, c, RoundLog.gives, openedIn, Packed.ahead]
  have e6' : n.val = 6 := by scalar_tac
  have s6 : openedIn t 6 = polysPerVector t + zeroed t 6 := by simp [openedIn, Packed.ahead]
  rw [e6', s6] at hv sl
  have bB := F.B_le; have kB : t.slots * polysPerVector t ≤ 63 * (11 * 128 * 32) := Nat.mul_le_mul k63 bB
  simp only [if_neg e5, if_pos e6, bind_tc_ok, bind_assoc_eq]
  refine spec_bind (Usize.mul_spec (x := y.k) (y := y.b) (by rw [ek, hy.b]; omega)) fun ld el => ?_
  rw [ek, hy.b] at el
  have lv := hv.1
  rw [Nat.mul_add] at lv
  refine spec_bind (Pts.vec_from vs ld (by omega)) fun s es => spec_bind (share_spec hy hg 0#usize y.k (b := false) (by simp) (by omega)
    (Y := fun g s => p.read t 6 b (polysPerVector t + g) s) (N := zeroed t 6) (by omega) ?_ (given := testVal.slice) g0 (by simp) (n := 6) (by omega)) fun r hr => ?_
  · have := hv.drop ld.val
    rw [el, Nat.mul_add, Nat.add_sub_cancel_left] at this
    rw [es, ek, el]
    exact this.congr fun x _ => by rw [Nat.mul_add_div (by omega), Nat.mul_add_mod]
  refine spec_bind (Pts.vec_to vs ld (by omega)) fun s' es' => spec_bind (Pₘ := fun z : packed.desk.Desk × alloc.vec.Vec (alloc.vec.Vec U8) => z.1.layout = some y ∧ z.1.covers = d.covers ∧
    HoldsQ z.1.nonces.val (2816 * t.attempts) (nonceAt t (p.read t 6 b)) ∧ Pieces t z.2.val fun j => givenTo l (p.gives t 6 b) j 6) ?_ ?_
  · refine spec_bind (share_spec hy hg 1#usize 1#usize (b := true) (by simp) (by simp)
      (Y := fun g _ => p.read t 6 b (g / t.slots) (g % t.slots)) (N := t.slots * polysPerVector t) (by omega) ?_ hr (fun j => ?_) (n := 6) (by omega)) fun r' hr' => ?_
    · rw [es', el]; simpa using hv.take (m := t.slots * polysPerVector t) (by rw [Nat.mul_add]; omega)
    · have : (gotAt t j 6 (false, false, zeroed t 6)).length ≤ zeroed t 6 := (List.length_filter_le ..).trans (by simp)
      have := size_le_six [(false, (gotAt t j 6 (false, false, zeroed t 6)).length)]
      rw [List.nil_append, Byte.pack_length]; simp at *; omega
    have nn := D.nonces; rw [if_neg (by omega)] at nn
    exact spec_bind (round_nonces_spec hy { d with layout := some y } nn e hc.attempts hp (by omega) sl vs.deref (by rw [deref_val]; exact hv)) fun d' a =>
      (spec_ok _).2 ⟨a.1, a.2.1, a.2.2, hr'.congr fun j _ => by simp [givenTo, ht, vectors, gives, got_none, pack_none, RoundLog.gives, ek]⟩
  rintro ⟨d', g'⟩ ⟨a1, a2, a3, a4⟩
  refine (spec_ok _).2 ?_
  rw [if_neg (by omega), if_neg (by omega), e6']
  refine ⟨_, _, rfl, rfl, a4, fun p' ⟨v, e⟩ => ⟨⟨y, a1, hy⟩, fun _ => ?_, ?_⟩⟩
  · rw [show d'.covers = d.covers from a2, e, List.getElem?_append_left (by omega)]; exact D.covers (by omega)
  · rw [if_pos (by simp [e]; omega)]
    unfold openedNonce
    rw [read_congr e (by omega), e, List.getElem?_append_right (by omega), show 5 - p.rounds.length = 0 by omega]
    exact a3
/-- x plus the rounded opened part of the nonce of attempt i. -/
theorem plus_nonce_spec (D : CoordinatorIs d t p) (h6 : 6 ≤ p.rounds.length) (i : Usize) (hi : i.val < t.attempts) (x : Slice U32) {n : ℕ} {z : Vals}
    (hx : HoldsQ x.val n z) (hn : n ≤ 2816) : packed.desk.Desk.plus_nonce d i x ⦃ r =>
      HoldsQ r.val n (z + ofQ fun g => (flat (rounded t (openedNonce t p i.val) 0) g : ℤ)) ⦄ := by
  obtain ⟨y, -, hy⟩ := D.layout
  have a := D.nonces; rw [if_pos h6] at a
  refine spec_mono (plus_nonce' a hy.facts.K32 i hi x hx hn) fun r hr => hr.trans (List.map_congr_left fun g hg => ?_)
  have := List.mem_range.1 hg
  simp only [Pi.add_apply, after, ofQ, Nat.mul_add_div (show 0 < 2816 by omega), Nat.div_eq_of_lt (show g < 2816 by omega), Nat.mul_add_mod,
    Nat.mod_eq_of_lt (show g < 2816 by omega), Nat.add_zero]
end Refine.Moulin.Packed
