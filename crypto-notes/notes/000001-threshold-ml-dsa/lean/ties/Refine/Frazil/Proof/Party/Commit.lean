import Refine.Frazil.Proof.Party.Join
import Refine.Frazil.Proof.Commit.Places
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party Approval)
open frazil.stock (Held Ready Mark)
open seed_engine (Abort)
open Common (Bytes)
open frazil.items (Made Kit)

namespace Committing
abbrev Keys := Array (Array U8 64#usize) 2#usize
def zero : Array U8 64#usize := Array.repeat 64#usize 0#u8
def zeros : Keys := Array.repeat 2#usize zero
def bare (k : Kit) : Kit := { k with bits := .new U8 }
theorem zero_eq : bytes zero.val = List.replicate 64 0 := by decide
theorem zeros_eq : asKeys zeros.val = List.replicate 2 (List.replicate 64 0) := by decide
theorem three_eq (s : list.Signer) : party.three s = ok (decide (Three s.share.group.profile)) := by
  unfold party.three Three; rw [Proof.form_eq]
theorem holds_eq (s : list.Signer) (r : U64) : list.Signer.holds s r = ok true := rfl
theorem take_eq {T : Type} (v : alloc.vec.Vec T) : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) v = ok (v, .new T) := by
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
theorem moved_eq (k : Kit) : party.moved k = ok (k, bare k) := by simp only [party.moved, take_eq, bind_tc_ok, uncurry_apply_pair, bare]
theorem each_ends (l : List U8) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    obtain ⟨m, e⟩ := ih
    simp only [zeroize.each, e, zeroize.Zeroize.Blanket.zeroize, U8.Insts.ZeroizeDefaultIsZeroes, bind_tc_ok]
    exact ⟨_, rfl⟩
theorem wipe_eq (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v =
    ok (.new U8) := by
  obtain ⟨m, e⟩ := each_ends v.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok]

theorem erase_spec (m : Made) : party.garbled_loop ⟨0#usize, alloc.vec.Vec.len m.kits⟩ m ⦃ r =>
    r = { m with kits := r.kits } ∧ r.kits.val = m.kits.val.map bare ⦄ := by
  unfold party.garbled_loop
  refine index_loop _ (fun k (r : Made) => r = { m with kits := r.kits } ∧ r.kits.val = (m.kits.val.take k).map bare ++ m.kits.val.drop k)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < m.kits.val.length := by simpa using hi
    have hi' : i.val < r.kits.val.length := by rw [h2]; simp; omega
    have now : r.kits.val[i.val] = m.kits.val[i.val] := by simp [h2, List.getElem_append_right, Nat.min_eq_left hi.le]
    simp only [party.garbled_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_mut_eq _ _ hi', wipe_eq, now]
    refine (spec_ok _).2 ⟨_, rfl, by rw [h1], ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, h2]
    rw [List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi, List.set_append_right _ _ (by simp), List.map_append,
      List.length_map, List.length_take, Nat.min_eq_left hi.le, Nat.sub_self, List.set_cons_zero, List.append_assoc]
    rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [party.garbled_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩

/-- Attempt a as it waits for its commitment. -/
def ready (m : Made) (three : Bool) (keys : List Keys) (a : ℕ) : Option Ready := m.attempts.val[a]?.map fun y =>
  ⟨y, if three then none else m.kits.val[a]?, if three then zeros else keys[a]?.getD zeros, .new U16, zero, .Sent⟩
/-- m' has the items of m from place k on. -/
structure From (m m' : Made) (three : Bool) (k : ℕ) : Prop where
  same : m' = { m with attempts := m'.attempts, kits := m'.kits }
  attempts : m'.attempts.val.length = m.attempts.val.length ∧ ∀ i, k ≤ i → m'.attempts.val[i]? = m.attempts.val[i]?
  kits : m'.kits.val.length = m.kits.val.length ∧ ∀ i, three = true ∨ k ≤ i → m'.kits.val[i]? = m.kits.val[i]?

theorem waiting_spec {m m' : Made} {three : Bool} (keys : Slice Keys) (a : Usize) (h : From m m' three a.val) (ha : a.val < m.attempts.val.length)
    (hk : three = false → a.val < m.kits.val.length ∧ a.val < keys.val.length) :
    party.waiting m' a three keys ⦃ r m'' => some r = ready m three keys.val a.val ∧ From m m'' three (a.val + 1) ⦄ := by
  have ha' : a.val < m'.attempts.val.length := h.attempts.1 ▸ ha
  have e1 : m'.attempts.val[a.val] = m.attempts.val[a.val] := by
    have := h.attempts.2 _ le_rfl
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem ha'] at this
    exact Option.some.inj this
  unfold party.waiting ready
  simp only [index_mut_eq _ _ ha', bind_tc_ok, uncurry_apply_pair, take_eq, e1, List.getElem?_eq_getElem ha, Option.map_some]
  have at' (x) : (m'.attempts.set a x).val.length = m.attempts.val.length ∧
      ∀ i, a.val + 1 ≤ i → (m'.attempts.set a x).val[i]? = m.attempts.val[i]? :=
    ⟨by simpa using h.attempts.1, fun i hi => by rw [← h.attempts.2 i (by omega)]; simp [List.getElem?_set_ne (show a.val ≠ i by omega)]⟩
  cases three with
  | true =>
    simp only [if_true, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, by rw [h.same], at' _, h.kits.1, fun i _ => h.kits.2 i (.inl rfl)⟩
  | false =>
    obtain ⟨k1, k2⟩ := hk rfl
    have k1' : a.val < m'.kits.val.length := h.kits.1 ▸ k1
    have e2 : m'.kits.val[a.val] = m.kits.val[a.val] := by
      have := h.kits.2 _ (.inr le_rfl)
      rw [List.getElem?_eq_getElem k1, List.getElem?_eq_getElem k1'] at this
      exact Option.some.inj this
    simp only [Bool.false_eq_true, if_false, index_mut_eq _ _ k1', bind_tc_ok, uncurry_apply_pair, moved_eq, slice_index_eq _ _ k2, e2,
      List.getElem?_eq_getElem k1, List.getElem?_eq_getElem k2, Option.getD_some]
    refine (spec_ok _).2 ⟨rfl, by rw [h.same], at' _, by simpa using h.kits.1, fun i hi => ?_⟩
    have hi : a.val + 1 ≤ i := by simpa using hi
    rw [← h.kits.2 i (.inr (by omega))]; simp [List.getElem?_set_ne (show a.val ≠ i by omega)]

theorem attempts_spec (m : Made) (three : Bool) (keys : Slice Keys) (v : alloc.vec.Vec (Option Ready)) (hv : v.val = [])
    (hk : three = false → m.attempts.val.length ≤ m.kits.val.length ∧ m.attempts.val.length ≤ keys.val.length) :
    party.stocked_loop0 ⟨0#usize, alloc.vec.Vec.len m.attempts⟩ m three keys v ⦃ m' r =>
      r.val = (List.range m.attempts.val.length).map (ready m three keys.val) ∧ From m m' three m.attempts.val.length ⦄ := by
  unfold party.stocked_loop0
  refine index_loop _ (fun k (s : Made × alloc.vec.Vec (Option Ready)) => s.2.val = (List.range k).map (ready m three keys.val) ∧ From m s.1 three k)
    _ _ _ _ (by simp) ⟨by simpa using hv, rfl, ⟨rfl, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨m', w⟩ hi e ⟨h1, h2⟩
    have hi : i.val < m.attempts.val.length := by simpa using hi
    have := m.attempts.property
    simp only [party.stocked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (waiting_spec keys i h2 hi fun c => by have := hk c; omega) ?_
    rintro ⟨r, m''⟩ ⟨e1, e2⟩
    obtain ⟨w', ew, hw⟩ := push_eq w (some r) (by rw [show w.val = _ from h1]; simp; omega)
    simp only [uncurry_apply_pair, ew, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hw, List.range_succ, List.map_append, show w.val = _ from h1, e1]; rfl, e2⟩
  · rintro it it' ⟨m', w⟩ e h
    simp only [party.stocked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem kits_spec (m : Made) (n : Usize) (hn : n.val ≤ m.kits.val.length) (v : alloc.vec.Vec (Option (Kit × Mark))) (hv : v.val = []) :
    party.stocked_loop1 ⟨0#usize, n⟩ m v ⦃ m' r => r.val = (m.kits.val.take n.val).map (fun k => some (k, .Free)) ∧ m' = { m with kits := m'.kits } ⦄ := by
  unfold party.stocked_loop1
  refine index_loop _ (fun k (s : Made × alloc.vec.Vec (Option (Kit × Mark))) => s.2.val = (m.kits.val.take k).map (fun k => some (k, .Free)) ∧
    s.1 = { m with kits := s.1.kits } ∧ s.1.kits.val.length = m.kits.val.length ∧ ∀ i, k ≤ i → s.1.kits.val[i]? = m.kits.val[i]?)
    _ _ _ _ (by simp) ⟨by simpa using hv, rfl, rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨m', w⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi : i.val < m.kits.val.length := by omega
    have hi' : i.val < m'.kits.val.length := by omega
    have := m.kits.property
    have e2 : m'.kits.val[i.val] = m.kits.val[i.val] := by
      have := h4 _ le_rfl
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
      exact Option.some.inj this
    obtain ⟨w', ew, hw⟩ := push_eq w (some (m.kits.val[i.val], .Free)) (by rw [h1]; simp; omega)
    simp only [party.stocked_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_mut_eq _ _ hi', moved_eq, e2, ew]
    refine (spec_ok _).2 ⟨_, rfl, by rw [hw, List.take_succ_eq_append_getElem hi, List.map_append, h1]; rfl, by rw [h2], by simpa using h3,
      fun j hj => ?_⟩
    rw [← h4 j (by omega)]; simp [List.getElem?_set_ne (show i.val ≠ j by omega)]
  · rintro it it' ⟨m', w⟩ e h
    simp only [party.stocked_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.1, h.2.1⟩

theorem stocked_spec (m : Made) (three : Bool) (keys : Slice Keys)
    (hk : three = false → m.attempts.val.length ≤ m.kits.val.length ∧ m.attempts.val.length ≤ keys.val.length) :
    party.stocked m three keys ⦃ h _ => (h.digest = m.digest ∧ h.rid = m.rid ∧ h.turn = m.order.turn ∧ h.steps.val = m.steps) ∧
      h.attempts.val = (List.range m.attempts.val.length).map (ready m three keys.val) ∧
      h.kits.val = (if three then m.kits.val.map fun k => some (k, .Free) else []) ∧ h.coins.val = List.replicate m.order.coins.val true ⦄ := by
  unfold party.stocked
  refine spec_bind (attempts_spec m three keys _ rfl hk) ?_
  rintro ⟨m1, a⟩ ⟨ha, f⟩
  have coins := alloc.vec.from_elem_spec core.clone.CloneBool true m.order.coins rfl
  cases three with
  | true =>
    have e : m1.kits.val = m.kits.val := List.ext_getElem? fun i => f.kits.2 i (.inl rfl)
    simp only [uncurry_apply_pair, if_true, bind_tc_ok]
    refine spec_bind (kits_spec m1 _ (by simp) _ rfl) ?_
    rintro ⟨m2, k⟩ ⟨hk, e2⟩
    simp only [uncurry_apply_pair]
    refine spec_bind coins fun c hc => ?_
    simp only [take_eq, zeroize.Zeroizing.new, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨by rw [show m2 = _ from e2, f.same]; exact ⟨rfl, rfl, rfl, rfl⟩, ha, by simpa [e] using hk, hc.1⟩
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (kits_spec m1 _ (by simp) _ rfl) ?_
    rintro ⟨m2, k⟩ ⟨hk, e2⟩
    simp only [uncurry_apply_pair]
    refine spec_bind coins fun c hc => ?_
    simp only [take_eq, zeroize.Zeroizing.new, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨by rw [show m2 = _ from e2, f.same]; exact ⟨rfl, rfl, rfl, rfl⟩, ha, by simpa using hk, hc.1⟩

theorem stocked_fit {p : Profile} {j made keys h} (row : Served p) (f : FitMade p j made) (s : Stocked p made keys h)
    (n : if Naming p then Quorum p h.signers.val else h.signers.val = 0) : FitHeld p h := by
  have := row.sizes
  have o4 := f.order.turn row.toTabled
  obtain ⟨o1, o2, o3, -⟩ := f.order
  refine ⟨?_, ⟨by rw [s.attempts.1, f.attempts.1]; exact o1, fun a ha => ?_⟩, ?_, by rw [s.coins]; simpa using o3, s.names.2.2.2 ▸ f.steps.1, n⟩
  · rw [s.names.2.2.1]; omega
  · obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ha
    have hi' : i < made.attempts.val.length := s.attempts.1 ▸ hi
    obtain ⟨x, e, e1, e2, -, e3, e4⟩ := s.attempts.2 i _ (List.getElem?_eq_getElem hi')
    rw [List.getElem?_eq_getElem hi, ei] at e
    cases e
    refine ⟨e1 ▸ f.attempts.2 _ (List.getElem_mem hi'), ?_, by rw [if_pos e3]; exact e2⟩
    split <;> rename_i c
    · rw [if_pos c] at e4; exact e4.1
    · rw [if_neg c] at e4
      have hk : i < made.kits.val.length := by rw [f.kits.1, madeKits, if_neg c, ← f.attempts.1]; exact hi'
      have g := (f.kits.2 i hk).1
      exact ⟨bare made.kits.val[i], by rw [e4.1, List.getElem?_eq_getElem hk]; rfl, g.slot, g.mask, rfl, by simp [bare]⟩
  · rw [s.kits]
    split <;> rename_i c
    · refine ⟨by rw [List.length_map, f.kits.1, madeKits, if_pos c]; exact o2, fun k hk => ?_⟩
      obtain ⟨y, hy, ⟨⟩⟩ := List.mem_map.1 hk
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact (f.kits.2 i hi).1
    · simp

theorem seeded_fit {p : Profile} {j sh own m} (f : FitMade p j m) : FitMade p j (seeded sh own m) := by
  refine ⟨f.order, ⟨by simpa [seeded] using f.nonces.1, fun a h => ?_⟩, f.attempts, f.kits, f.steps⟩
  have g := f.nonces.2 a (by simpa [seeded] using h)
  simp only [seeded, alloc.vec.Vec.from_val, List.getElem_mapIdx]
  exact ⟨g.slot, g.points, g.mask, g.own⟩
theorem rule_NAMED : rule.NAMED ⦃ _ => True ⦄ := by unfold rule.NAMED; step*
theorem rule_SEEDS : rule.SEEDS ⦃ _ => True ⦄ := by unfold rule.SEEDS; step*

variable [X : Ext]
/-- The newest batch takes the signers, or leaves. -/
theorem bind_spec (P : Party) {l x} (e : P.stock.val = l ++ [x]) (me : P.signer.share.me.val < 32) : Party.bind P ⦃ P' => P' = { P with stock := P'.stock } ∧
    P'.stock.val = l ++ if P.named.val = 0 ∨ P.named.val.testBit P.signer.share.me.val then [{ x with signers := P.named }] else [] ⦄ := by
  obtain ⟨r, er, -⟩ := spec_imp_exists rule_NAMED
  unfold Party.bind
  dsimp only
  have len : P.stock.val.length = l.length + 1 := by simp [e]
  step as ⟨i, hi⟩
  have hi : i.val = l.length := by scalar_tac
  have lt : i.val < P.stock.val.length := by omega
  have now : P.stock.val[i.val] = x := by simp [e, hi]
  have set : (alloc.vec.Vec.set P.stock i { x with signers := P.named }).val = l ++ [{ x with signers := P.named }] := by simp [e, hi]
  simp only [er, holds_eq, bind_tc_ok, if_true, index_mut_eq _ _ lt, index_mut_eq' _ _ lt, uncurry_apply_pair, now]
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, by rw [if_pos (.inl (by scalar_tac))]; exact set⟩
  have n0 : P.named.val ≠ 0 := by scalar_tac
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have bit := Proof.bit_val ha hb
  split
  · have : ¬ P.named.val.testBit P.signer.share.me.val := fun c => by rw [c] at bit; scalar_tac
    refine spec_bind (spend_spec _ i 3#u8 0#usize (by rw [set]; simp [hi])) fun s hs => (spec_ok _).2 ⟨rfl, ?_⟩
    rw [if_neg (by simp [n0, this]), hs, set, hi]
    simp [Store.spend, List.eraseIdx_append_of_length_le]
  · have : P.named.val.testBit P.signer.share.me.val := by_contra fun c => by simp only [c] at bit; scalar_tac
    exact (spec_ok _).2 ⟨rfl, by rw [if_pos (.inr this)]; exact set⟩
theorem commit_spec (hC : Commits) (hG : Garbles) {aes} (hX : Real X aes) {P : Party} (h : FitParty P) (hl : P.stock.val.length < 64)
    {made : Made} (f : FitMade P.signer.share.group.profile P.signer.share.me.val made) (fresh : Array U8 48#usize) {y}
    (hm : (seedKeys P.signer).me = P.signer.share.me)
    (hj : Fixed P.signer.share.group.profile → P.signer.share.group.profile.signers.val.testBit P.signer.share.me.val)
    (hy : y ∈ committed aes P.signer made (bytes fresh.val)) : Party.commit P made fresh ⦃ v P' => Sent v y.1 ∧
      ∃ x, Stocked P.signer.share.group.profile made y.2 x ∧ x.signers = P.named ∧ P' = { P with stock := P'.stock } ∧
        P'.stock.val = P.stock.val ++ if P.named.val = 0 ∨ P.named.val.testBit P.signer.share.me.val then [x] else [] ⦄ := by
  have hs := h.signer
  have row := hs.share.group.row
  have mo := hs.keys.2
  have el : P.signer.layer.val.deref.val.map (bytes ·.val) = layerKeys P.signer.keys (bytes P.signer.share.group.kid.val) := by
    rw [deref_val]; exact hs.layer
  have ll : P.signer.layer.val.deref.val.length = P.signer.share.group.profile.n.val := by
    have := congrArg List.length el
    rw [List.length_map] at this
    rw [this, ← mo.1.1]; simp [layerKeys]
  have big := usize_big
  have me : P.signer.share.me.val < 32 := by have := hs.share.me; have := row.sizes; omega
  obtain ⟨made', em, f, back⟩ : ∃ m, (ownOf P.signer.share P.signer.keys).elim made (fun x => seeded P.signer.share x.2 made) = m ∧
      FitMade P.signer.share.group.profile P.signer.share.me.val m ∧ ∀ x, Stocked P.signer.share.group.profile m y.2 x →
        Stocked P.signer.share.group.profile made y.2 x := by
    cases ownOf P.signer.share P.signer.keys
    exacts [⟨_, rfl, f, fun _ s => s⟩, ⟨_, rfl, seeded_fit f, fun _ s => ⟨s.names, s.attempts, s.kits, s.coins⟩⟩]
  unfold committed at hy
  simp only [em] at hy
  unfold Party.commit
  rw [three_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r = (P.signer.sealed, made')) ?_ ?_
  · rw [← em, ← hs.own]
    obtain ⟨r, er, -⟩ := spec_imp_exists rule_SEEDS
    cases P.signer.sealed with
    | none => simp
    | some own =>
      obtain ⟨_, es, rfl⟩ := spec_imp_exists ((hC aes hX).2.2.1 P.signer.share own made)
      simp [er, holds_eq, es, ownBytes]
  rintro _ rfl
  refine spec_mono (P₀ := fun r => Sent r.1 y.1 ∧ ∃ x, Stocked P.signer.share.group.profile made' y.2 x ∧ x.signers = P.named ∧
    r.2 = { P with stock := r.2.stock } ∧ r.2.stock.val = P.stock.val ++
      if P.named.val = 0 ∨ P.named.val.testBit P.signer.share.me.val then [x] else []) ?_ fun _ ⟨a, x, b, c⟩ => ⟨a, x, back x b, c⟩
  clear em back
  revert made'
  clear f made
  intro made f hy
  have o1 := f.order.1
  obtain ⟨u, hu, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨sg, esg, hsg⟩ := spec_imp_exists (Proof.signs_all P.signer.share.group.profile P.signer.share.me (by
    have := hs.share.me; have := row.sizes; omega))
  obtain rfl : sg = true := hsg.2 hj
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, esg, bind_tc_ok, if_true, uncurry_apply_pair]
  refine spec_bind ((hC aes hX).2.2.2 P.signer.share _ made.digest made.nonces.deref fresh (.new U8) made.order.turn.val u hs.share ll
    (by rw [deref_val, f.nonces.1]; omega) (by simp) (by simpa only [deref_val] using f.nonces.2) (by rw [el, deref_val]; exact hu)) ?_
  rintro out ⟨eo, lo⟩
  have eo : bytes out.val = u := by simpa using eo
  have fin (m : Made) (k : Slice Keys) (three : Bool) (o : alloc.vec.Vec U8) (ho : Sent o y.1)
      (hk : three = false → m.attempts.val.length ≤ m.kits.val.length ∧ m.attempts.val.length ≤ k.val.length)
      (hx : ∀ x : Held, (x.digest = m.digest ∧ x.rid = m.rid ∧ x.turn = m.order.turn ∧ x.steps.val = m.steps) ∧
        x.attempts.val = (List.range m.attempts.val.length).map (ready m three k.val) ∧
        x.kits.val = (if three then m.kits.val.map fun k => some (k, .Free) else []) ∧ x.coins.val = List.replicate m.order.coins.val true →
        Stocked P.signer.share.group.profile made y.2 x) :
      (do let Q ← (do let (x, _) ← party.stocked m three k; let v ← alloc.vec.Vec.push P.stock x; Party.bind { P with stock := v })
          ct.open_slice core.marker.CopyU8 o.deref
          ok (o, Q)) ⦃ r => Sent r.1 y.1 ∧ ∃ x, Stocked P.signer.share.group.profile made y.2 x ∧ x.signers = P.named ∧
      r.2 = { P with stock := r.2.stock } ∧ r.2.stock.val = P.stock.val ++
        if P.named.val = 0 ∨ P.named.val.testBit P.signer.share.me.val then [x] else [] ⦄ := by
    rw [bind_assoc_eq]
    refine spec_bind (stocked_spec m three k hk) ?_
    rintro ⟨x, _⟩ e
    obtain ⟨w, ew, hw⟩ := push_eq P.stock x (by omega)
    simp only [uncurry_apply_pair, ew, bind_tc_ok, ct.open_slice]
    refine spec_bind (bind_spec { P with stock := w } hw me) fun Q ⟨q1, q2⟩ => ?_
    exact (spec_ok _).2 ⟨ho, _, hx { x with signers := P.named } e, rfl, by rw [q1], q2⟩
  by_cases c : Three P.signer.share.group.profile
  · rw [if_pos c] at hy
    cases hy
    simp only [c, decide_true, if_true, zeroize.Zeroizing.new, bind_tc_ok, uncurry_apply_pair]
    refine fin made _ true out eo (by simp) ?_
    rintro x ⟨e1, e2, e3, e4⟩
    refine ⟨e1, ⟨by simp [e2], fun a z hz => ?_⟩, by rw [if_pos c]; exact e3, e4⟩
    have ha := (List.getElem?_eq_some_iff.1 hz).1
    have hz : made.attempts.val[a]? = some z := hz
    refine ⟨_, by rw [e2, List.getElem?_map, List.getElem?_range ha, Option.map_some, ready, hz]; rfl, rfl, rfl, zero_eq, rfl, ?_⟩
    rw [if_pos c]
    exact ⟨rfl, zeros_eq⟩
  · rw [if_neg c] at hy
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hy
    have lo' : out.val.length < 2 ^ 60 := by
      have := Finset.sum_le_card_nsmul (Finset.range made.nonces.deref.val.length) (commitBytes P.signer.share.group.profile · P.signer.share.me.val)
        (2 ^ 13) fun a _ => (Proof.commitBytes_lt row a _).le
      rw [← lo, ← eo, bytes_length, Finset.card_range, deref_val, f.nonces.1, smul_eq_mul] at this
      omega
    obtain ⟨⟨own, o⟩, es, e1, e2⟩ := spec_imp_exists ((hG aes hX P.signer.share (seedKeys P.signer) _ made fresh P.signer.without.1 out hs.share c hs.seeded.1
      hs.seeded.2 hm ll f lo').2 v (by rw [asKeys, el]; exact hv))
    rw [asKeys, el] at e2
    obtain ⟨m, er, em, ek⟩ := spec_imp_exists (erase_spec made)
    obtain ⟨r, eo', -⟩ := spec_imp_exists Proof.rule_COMMIT_ONCE
    have eg : party.garbled P.signer made fresh out = ok (own, m, o) := by
      unfold party.garbled
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Proof.Lists.seeds_eq, bind_tc_ok]
      show (garble.send _ _ _ _ _ P.signer.without.1 _ >>= _) = _
      simp only [es, eo', holds_eq, er, bind_tc_ok, if_true, uncurry_apply_pair]
    simp only [c, decide_false, Bool.false_eq_true, if_false, eg]
    have ea : m.attempts = made.attempts := by rw [em]
    have lk : own.val.val.length = made.attempts.val.length := by
      have := congrArg List.length e2
      simpa [Garbling.keys, f.attempts.1] using this
    have lk' : made.kits.val.length = made.attempts.val.length := by rw [f.kits.1, madeKits, if_neg c, f.attempts.1]
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine fin m _ false o (e1.trans (by rw [eo])) (fun _ => by rw [ea, ek, deref_val, List.length_map]; omega) ?_
    rintro x ⟨e3, e4, e5, e6⟩
    refine ⟨by rw [em] at e3; exact e3, ⟨by simp [e4, ea], fun a z hz => ?_⟩, by rw [if_neg c]; exact e5, by rw [em] at e6; exact e6⟩
    have ha := (List.getElem?_eq_some_iff.1 hz).1
    have hz : made.attempts.val[a]? = some z := hz
    refine ⟨_, by rw [e4, ea, List.getElem?_map, List.getElem?_range ha, Option.map_some, ready, ea, hz]; rfl, rfl, rfl, zero_eq, rfl, ?_⟩
    rw [if_neg c]
    refine ⟨by simp only [Bool.false_eq_true, if_false, ek, List.getElem?_map]; rfl, ?_⟩
    have hk : a < own.val.val.length := by omega
    simp only [Bool.false_eq_true, if_false, deref_val, List.getElem?_eq_getElem hk, Option.getD_some, ← e2]
    rw [getElem!_pos _ _ (by simpa using hk), List.getElem_map]
end Committing
open Joining

variable [X : Ext]
theorem rounds_of (hC : Commits) (hG : Garbles) : Rounds := by
  intro aes hX P b fresh h s
  have h0 : FitParty { P with work := none } := h.idle
  refine ⟨h0, by simp [Party.abandon], fun e => ⟨by simp [Party.step, e], ?_, by simp [Party.waits_for_verdict, e]⟩, fun B e =>
    ⟨by simp [Party.waits_for_verdict, e], fun x B' hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Party.verdict, e, core.option.Option.take, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, by rw [← e]⟩
  · have hx : batch.Batch.step B P.signer.share (P.signer.keys, seedKeys P.signer) b = ok (x, B') := hx
    simp only [Party.step, e, Proof.Lists.seeds_eq, bind_tc_ok, hx, bind_tc_ok, uncurry_apply_pair]
    cases x with
    | Ok _ =>
      simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨rfl, ⟨h.signer, h.memory, fun _ => h.room (by simp [e]), by simpa [e] using h.named⟩, rfl⟩
    | Err _ =>
      simp only [core.result.Result.is_err, bind_tc_ok, if_true]
      exact (spec_ok _).2 ⟨rfl, h0, rfl⟩
  · have hx : batch.Batch.finish B P.signer.share b = ok x := hx
    cases x with
    | Err _ => simp [Party.verdict, e, hx, core.option.Option.take, tryBranch, tryBack]
    | Ok made =>
      obtain ⟨s8, e8, h8⟩ := spec_imp_exists (show core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) made.digest { «end» := 8#usize } ⦃ s => bytes s.val = (bytes made.digest.val).take 8 ⦄ by
          step as ⟨s, hs⟩
          simp [hs, bytes_take, List.slice])
      obtain ⟨o, eo, ho⟩ := spec_imp_exists (batch_spec P.stock s8 (by have := congrArg List.length h8; simp at this; omega))
      have has : (memory P).Has (bytes made.digest.val) ↔ o.isSome := by
        rw [← Option.isSome_map (f := (·.val)), ho, h8, Store.batch, List.findIdx?_isSome, List.any_eq_true]
        simp [Memory.Has, memory]
      show if _ then _ else _
      split
      · have yes : core.option.Option.is_some o = true := has.1 ‹_›
        simp only [Party.verdict, e, hx, core.option.Option.take, tryBranch, bind_tc_ok, uncurry_apply_pair, e8, eo, if_pos yes]
        exact (spec_ok _).2 ⟨rfl, rfl⟩
      have no : ¬ core.option.Option.is_some o = true := mt has.2 ‹_›
      intro f hm hj y hy
      have hl := h.room (by simp [e])
      simp only [Party.verdict, e, hx, core.option.Option.take, tryBranch, bind_tc_ok, uncurry_apply_pair, e8, eo, if_neg no]
      refine spec_bind (Committing.commit_spec hC hG hX h0 hl f fresh hm hj hy) ?_
      rintro ⟨v, P'⟩ ⟨hv, x, hs, hn, e1, e2⟩
      have em : memory P' = ⟨P.stock.val ++ if P.named.val = 0 ∨ P.named.val.testBit P.signer.share.me.val then [x] else [], (memory P).lists⟩ := by
        rw [e1]; simp only [memory, e2]
      have es : P'.signer = P.signer := by rw [e1]
      refine (spec_ok _).2 ⟨⟨v, rfl, hv⟩, x, hs, hn, by rw [e1], em, es ▸ h.signer, ?_, fun w => (by rw [e1] at w; cases w), by rw [e1]; exact h0.named⟩
      rw [es, em]
      split
      swap
      · rw [List.append_nil]; exact h.memory
      refine ⟨⟨by simpa using hl, fun z hz => ?_⟩, h.memory.lists, h.memory.owned.push x⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact h.memory.store.2 z hz
      · rw [List.mem_singleton.1 hz]; exact Committing.stocked_fit h.signer.share.group.row f hs (by simpa [e, hn] using h.named)

end Refine.Frazil.Holder
