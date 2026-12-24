import Refine.Frazil.Proof.List.Base
import Refine.Frazil.Proof.Profile.Served
import Refine.Frazil.Proof.List.Number
/-! # A new signer, and the point of the response -/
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
open Finset
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

theorem set_ne! {α : Type} [Inhabited α] (l : List α) {a b : ℕ} (x : α) (h : a ≠ b) : (l.set a x)[b]! = l[b]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
theorem set_self! {α : Type} [Inhabited α] (l : List α) {a : ℕ} (x : α) (h : a < l.length) : (l.set a x)[a]! = x := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
theorem nats_at {ty : UScalarTy} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, h]
theorem nats_at! {ty : UScalarTy} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = (l[i]!).val := by
  rw [nats_at l h, getElem!_pos l i h]

theorem turn_spec (out points : Slice U32) (weight : U32) {w : Fq} (ho : out.val.length = 2560) (hp : points.val.length = 1280)
    (hr : Red points.val) (hw : IsQ weight w) : list.turn out points weight ⦃ r => r.val.length = 2560 ∧ ∀ i < 1280,
      IsQ r.val[512 * (i / 256) + i % 256]! (-(w * ((nats points.val)[i]! : ℕ))) ∧
      IsQ r.val[512 * (i / 256) + i % 256 + 256]! (w * ((nats points.val)[i]! : ℕ)) ⦄ := by
  unfold list.turn list.turn_loop
  step with places_spec 0#usize (by simp) as ⟨n, hn⟩
  have hn : n.val = 1280 := hn
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = 2560 ∧ ∀ i < k,
      IsQ r.val[512 * (i / 256) + i % 256]! (-(w * ((nats points.val)[i]! : ℕ))) ∧
      IsQ r.val[512 * (i / 256) + i % 256 + 256]! (w * ((nats points.val)[i]! : ℕ))) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hl, I⟩
    have hi' : i.val < points.val.length := by omega
    have lt := hr _ (List.getElem_mem hi')
    simp only [list.turn_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq points i hi']
    step with Mldsa.mul_spec weight _ hw.1 lt as ⟨y, y1, y2⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨a, ea⟩
    step with Mldsa.sub_spec 0#u32 y (by decide) y1 as ⟨z, z1, z2⟩
    step as ⟨o1, h1⟩
    step as ⟨b, eb⟩
    step as ⟨o2, h2⟩
    have ea : a.val = 512 * (i.val / 256) + i.val % 256 := by omega
    have ey : IsQ y (w * ((nats points.val)[i.val]! : ℕ)) := ⟨y1, by rw [nats_at _ hi', ← hw.2]; exact y2⟩
    have ez : IsQ z (-(w * ((nats points.val)[i.val]! : ℕ))) := ⟨z1, by rw [← ey.2]; simpa [res] using z2⟩
    have v : o2.val = (x.val.set a.val z).set b.val y := by rw [h2, h1]; simp
    refine ⟨_, rfl, by simp [v, hl], fun j hj => ?_⟩
    rw [v]
    by_cases c : j = i.val
    · subst c
      rw [← ea, ← eb, set_ne! _ _ (by omega), set_self! _ _ (by omega), set_self! _ _ (by simp; omega)]
      exact ⟨ez, ey⟩
    · rw [set_ne! _ _ (by omega), set_ne! _ _ (by omega), set_ne! _ _ (by omega), set_ne! _ _ (by omega)]
      exact I j (by omega)
  · rintro it it' x e h
    simp only [list.turn_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hn ▸ h⟩

theorem write_range (v : alloc.vec.Vec U32) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) v ⟨a, b⟩ ⦃ s back =>
      s.val.length = b.val - a.val ∧ ∀ s' : Slice U32, s'.val.length = b.val - a.val → (back s').val.length = v.val.length ∧
        ∀ j, (back s').val[j]! = if a.val ≤ j ∧ j < b.val then s'.val[j - a.val]! else v.val[j]! ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice hab hb) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨l, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec U32).val = v.val.setSlice! a.val s'.val := by rw [vec_mk_val, eb, Slice.setSlice!_val]; rfl
  dsimp only
  rw [this]
  refine ⟨by simp, fun j => ?_⟩
  split <;> simp_lists

variable [X : Ext]

theorem turns_spec (W : Words64) (sh : key.Share) (hp : Served sh.group.profile) (me : sh.me.val < sh.group.profile.n.val)
    (ll : sh.lanes.val.length = lanes sh.group.profile) (lv : ∀ v ∈ sh.lanes.val, v.val.length = 1280 ∧ Red v.val) :
    list.turns sh sh.lanes.deref ⦃ r => Turned sh r.val.val ⦄ := by
  have M := umax W
  have sz := wide_sizes hp
  have hκ : sh.lanes.deref.len.val = lanes sh.group.profile := by simpa using ll
  unfold list.turns list.turns_loop
  step with places_spec 0#usize (by simp) as ⟨n, hn⟩
  have hn : n.val = 1280 := hn
  step as ⟨len, hlen⟩
  step as ⟨all, hall⟩
  step with alloc.vec.from_elem_spec as ⟨v, hv, hv'⟩
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U32)) => r.val.val.length = 2560 * lanes sh.group.profile ∧
    ∀ l < k, ∀ i : Fin (5 * 256),
      let x := laneWeight sh.group.profile l sh.me.val * lanePoints sh l i
      let n := 2560 * l + 512 * (i.val / 256) + i.val % 256
      IsQ r.val.val[n]! (-x) ∧ IsQ r.val.val[n + 256]! x) _ _ _ _ (by simp) ⟨by rw [ho, hv, List.length_replicate, hall, hlen, hn, hκ], by simp⟩ ?_ ?_
  · rintro s it it' x hs e ⟨hl, I⟩
    simp only [list.turns_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e1 : i1.val = 2560 * s.val := by rw [e1, hlen, hn]
    have e3 : i3.val = 2560 * s.val + 2560 := by rw [e3, e2, hlen, hn]; ring
    step with write_range x.val i1 i3 (by omega) (by omega) as ⟨part, back, hpart, hback⟩
    have hs' : s.val < sh.lanes.val.length := by omega
    obtain ⟨l1, l2⟩ := lv _ (List.getElem_mem hs')
    step as ⟨v1, ev⟩
    obtain rfl : v1 = sh.lanes.val[s.val] := by simpa using ev
    step with lane_weight_on sh.group.profile s sh.me hp (by omega) (by omega) as ⟨w, hw⟩
    step with turn_spec part (sh.lanes.val[s.val]).deref w (by omega) (by simpa using l1) (by simpa using l2) hw as ⟨y, y1, y2⟩
    obtain ⟨b1, b2⟩ := hback y (by omega)
    refine ⟨_, rfl, by rw [← hl]; exact b1, fun l hl' i => ?_⟩
    have hi : i.val < 1280 := i.isLt
    dsimp only
    rw [b2, b2]
    by_cases c : l = s.val
    · subst c
      rw [if_pos (by omega), if_pos (by omega), show 2560 * s.val + 512 * (i.val / 256) + i.val % 256 - i1.val =
        512 * (i.val / 256) + i.val % 256 by omega, show 2560 * s.val + 512 * (i.val / 256) + i.val % 256 + 256 - i1.val =
        512 * (i.val / 256) + i.val % 256 + 256 by omega]
      simpa only [lanePoints, getElem!_pos sh.lanes.val s.val hs', deref_val] using y2 i.val hi
    · rw [if_neg (by omega), if_neg (by omega)]
      exact I l (by omega) i
  · rintro it it' x e h
    simp only [list.turns_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by unfold Turned; rw [hκ] at h; exact h⟩
theorem new_on {aes} (hX : Real X aes) {R : Profile → Prop} {K} (on) (sh : key.Share) (k : seed_engine.keys.Keys) (x)
    (hR : ∀ p, R p → Served p) (h : ShareOn R sh) (ho : EitherBy on k) (hk : K k) (hm : MadeOn sh k) (hx : Second sh x) :
    Signer.new sh k x ⦃ s => SignerOn R K s ∧ s.share = sh ∧ s.keys = k ∧ s.second = x ∧ s.without = (0#u64, 0#u64) ⦄ := by
  have h' : ShareOn Served sh := h.mono (hR _ h.group.row)
  unfold Signer.new
  step with layer_on on k sh.group.kid ho as ⟨layer, hl⟩
  rcases x with _ | ⟨k', m⟩
  · step with turns_spec hX.words sh h'.group.row h.me (h.vectors.lane.1.trans (if_neg hx)) h.vectors.lane.2 as ⟨turns, ht⟩
    step with offsets_spec hX sh.group h'.group as ⟨table, ho⟩
    step with own_spec hX.words sh (h.mono h'.group.row.toTabled) k as ⟨own, hw⟩
    exact ⟨h, ⟨hk, hm⟩, hl, ho, ht, hx, hw⟩
  · have := turns_spec hX.words { sh with lanes := m.lanes, gamma := m.gamma } h'.group.row h.me hx.2.2.2.1.1 hx.2.2.2.1.2
    step with (show list.turns sh m.lanes.deref ⦃ r => Turned { sh with lanes := m.lanes, gamma := m.gamma } r.val.val ⦄ from this) as ⟨turns, ht⟩
    step with offsets_spec hX sh.group h'.group as ⟨table, ho⟩
    step with own_spec hX.words sh (h.mono h'.group.row.toTabled) k as ⟨own, hw⟩
    exact ⟨h, ⟨hk, hm⟩, hl, ho, ht, hx, hw⟩
theorem new_spec {aes} (hX : Real X aes) (sh : key.Share) (k : seed_engine.keys.Keys) (h : FitShare sh) (hk : Fit k) (hm : MadeOn sh k) :
    Signer.new sh k none ⦃ s => FitSigner s ∧ s.share = sh ∧ s.keys = k ∧ s.without = (0#u64, 0#u64) ⦄ :=
  spec_mono (new_on hX none sh k none (fun _ h => h.served) h hk.eitherBy hk hm h.group.row.loose) fun _ e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩
/-- The bytes of Z. -/
def zBytes (s : Signer) (a : items.Attempt) (c : Chal) : Bytes :=
  let p := s.share.group.profile
  pack 23 ((List.range (bundles p)).map fun t =>
    (respond (lanes p) (laneWeight p · s.share.me.val) (lanePoints (working s)) ((nats a.packed.val)[·]!) c t).val)
theorem zBytes_length (s : Signer) (a : items.Attempt) (c : Chal) : (zBytes s a c).length = (bundles s.share.group.profile * 23 + 7) / 8 := by
  simp [zBytes, pack]

/-- The entries f at these places, with their signs. -/
def tapSum (l : List (Usize × Bool)) (f : ℕ → Fq) : Fq := (l.map fun x => if x.2 then -f x.1.val else f x.1.val).sum
theorem taps_spec (a : Array I64 256#usize) {c : Chal} (hr : IntsAre a.val c) (hc : ∀ i, |c i| ≤ 1) : list.taps a ⦃ r =>
    r.val.length ≤ 256 ∧ (∀ x ∈ r.val, 1 ≤ x.1.val ∧ x.1.val ≤ 256) ∧ ∀ f, tapSum r.val f = ∑ b : Fin 256, (c b : Fq) * f (256 - b.val) ⦄ := by
  unfold list.taps list.taps_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (Usize × Bool)) => r.val.length ≤ k ∧ (∀ x ∈ r.val, 1 ≤ x.1.val ∧ x.1.val ≤ 256) ∧
    ∀ f, tapSum r.val f = ∑ b ∈ range k, ((a.val[b]!).val : Fq) * f (256 - b)) _ _ _ _ (by simp) (by simp [tapSum]) ?_ ?_
  · rintro b it it' x hb e ⟨hl, hx, I⟩
    have hb : b.val < 256 := by simpa using hb
    have big := usize_big
    have one := abs_le.1 (hc ⟨b.val, hb⟩)
    rw [← ints_at hr ⟨b.val, hb⟩] at one
    simp only [list.taps_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    have hu' : a.val[b.val]! = u := by rw [hu, getElem!_pos a.val b.val (by simp; omega)]
    dsimp only at one
    rw [hu'] at one
    split
    · rename_i nz
      have nz : u.val ≠ 0 := by scalar_tac
      step as ⟨d, hd⟩
      step as ⟨u', hu2⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, by simp [hy]; omega, fun z hz => ?_, fun f => ?_⟩
      · rw [hy, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hx z hz
        · dsimp only; omega
      · rw [sum_range_succ, ← I f, hu', hy, tapSum, tapSum, List.map_append, List.sum_append, hu2, ← hu]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hd, decide_eq_true_eq]
        congr 1
        split
        · rw [show u.val = -1 by scalar_tac]; simp
        · rw [show u.val = 1 by scalar_tac]; simp
    · rename_i z
      have z : u.val = 0 := by scalar_tac
      rw [spec_ok]
      exact ⟨_, rfl, by omega, hx, fun f => by rw [sum_range_succ, ← I f, hu', z]; simp⟩
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [list.taps_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h1, h2, fun f => ?_⟩
    rw [h3 f, show (256#usize).val = 256 from rfl, sum_range]
    exact sum_congr rfl fun i _ => by rw [ints_at hr i]

theorem tapped_spec (row : Slice U32) (places : Slice (Usize × Bool)) (hl : places.val.length ≤ 256)
    (h : ∀ x ∈ places.val, x.1.val < row.val.length ∧ (row.val[x.1.val]!).val < q) : list.tapped row places ⦃ r =>
      r.val ≤ 256 * 8380417 ∧ (r.val : Fq) = tapSum places.val fun a => res row.val[a]! ⦄ := by
  unfold list.tapped list.tapped_loop
  refine index_loop _ (fun k (r : U64) => r.val ≤ k * 8380417 ∧ (r.val : Fq) = tapSum (places.val.take k) fun a => res row.val[a]!) _ _ _ _
    (by simp) (by simp [tapSum]) ?_ ?_
  · rintro b it it' s hb e ⟨h1, h2⟩
    have hb : b.val < places.val.length := by simpa using hb
    obtain ⟨lt, red⟩ := h _ (List.getElem_mem hb)
    rw [getElem!_pos row.val _ lt] at red
    have key : ∀ v : U32, v.val ≤ 8380417 → (v.val : Fq) = (if places.val[b.val].2 then -res row.val[places.val[b.val].1.val]!
        else res row.val[places.val[b.val].1.val]!) → let s' := core.num.U64.wrapping_add s (UScalar.cast .U64 v)
        s'.val ≤ (b.val + 1) * 8380417 ∧ (s'.val : Fq) = tapSum (places.val.take (b.val + 1)) fun a => res row.val[a]! := by
      intro v hv ev s'
      have c : (UScalar.cast .U64 v).val = v.val := by scalar_tac
      have es : s'.val = s.val + v.val := by
        simp only [s', core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, c]
        omega
      rw [es, List.take_succ_eq_append_getElem hb]
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_add, h2, ev]
      simp only [tapSum, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    generalize ht : places.val[b.val] = t at lt red key
    obtain ⟨i, neg⟩ := t
    simp only [list.tapped_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq places b hb, ht,
      Shelf.slice_index_eq row i lt, lift]
    dsimp only at lt red key
    rw [getElem!_pos row.val _ lt] at key
    cases neg
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok, spec_ok] at key ⊢
      exact ⟨_, rfl, key _ red.le rfl⟩
    · simp only [if_true, bind_tc_ok, spec_ok] at key ⊢
      have ev : (core.num.U32.wrapping_sub mldsa.ring.Q row.val[i.val]).val = q - row.val[i.val].val := by
        simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size32, Refine.Mldsa.Q_val, q] at red ⊢
        omega
      exact ⟨_, rfl, key _ (by rw [ev]; exact Nat.sub_le _ _) (by rw [ev, Nat.cast_sub red.le, ZMod.natCast_self, res, zero_sub])⟩
  · rintro it it' s e ⟨h1, h2⟩
    simp only [list.tapped_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1.trans (Nat.mul_le_mul_right _ (by simpa using hl)), by simpa using h2⟩

/-- The taps on a row of turned points give a coefficient of the product with the challenge. -/
theorem turned_scale {sh : key.Share} {v : List U32} (h : Turned sh v) (c : Chal) {l : ℕ} (hl : l < lanes sh.group.profile) (i : Fin (5 * 256)) :
    ∑ b : Fin 256, (c b : Fq) * res v[2560 * l + 512 * (i.val / 256) + i.val % 256 + (256 - b.val)]! =
      laneWeight sh.group.profile l sh.me.val * Common.scale c (lanePoints sh l) i := by
  have e : Common.scale c (lanePoints sh l) i =
      Common.Negacyclic.mul (fun k => (c k : Fq)) (fun e => lanePoints sh l (finProdFinEquiv (i.divNat, e))) i.modNat := rfl
  rw [e, Common.Negacyclic.mul_comm', Common.Negacyclic.mul, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hb := b.isLt
  have hi : i.val < 1280 := i.isLt
  have hk : i.modNat.val = i.val % 256 := rfl
  have hn : (finProdFinEquiv (i.divNat, i.modNat - b) : Fin (5 * 256)).val = (i.modNat - b).val + 256 * (i.val / 256) := rfl
  have hs : (i.modNat - b).val = (256 - b.val + i.val % 256) % 256 := by rw [Fin.sub_def, hk]
  obtain ⟨lo, up⟩ := h.2 l hl (finProdFinEquiv (i.divNat, i.modNat - b))
  rw [hn, hs] at lo up
  split
  · rename_i le
    have le : b.val ≤ i.val % 256 := le
    rw [show 2560 * l + 512 * (i.val / 256) + i.val % 256 + (256 - b.val) = 2560 * l + 512 * (((256 - b.val + i.val % 256) % 256 + 256 * (i.val / 256)) / 256) +
      ((256 - b.val + i.val % 256) % 256 + 256 * (i.val / 256)) % 256 + 256 by omega, up.2]
    ring
  · rename_i le
    have le : ¬ b.val ≤ i.val % 256 := le
    rw [show 2560 * l + 512 * (i.val / 256) + i.val % 256 + (256 - b.val) = 2560 * l + 512 * (((256 - b.val + i.val % 256) % 256 + 256 * (i.val / 256)) / 256) +
      ((256 - b.val + i.val % 256) % 256 + 256 * (i.val / 256)) % 256 by omega, lo.2]
    ring
theorem turned_red {sh : key.Share} {v : List U32} (h : Turned sh v) {l a e : ℕ} (hl : l < lanes sh.group.profile) (ha : a < 5) (he : e < 512) :
    (v[2560 * l + 512 * a + e]!).val < q := by
  obtain ⟨lo, up⟩ := h.2 l hl ⟨256 * a + e % 256, by omega⟩
  dsimp only at lo up
  by_cases c : e < 256
  · rw [show 2560 * l + 512 * a + e = 2560 * l + 512 * ((256 * a + e % 256) / 256) + (256 * a + e % 256) % 256 by omega]; exact lo.1
  · rw [show 2560 * l + 512 * a + e = 2560 * l + 512 * ((256 * a + e % 256) / 256) + (256 * a + e % 256) % 256 + 256 by omega]; exact up.1

theorem sums_loop (W : Words64) (sh : key.Share) (hp : Served sh.group.profile) (z : zeroize.Zeroizing (alloc.vec.Vec U32)) (hz : Turned sh z.val.val)
    (places : alloc.vec.Vec (Usize × Bool)) (c : Chal) (h1 : places.val.length ≤ 256) (h2 : ∀ x ∈ places.val, 1 ≤ x.1.val ∧ x.1.val ≤ 256)
    (h3 : ∀ f, tapSum places.val f = ∑ b : Fin 256, (c b : Fq) * f (256 - b.val)) (κ n : Usize) (hκ : κ.val = lanes sh.group.profile)
    (hn : n.val = 1280) (sums : zeroize.Zeroizing (alloc.vec.Vec U64)) (h0 : sums.val.val = List.replicate (bundles sh.group.profile) 0#u64) :
    Signer.response_loop0 ⟨0#usize, n⟩ z places κ sums ⦃ r => r.val.val.length = bundles sh.group.profile ∧ ∀ t < bundles sh.group.profile,
      (r.val.val[t]!).val ≤ 1280 * (256 * 8380417) ∧ ((r.val.val[t]!).val : Fq) = ∑ i : Fin (5 * 256) with i.val / κ.val = t,
        laneWeight sh.group.profile (i.val % κ.val) sh.me.val * Common.scale c (lanePoints sh (i.val % κ.val)) i ⦄ := by
  have M := umax W
  have sz := wide_sizes hp
  unfold Signer.response_loop0
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U64)) => r.val.val.length = bundles sh.group.profile ∧
    ∀ t < bundles sh.group.profile, (r.val.val[t]!).val ≤ k * (256 * 8380417) ∧ ((r.val.val[t]!).val : Fq) =
      ∑ i : Fin (5 * 256) with i.val < k ∧ i.val / κ.val = t,
        laneWeight sh.group.profile (i.val % κ.val) sh.me.val * Common.scale c (lanePoints sh (i.val % κ.val)) i) _ _ _ _ (by simp)
    ⟨by simp [h0], fun t ht => by simp [h0, ht]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hl, I⟩
    have hi : i.val < 1280 := hn ▸ hi
    have lm : i.val % κ.val < κ.val := Nat.mod_lt _ (by omega)
    have ld : i.val / κ.val < bundles sh.group.profile := by
      rw [bundles, ← hκ, show 1280 + κ.val - 1 = 1279 + κ.val by omega, Nat.add_div_right _ (by omega)]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    simp only [Signer.response_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have e7 : i7.val = 2560 * (i.val % κ.val) + 512 * (i.val / 256) + i.val % 256 := by omega
    have hz1 := hz.1
    step as ⟨row, hrow, hlen⟩
    have at' : ∀ a, row.val[a]! = z.val.val[i7.val + a]! := fun a => by rw [hrow]; simp
    step with tapped_spec row places.deref (by simpa using h1) (fun y hy => by
      have := h2 y (by simpa using hy)
      refine ⟨by rw [hrow, List.length_drop]; omega, ?_⟩
      rw [at', e7, add_assoc]; exact turned_red hz (by omega) (by omega) (by omega)) as ⟨sum, s1, s2⟩
    rw [deref_val, h3] at s2
    simp only [at', e7] at s2
    rw [turned_scale hz c (hκ ▸ lm) ⟨i.val, hi⟩] at s2
    step as ⟨i8, e8⟩
    have lx : i8.val < x.val.val.length := by omega
    obtain ⟨b1, b2⟩ := I i8.val (by omega)
    rw [getElem!_pos x.val.val _ lx] at b1 b2
    rw [Shelf.index_eq' _ _ lx, bind_tc_ok]
    step as ⟨w, hw⟩
    have ew : w.val = x.val.val[i8.val].val + sum.val := by
      simp only [hw, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64]; omega
    step as ⟨i11, e11⟩
    rw [Shelf.index_mut_eq' x.val i11 (by omega), bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by simp [hl], fun t ht => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    have split : ∀ t, (univ.filter fun j : Fin (5 * 256) => j.val < i.val + 1 ∧ j.val / κ.val = t) =
        if i.val / κ.val = t then insert ⟨i.val, hi⟩ (univ.filter fun j : Fin (5 * 256) => j.val < i.val ∧ j.val / κ.val = t)
        else univ.filter fun j : Fin (5 * 256) => j.val < i.val ∧ j.val / κ.val = t := fun t => by
      ext j
      by_cases c : j.val = i.val
      · split <;> rename_i d <;> simp [Fin.ext_iff, c, d]
      · split <;> simp [Fin.ext_iff, c] <;> omega
    rw [split t]
    by_cases c : i.val / κ.val = t
    · subst c
      rw [if_pos rfl, sum_insert (by simp), e11, set_self! _ _ (by omega), ew, Nat.cast_add, b2, s2, ← e8]
      exact ⟨by omega, add_comm _ _⟩
    · rw [if_neg c, set_ne! _ _ (by omega)]
      exact ⟨(I t ht).1.trans (by omega), (I t ht).2⟩
  · rintro it it' x e ⟨a, b⟩
    simp only [Signer.response_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, a, fun t ht => ⟨hn ▸ (b t ht).1, ?_⟩⟩
    rw [(b t ht).2]
    exact sum_congr (filter_congr fun i _ => by rw [hn]; exact and_iff_right i.isLt) fun _ _ => rfl

theorem response_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (r : moulin_core.pick.Pick) (c : Chal) (a : stock.Ready)
    (out : alloc.vec.Vec U8) (hr : IntsAre r.c.val c) (hc : ∀ i, |c i| ≤ 1) (ha : FitAttempt s.share.group.profile a.data)
    (ho : out.val.length < 2 ^ 50) : Signer.response s r a out ⦃ v => bytes v.val = bytes out.val ++ zBytes s a.data c ⦄ := by
  have hp := hs.share.group.row
  have sz := wide_sizes hp
  unfold Signer.response
  step with taps_spec r.c hr hc as ⟨places, h1, h2, h3⟩
  step as ⟨κ, hκ⟩
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec as ⟨v, hv, hv'⟩
  step as ⟨sums, hsums⟩
  step as ⟨n', hn'⟩
  step with alloc.vec.from_elem_spec as ⟨v', hv1, hv1'⟩
  step as ⟨z, hz⟩
  step with places_spec 0#usize (by simp) as ⟨all, hall⟩
  step with sums_loop W (working s) hp s.turns hs.turns places c h1 h2 h3 κ all hκ hall sums (by rw [hsums, hv, hn]; rfl) as ⟨u, u1, u2⟩
  simp only [show (working s).group = s.share.group from rfl, show (working s).me = s.share.me from rfl] at u1 u2
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have zl : z.val.val.length = bundles s.share.group.profile := by rw [hz, hv1, List.length_replicate, hn']
  let Z := respond (lanes s.share.group.profile) (laneWeight s.share.group.profile · s.share.me.val) (lanePoints (working s))
    ((nats a.data.packed.val)[·]!) c
  refine spec_bind (Pₘ := fun y : zeroize.Zeroizing (alloc.vec.Vec U32) => y.val.val.length = bundles s.share.group.profile ∧
    ∀ t < bundles s.share.group.profile, (y.val.val[t]!).val = (Z t).val) ?_ fun y ⟨y1, y2⟩ => ?_
  · unfold Signer.response_loop1
    refine index_loop _ (fun k (y : zeroize.Zeroizing (alloc.vec.Vec U32)) => y.val.val.length = bundles s.share.group.profile ∧
      ∀ t < k, (y.val.val[t]!).val = (Z t).val) _ _ _ _ (by simp) ⟨zl, by simp⟩ ?_ ?_
    · rintro t it it' x ht e ⟨hl, I⟩
      have ht : t.val < bundles s.share.group.profile := by simpa [zl] using ht
      have hu : t.val < u.val.val.length := by omega
      have hm : t.val < a.data.packed.val.length := by rw [ha.packed.1]; exact ht
      have red : a.data.packed.val[t.val].val < 8380417 := ha.packed.2 _ (List.getElem_mem hm)
      obtain ⟨b1, b2⟩ := u2 t.val ht
      rw [getElem!_pos u.val.val t.val hu] at b1 b2
      simp only [Signer.response_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Shelf.index_eq _ _ hu, Shelf.index_eq _ _ hm, Shelf.index_eq' _ _ hu,
        Shelf.index_eq' _ _ hm, lift, Shelf.index_mut_eq x.val t (by omega), Shelf.index_mut_eq' x.val t (by omega)]
      have es : (core.num.U64.wrapping_add u.val.val[t.val] (UScalar.cast .U64 a.data.packed.val[t.val])).val =
          u.val.val[t.val].val + a.data.packed.val[t.val].val := by
        have c : (UScalar.cast .U64 a.data.packed.val[t.val]).val = a.data.packed.val[t.val].val := by scalar_tac
        simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, c]; omega
      step with Mldsa.reduce_spec _ (by rw [es]; omega) as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hl], fun j hj => ?_⟩
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases c : j = t.val
      · subst c
        rw [set_self! _ _ (by omega), hw, es]
        refine (ZMod.val_natCast (n := q) _).symm.trans (congrArg ZMod.val ?_)
        rw [Nat.cast_add, b2, hκ, add_comm]
        simp only [Z, respond, nats_at _ hm]
      · rw [set_ne! _ _ (Ne.symm c)]; exact I j (by omega)
    · rintro it it' x e ⟨a, b⟩
      simp only [Signer.response_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, a, by simpa [zl] using b⟩
  · have en : nats y.val.val = (List.range (bundles s.share.group.profile)).map fun t => (Z t).val :=
      List.ext_getElem (by simp [y1]) fun t t1 t2 => by
        have ht : t < y.val.val.length := by simpa using t1
        have := y2 t (y1 ▸ ht)
        rw [getElem!_pos y.val.val t ht] at this
        simpa [nats] using this
    refine spec_mono (put_values_spec W out _ 23#usize (by omega) (by simp; omega) (by simp) fun x hx => ?_) fun v hv => ?_
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have ht' : t < y.val.val.length := by simpa using ht
      have := y2 t (y1 ▸ ht')
      rw [getElem!_pos y.val.val t ht'] at this
      have lt : (Z t).val < 8380417 := ZMod.val_lt _
      simp only [deref_val]
      show _ < 2 ^ 23
      omega
    · rw [hv, deref_val, en]; rfl

end Refine.Frazil.Proof.Lists
