import Refine.FrazilLarge.Proof.Coordinator.Number
import Refine.FrazilLarge.Proof.Coordinator.Signature
import Refine.FrazilLarge.Proof.Sums.Response
/-! # One body -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable [W : Fact Words64] {c : Coordinator}

omit W in
theorem mapIdx_range {α β : Type} [Inhabited α] (l : List α) (f : ℕ → α → β) : l.mapIdx f = (List.range l.length).map fun j => f j l[j]! :=
  List.ext_getElem (by simp) fun j a _ => by simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]; rw [bang]
omit W in
theorem parts_loop (d : Digest) (ch : alloc.vec.Vec Digest) (i a b : Usize) (m : Messages) (S : Slice Usize) (n : Usize) (chain : Bool) {len : ℕ}
    (hn : n.val ≤ 100) (hm : m.val.length = n.val) (hS : S.val.length = n.val) (hc : ch.val.length = n.val) (e : b.val = a.val + len)
    (hx : ∀ x ∈ m.val, b.val ≤ x.val.length) (v : alloc.vec.Vec (alloc.vec.Vec U8)) (hv : v.val = []) :
    Coordinator.body_loop0 ⟨0#usize, n⟩ d ch i m a b S v chain ⦃ r k => k = chain ∧ (∀ x ∈ r.val, x.val.length = len) ∧ owned r.val =
      (owned m.val).mapIdx fun j x => if chain then hidden (bytes d.val) i.val (nats S.val)[j]! (digests ch)[j]! (cutAt x a.val len) else cutAt x a.val len ⦄ := by
  have := usize_big
  rw [mapIdx_range, owned_length, hm]
  unfold Coordinator.body_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) => s.2 = chain ∧ (∀ x ∈ s.1.val, x.val.length = len) ∧ owned s.1.val =
    (List.range k).map fun j => if chain then hidden (bytes d.val) i.val (nats S.val)[j]! (digests ch)[j]! (cutAt (owned m.val)[j]! a.val len)
      else cutAt (owned m.val)[j]! a.val len) _ _ _ _ (by simp) (by simp [hv, owned]) ?_ ?_
  · rintro j it it' ⟨o, _⟩ hj e' ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    have lo : o.val.length = j.val := by simpa using congrArg List.length h2
    simp only [Coordinator.body_loop0.body, e', bind_tc_ok, uncurry_apply_pair, slice_at m j (by omega), to_vec_eq, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (cut_range _ a b e (hx _ (List.getElem_mem _))) fun s ⟨s1, s2⟩ => ?_
    obtain ⟨w, ew, hw⟩ := push_eq o ⟨s⟩ (by omega)
    rw [← owned_at (by omega)] at s1
    rw [ew, bind_tc_ok, List.range_succ, List.map_append, ← h2]
    split <;> rename_i k
    · simp only [slice_at S j (by omega), index_eq ch j (by omega), (last_at hw lo).1, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (View.hide_spec _ _ _ _ _) fun u ⟨u1, u2⟩ => (spec_ok _).2 ⟨_, rfl, k.symm, ?_, ?_⟩ <;> dsimp only <;> rw [(last_at hw lo).2]
      · exact List.forall_mem_append.2 ⟨h1, List.forall_mem_singleton.2 (u2.trans s2)⟩
      · rw [List.map_singleton, ← s1, nats_at (by omega), bang (l := digests ch) (by simp [digests]; omega)]
        simpa [owned, digests, alloc.vec.Vec.val] using u1
    · refine (spec_ok _).2 ⟨_, rfl, (Bool.eq_false_iff.2 k).symm, ?_, ?_⟩ <;> dsimp only <;> rw [hw]
      · exact List.forall_mem_append.2 ⟨h1, List.forall_mem_singleton.2 s2⟩
      · rw [List.map_singleton, ← s1]; simp [owned, alloc.vec.Vec.val]
  · rintro it it' ⟨o, _⟩ e' h
    simp only [Coordinator.body_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit W in
theorem points_loop (d : Digest) (i : Usize) (S : Slice Usize) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (cut : Usize) (k : alloc.vec.Vec U8) (n : Usize)
    (hn : n.val ≤ x.val.length) (hS : S.val.length = x.val.length) (hk : 32 * x.val.length ≤ k.val.length) (hx : ∀ y ∈ x.val, cut.val ≤ y.val.length) :
    Coordinator.body_loop1 ⟨0#usize, n⟩ d i S x (alloc.vec.Vec.new _) cut k ⦃ r => owned r.val = ((owned x.val).mapIdx fun j y =>
      locked (bytes d.val) i.val (nats S.val)[j]! (cutAt (bytes k.val) (32 * j) 32) (y.drop cut.val)).take n.val ⦄ := by
  have := x.property
  rw [mapIdx_range, ← List.map_take, List.take_range, owned_length, min_eq_left hn]
  unfold Coordinator.body_loop1
  refine push_loop sent _ _ _ _ ?_ fun it it' o e => by simp [Coordinator.body_loop1.body, e]
  intro j it it' o hj e lo _
  have lo : o.val.length = j.val := by simpa using lo
  simp only [Coordinator.body_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq x j (by omega), to_vec_eq, lift, alloc.vec.Vec.deref_mut,
    slice_at S j (by omega)]
  refine spec_bind (cut_from _ cut (hx _ (List.getElem_mem _))) fun s hs => ?_
  obtain ⟨w, ew, hw⟩ := push_eq o ⟨s⟩ (by omega)
  rw [ew, bind_tc_ok]
  refine key_at k j (by omega) _ _ fun u hu _ => ?_
  simp only [(last_at hw lo).1, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (View.lock_spec _ _ _ _ _) fun z ⟨hz, _⟩ => (spec_ok _).2 ⟨_, _, rfl, (last_at hw lo).2 _, ?_⟩
  rw [nats_at (by omega), owned_at (by omega), ← hu, ← bytes_drop, ← hs]; exact hz
omit W in
theorem chains_loop (w : U64) (ch : alloc.vec.Vec Digest) (t n : Usize) (k : alloc.vec.Vec U8) (hn : n.val = ch.val.length) (hk : 32 * (t.val + n.val) ≤ k.val.length) :
    Coordinator.body_loop2 ⟨0#usize, n⟩ w ch t k ⦃ r => digests r = (digests ch).mapIdx fun j x => chainNext x (cutAt (bytes k.val) (32 * (t.val + j)) 32) ⦄ := by
  have := k.property
  unfold Coordinator.body_loop2
  refine index_loop _ (fun i (o : alloc.vec.Vec Digest) => digests o = (digests ch).mapIdx fun j x =>
    if j < i then chainNext x (cutAt (bytes k.val) (32 * (t.val + j)) 32) else x) _ _ _ _ (by simp) (by simp [mapIdx_same]) ?_ ?_
  · intro j it it' o hj e h
    have lo : o.val.length = ch.val.length := by simpa [digests] using congrArg List.length h
    have old : bytes (o.val[j.val]'(by omega)).val = bytes (ch.val[j.val]'(by omega)).val := by
      simpa [digests] using List.getElem_of_eq h (i := j.val) (by simp [digests]; omega)
    simp only [Coordinator.body_loop2.body, e, bind_tc_ok, uncurry_apply_pair, Calls.rule.holds_eq, lift, index_eq o j (by omega), lend_eq o j (by omega)]
    refine spec_bind (Usize.add_spec (by omega)) fun a ha => spec_bind (Usize.mul_spec (by simp; omega)) fun b hb => ?_
    have hb : b.val = 32 * (t.val + j.val) := ha ▸ hb
    refine spec_bind (cut_from k b (by omega)) fun s hs => spec_bind Calls.rule.NEXT_KEY_spec fun _ _ => ?_
    have ls : 32 ≤ s.val.length := by rw [hs, List.length_drop]; omega
    refine spec_bind (Usize.mul_spec (by simp; scalar_tac)) fun l hl => ?_
    have hl : l.val = 32 := by simpa [flag_val] using hl
    step as ⟨u, hu, _⟩
    refine spec_bind (View.next_spec _ _) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ez : bytes z.val = chainNext (bytes (ch.val[j.val]'(by omega)).val) (cutAt (bytes k.val) (32 * (t.val + j.val)) 32) := by
      rw [hz, old, hu, hs, hl, hb, List.slice, bytes_take, bytes_drop, bytes_drop]; rfl
    rw [digests, alloc.vec.Vec.set_val_eq, List.map_set, ← digests, h, ez]
    refine List.ext_getElem (by simp) fun i a _ => ?_
    simp only [List.getElem_set, List.getElem_mapIdx]
    by_cases u : j.val = i
    · subst u; simp [digests]
    · rw [if_neg u]; exact if_congr (by omega) rfl rfl
  · intro it it' o e h
    simp only [Coordinator.body_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.trans (mapIdx_congr fun j hj x => if_pos (by simpa [digests, hn] using hj))⟩
omit W in
theorem response_take (p : Profile) (S : List ℕ) (l : List Bytes) (e : List ℕ) {n : ℕ} (h : deg p.terms + 1 ≤ n) :
    response p S (l.take n) e = response p S l e := by simp only [response, List.take_take, min_eq_left h]
omit W in
theorem on_at {k : Profile} (g : Group) (e : g.profile = k) (r : coordinator.Run) (fit : ∀ x ∈ (live r).positions, FitKept k x.2.1) {i : ℕ}
    (h : i < r.positions.val.length) : Board.onAt g (live r) i = onSlots k r.positions.val[i].2.1.slots.val ∧ FitKept k (held r.positions.val[i].2.1) := by
  have := fit _ (List.getElem_mem (live_length r ▸ h))
  rw [position_at r h] at this
  exact ⟨by rw [Board.onAt, List.getElem?_eq_getElem (live_length r ▸ h), position_at r h, e]; rfl, this⟩
/-- What a body leaves of the list and of the counts. -/
def Opened (c c' : Coordinator) (r r' : coordinator.Run) : Prop := c' = { c with counts := c'.counts } ∧
  r' = { r with opened := r'.opened, chains := r'.chains } ∧ r'.opened.val = r.opened.val + 1 ∧ r'.chains.val.length = r.chains.val.length ∧
  c'.counts.tested.val = c.counts.tested.val + 1 ∧ c'.counts.passed.val ≤ c.counts.passed.val + 1
def passed (o : Option (Option (alloc.vec.Vec U8) × Option (alloc.vec.Vec U8))) : Option (Option Bytes × Option Bytes) :=
  o.map fun x => (x.1.map sent, x.2.map sent)
theorem body_spec (h : FitDesk c) (r : coordinator.Run) (fit : ∀ x ∈ (live r).positions, FitKept c.group.profile x.2.1)
    (picks : r.picks.val.length = r.positions.val.length ∧ ∀ y ∈ (live r).picks, y.Fit) (lc : r.chains.val.length = c.group.profile.t.val)
    (lo : r.opened.val < r.positions.val.length) (S : Slice Usize) (hS : Rising c.group.profile.terms.n.val (nats S.val))
    (lS : S.val.length = c.group.profile.t.val) (μ : Digest) (m : Messages) (lm : m.val.length = c.group.profile.t.val) (a b : Usize)
    (e : b.val = a.val + bodyBytes (Board.onAt c.group (live r) r.opened.val)) (hx : ∀ x ∈ m.val, b.val ≤ x.val.length)
    (room : c.counts.tested.val + 1 < 2 ^ 64 ∧ c.counts.passed.val + 1 < 2 ^ 64) :
    Coordinator.body c r (S, μ) m (a, b) ⦃ o c' r' => Opened c c' r r' ∧ (∀ x ∈ o, ∀ k ∈ x.1, 32 * c.group.profile.t.val ≤ k.val.length) ∧
      (passed o, live r', board c') = (board c).opens c.group (nats S.val) (bytes μ.val) (live r) (owned m.val) a.val ⦄ := by
  have big := usize_big
  have := r.positions.property
  obtain ⟨on, kept⟩ := on_at c.group rfl r fit lo
  have hp := (h.listed.part_onSlots kept.2.2.1 kept.2.2.2).seated h.listed
  have hS' := Sums.below_n (onSlots_n h.listed kept.2.2.1 kept.2.2.2 ▸ hS)
  have hd := (hp.signers h.fixed.2.1).1
  have sz := hp.sizes
  simp only [Coordinator.body, unpair, index_eq _ _ lo, bind_tc_ok, lift]
  refine spec_bind (Calls.Profile.on_spec _ _ h.listed kept.2.2.1 kept.2.2.2) ?_
  rintro p ⟨ep, -⟩
  rw [show onSlots c.group.profile (held r.positions.val[r.opened.val].2.1).slots = p from ep.symm] at hp hS' hd sz
  have et : p.t = c.group.profile.t := by rw [ep]; rfl
  rw [← ep] at on
  rw [← et] at lc lS lm ⊢
  rw [on] at e
  have flag := flag_val p.chain
  have := Bool.toNat_le p.chain
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  have : i1.val * i3.val ≤ 3200 * 2 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨cut, hcut⟩
  have hcut : cut.val = termsBytes p := by rw [hcut, h1, h3, flag, termsBytes]
  have wide : 32 * p.t.val ≤ cut.val ∧ (p.chain = true → cut.val = 64 * p.t.val) := by
    rw [hcut, termsBytes]; cases p.chain <;> simp; omega
  refine spec_bind (parts_loop r.d r.chains r.opened a b m S p.t p.chain (by omega) lm lS lc e hx _ (by simp)) ?_
  rintro ⟨x, _⟩ ⟨rfl, x1, x2⟩
  have lx : x.val.length = p.t.val := by simpa [lm] using congrArg List.length x2
  have long : ∀ y ∈ x.val, cut.val ≤ y.val.length := fun y hy => by rw [x1 y hy, hcut, bodyBytes]; omega
  refine spec_bind (Sums.xor_spec _ _ cut (by simpa using long)) fun k ⟨hk, lk⟩ => ?_
  rw [deref_val, hcut] at hk
  refine spec_bind (Pₘ := fun n => n.val = if p.chain then p.t.val else deg p.terms + 1) ?_ fun n hn => ?_
  · split
    · exact (spec_ok _).2 rfl
    · exact spec_bind (LargeEngine.Calls.Terms.degree_spec _ hp.valid) fun d hd' => spec_mono (Usize.add_spec (by simp; omega)) fun _ u => hd' ▸ u
  have ln : deg p.terms + 1 ≤ n.val ∧ n.val ≤ p.t.val := by split at hn <;> omega
  refine spec_bind (points_loop r.d r.opened S x cut k n (by omega) (by omega) (by omega) long) fun y hy => ?_
  have ly : y.val.length = n.val := by have := congrArg List.length hy; simp at this; omega
  step as ⟨o, ho⟩
  refine spec_bind (add64 _ _ room.1) fun tested ht => ?_
  refine spec_bind (Sums.response_spec p S _ _ hp hS' (by omega) (by simp; omega) (by rw [deref_val]; exact (sized_w kept).2)) fun z hz => ?_
  rw [deref_val, deref_val, hy, response_take _ _ _ _ ln.1] at hz
  simp only [Board.opens, show (live r).opened = r.opened.val from rfl, on, List.getElem?_eq_getElem (live_length r ▸ lo), position_at r lo,
    Option.map_some, Option.getD_some, show (live r).d = bytes r.d.val from rfl, show (live r).chains = digests r.chains from rfl, ← x2]
  rw [show xorAt (owned x.val) 0 (termsBytes p) = bytes k.val from hk.symm, ← hcut]
  generalize hP : (owned x.val).mapIdx _ = P at hy hz ⊢
  have lP : P.length = p.t.val := by rw [← hP]; simpa using lx
  generalize hZ : response p (nats S.val) P _ = Z at hz
  rw [show response p (nats S.val) P (held r.positions.val[r.opened.val].2.1).e = Z from hZ]
  cases hz with
  | none =>
    dsimp only
    rw [← bind_assoc]
    refine spec_bind (Pₘ := fun v => digests v = if p.chain then (digests r.chains).mapIdx
      (fun j x => chainNext x (cutAt (bytes k.val) (32 * (p.t.val + j)) 32)) else digests r.chains) ?_ fun v hv => ?_
    · split <;> rename_i u <;> rw [bind_tc_ok]
      · exact chains_loop _ _ _ _ k lc.symm (by have := wide.2 u; omega)
      · unfold Coordinator.body_loop2
        exact state_loop _ (fun _ v => digests v = digests r.chains) _ _ rfl nofun fun it it' x e => by simp [Coordinator.body_loop2.body, e]
    have lv : v.val.length = r.chains.val.length := by
      have := congrArg List.length hv
      split at this <;> simpa [digests] using this
    refine (spec_ok _).2 ⟨⟨rfl, rfl, ho, lv, ht, Nat.le_succ _⟩, nofun, ?_⟩
    simp only [live, board, hv, ho, ht]; rfl
  | some hz =>
    rename_i u Z
    refine spec_bind (add64 _ _ room.2) fun pass hpass => ?_
    refine spec_bind (Pₘ := fun o => o.map sent = (if p.chain ∧ OnDegree p (nats S.val) P then some (bytes k.val) else none) ∧ ∀ x ∈ o, x = k) ?_
      fun keys ⟨k1, k2⟩ => ?_
    · split <;> rename_i u
      · rw [if_pos u] at hn
        rw [hn, List.take_of_length_le lP.le] at hy
        rw [show ({ p with chain := true } : Profile) = p by rw [← u]]
        refine spec_bind (Sums.fit_spec p S _ hp hS' lS hd (by simp; omega)) fun g hg => ?_
        rw [deref_val, hy] at hg
        split <;> rename_i w
        · simp [u, hg.1 w]
        · simp [mt hg.2 w]
      · simp [u]
    have lp : r.opened.val < r.picks.val.length := by omega
    have ep : (live r).picks[r.opened.val]? = some (taken r.picks.val[r.opened.val]) := by simp [live, lp]
    rw [Frazil.Shelf.index_eq' _ _ lp, bind_tc_ok]
    refine spec_bind (finish_spec (c := { c with counts := { c.counts with tested := tested, passed := pass } }) h.fixed.2.2.2.1 h.fixed.2.2.2.2 μ _
      (picks.2 _ (List.mem_of_getElem? ep)) _ Z (by rw [deref_val]; exact hz)) fun sig hsig => ?_
    refine (spec_ok _).2 ⟨⟨rfl, rfl, ho, rfl, ht, hpass.le⟩, ?_, ?_⟩
    · rintro _ ⟨⟩ x hx
      rw [k2 x hx]; omega
    · rw [ep]
      simp only [passed, Option.map_some, k1, hsig, live, board, ho, ht, hpass]; rfl

end Refine.FrazilLarge.Desk
