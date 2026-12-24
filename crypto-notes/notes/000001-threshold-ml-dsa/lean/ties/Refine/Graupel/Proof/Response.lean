import Refine.Graupel.Proof.Value
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Shares
import Refine.Graupel.Proof.Sampler
import Refine.Graupel.Proof.Pick
/-! # The shares of the lock and of z for one attempt -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
variable (C : Setting)

namespace Respond
theorem vals_congr {n m k : ℕ} {u v : Fin n → ZMod m} (h : ∀ i : Fin n, i.val < k → u i = v i) :
    (vals u).take k = (vals v).take k := by
  refine List.ext_getElem (by simp only [vals, List.length_take, List.length_ofFn]) fun i h1 h2 => ?_
  simp only [vals, List.getElem_take, List.getElem_ofFn]
  rw [h _ (lt_of_lt_of_le h1 (List.length_take_le ..))]
theorem vals_lt {n m : ℕ} [NeZero m] (v : Fin n → ZMod m) : ∀ x ∈ vals v, x < m := fun x hx => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact ZMod.val_lt _
theorem take_all {n m : ℕ} (v : Fin n → ZMod m) : (vals v).take n = vals v :=
  List.take_of_length_le (by rw [vals, List.length_ofFn])
theorem bytes_spec : sampler.BYTES ⦃ x => x.val = 320 ⦄ := by unfold sampler.BYTES sampler.DRAWS; step*

theorem add_nonce_spec (z y : Slice U64) (u : ResponseShare) (w : Vec 5 Fq) (hz : nats z.val = vals u) (hy : nats y.val = vals w) :
    party.add_nonce z y ⦃ r => nats r.val = vals (u + fun i => ((2 ^ 8 * (w i).val : ℕ) : ZMod (2 ^ 8 * q))) ⦄ := by
  have := usize_big
  obtain ⟨l1, g1⟩ := nats_take_get (hy.trans (take_all w).symm) le_rfl
  have l2 := (nats_take_get (hz.trans (take_all u).symm) le_rfl).1
  have hq : q = 8380417 := rfl
  unfold party.add_nonce
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have loop : party.add_nonce_loop ⟨0#usize, y.len⟩ y ⟨alloc.vec.Vec.with_capacity U64 y.len⟩ ⦃ r =>
      nats r.val.val = (vals fun i => ((2 ^ 8 * (w i).val : ℕ) : ZMod (2 ^ 8 * q))).take (5 * 256) ⦄ := by
    unfold party.add_nonce_loop
    refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U64)) => r.val.val.length = k ∧
      ∀ i < k, r.val.val[i]!.val = 2 ^ 8 * y.val[i]!.val) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro k it it' r hk en ⟨h1, h2⟩
      have hk' : k.val < 5 * 256 := by scalar_tac
      have e := g1 _ hk'
      have lt : y.val[k.val]!.val < q := e ▸ ZMod.val_lt _
      unfold party.add_nonce_loop.body session.GUARD
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨i, hi⟩
      rw [getElem!_pos y.val _ (by omega), ← hi] at lt
      step as ⟨i1, hi1⟩
      step as ⟨v, hv⟩
      have e1 : i1.val = 2 ^ 8 * i.val := by rw [hi1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega), mul_comm]
      refine ⟨_, rfl, by simp [hv, h1], fun j hj => ?_⟩
      simp only [hv]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | rfl
      · rw [← h2 j a]; simp_lists
      · rw [getElem!_pos y.val _ (by omega), ← hi, ← e1]; simp_lists
    · rintro it it' r en ⟨h1, h2⟩
      unfold party.add_nonce_loop.body
      simp only [en, bind_tc_ok]
      step*
      refine ⟨_, rfl, nats_take_ext le_rfl (by scalar_tac) fun i hi => ?_⟩
      have lt : (w ⟨i, hi⟩).val < q := ZMod.val_lt _
      rw [h2 i (by scalar_tac), g1 i hi, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  step with loop as ⟨r, hr⟩
  step with Coord.z_share_spec as ⟨m, hm⟩
  rw [← vec_deref_val r.val] at hr
  have hz' := hz.trans (take_all u).symm
  refine spec_mono (add_all_spec z r.val.deref m (hm ▸ fit_padModulus .response)
    (l2.trans (nats_take_get hr le_rfl).1.symm) (hm ▸ lt_of_nats hz' (vals_lt _)) (hm ▸ lt_of_nats hr (vals_lt _))) fun x hx => ?_
  rw [hx, hz', hr, hm, zipWith_add_vals, take_all]

section
variable (t : Task) (rid view : Digest) (a : Attempt) (k : Kept C.E × Pick) (v' : Fin P4)
/-- The five products with the lock secrets. -/
def products (j : Fin 5) : Ciphertext := C.p.table.timesLockSecret j (if j = 4 then
  C.E.ctReject C.p.table k.1.block a.position (rangeOf v') else minusValue (C.E.ctValue C.p.table k.1.block a.position k.2.2) v')
/-- The context of the lock, its noise and the unlock string. -/
def lockContext : Context := ⟨view, a, C.F.hash (.lock
  (C.F.hash (.ciphertext (C.E.ctValue C.p.table k.1.block a.position k.2.2))) fun j => C.F.hash (.half (products C a k v' j).2))⟩
def unlock : Key := C.F.prf (C.p.keys C.p.id) (.coins C.p.id k.1.string .unlock (lockContext C view a k v'))
def lockOf : LockShare := fun π =>
  smudge C.E .lock (2 ^ 11) (lockValues C.p t.signers (fun j => C.O (.lockMatrix rid a k.2.1 (lockTag j v')))
    (products C a k v') π)
    (C.F.prf (C.p.keys C.p.id) (.coins C.p.id k.1.string .lockNoise (lockContext C view a k v')) π) +
  encodeString t.signers C.p.id (unlock C view a k v') π + C.pad t.signers .lock (lockContext C view a k v') π
def zOf : ResponseShare := fun i =>
  let x : Context := ⟨view, a, C.F.hash (.ciphertext (C.p.table.ctResponse k.2.2))⟩
  (2 ^ 8 * (k.1.y i).val : ℕ) + smudge C.E .flood (2 ^ 8 * q)
    (coefficients (phaseShare C.p t.signers (C.p.table.ctResponse k.2.2)) (i.castLE (by decide)))
    (C.F.prf (C.p.keys C.p.id) (.coins C.p.id k.1.string .responseNoise x) i) +
  C.O (.zMask rid a C.p.id (unlock C view a k v')) i + C.pad t.signers .response x i
theorem value_shareResponse : value (answers C.O C.F C.p.keys) 0 (shareResponse C.p t.signers rid view a (k, v')) =
    (fun π => if π.val < lockPlaces #t.signers then lockOf C t rid view a k v' π else 0, zOf C t rid view a k v') := by
  obtain ⟨kept, ctilde, c⟩ := k
  simp only [shareResponse, Evaluator.lockInput, C.law.alike.switch, C.law.alike.value, C.law.alike.reject, value_bind, value_pure, value_hash, value_each]
  rfl
end

variable {C} {b : party.Batch C.Eng C.Blk C.Att} {t : Task} {string : Seed} {a : Attempt} {k : Kept C.E × Pick}
  {live : party.Live} (view : Str 64#usize) (key : Slice U8) (out : alloc.vec.Vec U8)
theorem lock_products_spec (v : U64) (v' : Fin P4) (ho : C.HoldsOwn b.own.val string a k.1) (hl : C.HoldsLive live a k)
    (hv : v.val = v'.val) : party.Batch.lock_products C.I b C.table live v ⦃ y =>
      ∀ j : Fin 5, ∀ c ∈ y.val[j.val]?, HoldsHalves b.signer.share.first c (products C a k v' j) ⦄ := by
  obtain ⟨o, ho1, -, -, ho2, rfl⟩ := ho
  obtain ⟨n1, -, -, -, st, -⟩ := hl
  obtain ⟨lt, eo⟩ := List.getElem?_eq_some_iff.1 ho1
  have first : sharing.Weighted.impl.first b.signer.share ⦃ f => f = b.signer.share.first ⦄ := by
    simp [sharing.Weighted.impl.first]
  unfold party.Batch.lock_products
  step with difference_spec C _ v _ v' st hv as ⟨delta, hd⟩
  step as ⟨o', ho'⟩
  obtain rfl : o' = o := by rw [ho', ← eo]; congr 1
  step with refused_cells_spec v v' hv as ⟨cells, hc⟩
  step with C.law.reject_bit _ _ _ cells _ ho2 hc as ⟨reject, hr⟩
  step as ⟨f, hf⟩
  subst hf
  exact C.law.lock_products delta reject _ _ b.signer.share.first hd hr
theorem lock_share_spec (v : U64) (v' : Fin P4) (y : Array graupel_fhe.opening.Ciphertext 5#usize) (source : Str 64#usize)
    (hs : C.HoldsSigner b.signer t string) (hstr : k.1.string = string) (hl : C.HoldsLive live a k) (hv : v.val = v'.val)
    (hp : ∀ j : Fin 5, ∀ c ∈ y.val[j.val]?, HoldsHalves b.signer.share.first c (products C a k v' j))
    (src : dig source = (lockContext C (dig view) a k v').ciphertexts)
    (hk : Are key.val (unlock C (dig view) a k v')) (h : out.length ≤ 2 ^ 24) :
    @party.Batch.lock_share C.X _ _ _ C.I b C.table view live v y source key out ⦃ r => bytes r.val = bytes out.val ++
      pack (2 ^ 11) ((vals (lockOf C t (dig b.id) (dig view) a k v')).take (lockPlaces #t.signers)) ⦄ := by
  have := usize_big
  subst hstr
  obtain ⟨n1, c1, -, -, -, -⟩ := hl
  have hw : C.HoldsWeighted b.signer.share t.signers := ⟨hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩
  have hL := lockPlaces_le t.signers
  have at' : AtContext view live.number (some source) (lockContext C (dig view) a k v') := ⟨rfl, n1, src⟩
  unfold party.Batch.lock_share
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
  step with layout_of_spec b.signer.task.signers.len (by have := card_le t.signers; have := hs.1.length; scalar_tac) as ⟨lay, hlay⟩
  rw [show b.signer.task.signers.len.val = #t.signers from hs.1.length] at hlay
  have cnt := hlay.2.2
  step with Graupel.lock_share_spec C _ y ⟨b.id, live.number, live.pick.c_tilde, v⟩ lay.count t.signers _ a v' hw hp n1 hv
    (cnt ▸ hL) as ⟨lam, hlam⟩
  step with bytes_spec as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with coins_spec C b.signer (Array.make 4#usize [108#u8, 111#u8, 99#u8, 107#u8]).to_slice live.number view
    (some source) i2 t _ .lockNoise _ hs (by decide) at'
    (by rw [coinBytes_length, hi2, hi1]; show _ ≤ 320 * 16384; omega) as ⟨coins, hcoins⟩
  step with lock_noise_spec as ⟨n, hn⟩
  step with Coord.modulus_spec as ⟨i3, hi3⟩
  step with round_noisily_spec coins.val.deref n lam.val.deref i3 .lock _ (lockPlaces #t.signers) hL (by decide) hn hi3
    (by rw [Slice.length, vec_deref_val, hlam.1, cnt]) (by rw [vec_deref_val, hcoins, hi2, hi1, cnt]; rfl) as ⟨x, hx⟩
  rw [hi3] at hx
  step with add_key_spec lay b.signer.place key x.val.slice t.signers C.p.id _ _ hlay hs.2.1 hs.2.2.1 hk hx as ⟨s4, h4⟩
  step with Coord.modulus_spec as ⟨i4, hi4⟩
  have l4 : s4.length = lockPlaces #t.signers := (nats_take_get h4 hL).1
  step with pads_add_spec C b.signer.pads hash.label.PAD_LOCK view live.number (some source) s4 i4 t.signers .lock _ _
    hs.2.2.2.2.2.2.2.2.2.1 hs.2.1 (by unfold hash.label.PAD_LOCK; decide) at' hi4 (l4 ▸ h4) as ⟨s6, h6⟩
  step with Coord.modulus_spec as ⟨i5, hi5⟩
  rw [l4] at h6
  change nats (alloc.vec.Vec.val ⟨s6⟩) = (vals _).take _ at h6
  rw [← vec_deref_val] at h6
  refine spec_mono (write_spec out _ i5 (by omega) (hi5 ▸ lt_of_nats h6 (vals_lt _))
    (by have := (nats_take_get h6 hL).1; scalar_tac)) fun r hr => ?_
  rw [hr, h6, hi5]
  refine congrArg (fun l => _ ++ pack _ l) (vals_congr fun π hπ => ?_)
  have e := hlam.2 π (cnt ▸ hπ)
  beta_reduce at e
  rw [Fin.ofNat_val_eq_self, show fixed 48 live.pick.c_tilde.val = k.2.1 by rw [Rust.fixed, c1, fix_ofFn]] at e
  rw [lockOf, smudge, C.law.scaled .lock _ _ rfl, ← e, vec_deref_val]
  rfl

theorem z_share_spec {v' : Fin P4} (hs : C.HoldsSigner b.signer t string) (ho : C.HoldsOwn b.own.val string a k.1)
    (hl : C.HoldsLive live a k) (hk : Are key.val (unlock C (dig view) a k v')) (h : out.length ≤ 2 ^ 24) :
    @party.Batch.z_share C.X _ _ _ C.I b C.table view live key out ⦃ r => bytes r.val = bytes out.val ++
      pack (2 ^ 8 * q) (vals (zOf C t (dig b.id) (dig view) a k v')) ⦄ := by
  have := usize_big
  have hq : q = 8380417 := rfl
  obtain ⟨o, ho1, hy, -, -, rfl⟩ := ho
  obtain ⟨n1, -, c2, good, -, -⟩ := hl
  have hw : C.HoldsWeighted b.signer.share t.signers := ⟨hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨lt, eo⟩ := List.getElem?_eq_some_iff.1 ho1
  have get : ∀ i : Fin 256, live.pick.c.val[i.val]!.val = k.2.2 i := fun i => by
    have e := congrArg (·[i.val]?) c2
    have l : i.val < live.pick.c.val.length := by rw [live.pick.c.property]; exact i.2
    simp only [ints, List.getElem?_map, List.getElem?_ofFn, dif_pos i.2, List.getElem?_eq_getElem l] at e
    rw [getElem!_pos live.pick.c.val i.val l]; simpa using e
  have small : ∀ i, |k.2.2 i| < 2 ^ 62 := fun i => by
    obtain ⟨y, e⟩ := good.1
    have := sampleInBall_small y i
    rw [e]; omega
  unfold party.Batch.z_share
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
  step with Ring.times_x_spec C.ring live.pick.c C.table.signing_row _ _ get small C.signing as ⟨product, hp⟩
  change HoldsCiphertext product (C.p.table.ctResponse k.2.2) at hp
  step with phase_spec C _ product t.signers _ hw ⟨fun _ => hp.1, hp.2⟩ as ⟨z, hz⟩
  step with Coord.len_l_spec as ⟨i, hi⟩
  step with Ring.fractions_spec C.ring z.val.deref i _ (by omega) (by rw [vec_deref_val]; exact hz) as ⟨phase, hph⟩
  step with ciphertext_hash_spec C product _ hp as ⟨source, src⟩
  have at' : AtContext view live.number (some source) ⟨dig view, a, C.F.hash (.ciphertext (C.p.table.ctResponse k.2.2))⟩ :=
    ⟨rfl, n1, src⟩
  step with bytes_spec as ⟨i1, hi1⟩
  step with Coord.len_l_spec as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with coins_spec C b.signer (Array.make 1#usize [122#u8]).to_slice live.number view (some source) i3 t _ .responseNoise _ hs (by decide) at'
    (by rw [coinBytes_length]; show _ ≤ 320 * 1280; rw [hi3, hi1, hi2]) as ⟨coins, hcoins⟩
  step with flood_spec as ⟨n, hn⟩
  step with Coord.z_share_spec as ⟨i4, hi4⟩
  step with round_noisily_spec coins.val.deref n phase.val.deref i4 .flood _ (5 * 256) le_rfl (by decide) hn (.inr hi4)
    (by rw [Slice.length, vec_deref_val, hph.1, hi]) (by rw [vec_deref_val, hcoins, hi3, hi2, hi1]; rfl) as ⟨x, hx⟩
  rw [hi4, take_all] at hx
  step as ⟨o', ho'⟩
  obtain rfl : o' = o := by rw [ho', ← eo]; congr 1
  step with add_nonce_spec x.val.slice o'.y.val.deref _ _ hx (by rw [vec_deref_val]; exact hy) as ⟨s6, h6⟩
  step with Coord.z_share_spec as ⟨i5, hi5⟩
  rw [← take_all] at h6
  have l6 : s6.length = 5 * 256 := (nats_take_get h6 le_rfl).1
  step with pads_add_spec C b.signer.pads hash.label.PAD_Z view live.number (some source) s6 i5 t.signers .response _ _
    hs.2.2.2.2.2.2.2.2.2.1 hs.2.1 (by unfold hash.label.PAD_Z; decide) at' hi5 (by rw [l6]; exact h6) as ⟨s8, h8⟩
  rw [l6] at h8
  change nats s8.val = (vals _).take _ at h8
  step with z_mask_spec C b.id live.number b.signer.party key a _ _ n1 hs.2.2.2.1 hk as ⟨mask, hmask⟩
  rw [← vec_deref_val, ← take_all] at hmask
  step with Coord.z_share_spec as ⟨i6, hi6⟩
  step with add_all_spec s8 mask.val.deref i6 (hi6 ▸ fit_padModulus .response)
    ((nats_take_get h8 le_rfl).1.trans (nats_take_get hmask le_rfl).1.symm) (hi6 ▸ lt_of_nats h8 (vals_lt _))
    (hi6 ▸ lt_of_nats hmask (vals_lt _)) as ⟨s11, h11⟩
  rw [h8, hmask, hi6, zipWith_add_vals] at h11
  step with Coord.z_share_spec as ⟨i7, hi7⟩
  change nats (alloc.vec.Vec.val ⟨s11⟩) = _ at h11
  rw [← vec_deref_val] at h11
  refine spec_mono (write_spec out _ i7 (by omega) (hi7 ▸ lt_of_nats h11 (vals_lt _))
    (by have := (nats_take_get h11 le_rfl).1; scalar_tac)) fun r hr => ?_
  rw [hr, h11, hi7, take_all]
  refine congrArg (fun l => _ ++ pack _ (vals l)) (funext fun j => ?_)
  have e := hph.2 j (by have := j.2; omega)
  rw [coefficient, dif_pos (by have := j.2; omega)] at e
  simp only [zOf, smudge, C.law.scaled .flood _ _ (.inr rfl), Pi.add_apply, vec_deref_val, e]
  rw [add_right_comm, add_comm (Nat.cast _)]
  rfl
end Respond
end Refine.Graupel
