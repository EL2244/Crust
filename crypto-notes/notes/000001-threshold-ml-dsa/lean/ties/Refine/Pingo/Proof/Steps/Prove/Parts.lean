import Refine.Pingo.Proof.Steps.Frame
import Refine.Pingo.Proof.Steps.Prove.Small
import Refine.Pingo.Proof.Claim
/-! # The calls under Prove -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
namespace Pv
variable {Γ : Family}

theorem arc {T : Type} (A : Type) (x : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref A x = ok x.val := rfl
theorem swap_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.swap_remove A v i ⦃ x _ => x = v.val[i.val] ⦄ := by
  simp [alloc.vec.Vec.swap_remove, h]
theorem sure_fixed {α : Type} [Nonempty α] {p : Common.Prog Empty (fun _ => Unit) α} {a : α} (h : p = pure a) :
    sure (Common.fixed (fun _ => ()) p) = a := sure_pure (h ▸ rfl)
set_option maxRecDepth 20000 in
theorem half_spec (t : key.Turn) (x : Fin 128 → ℤ) (h : IntsAre t.shape.kappa.val (Relation.whole x)) :
    key.Turn.kappa_half t ⦃ r => IntsAre r.val x ⦄ := by
  unfold key.Turn.kappa_half
  have k := KAPPA_val
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, h1, h2⟩
  have l : s.val.length = 128 := by rw [hs]; simp
  step as ⟨s2, h3⟩
  have e : (back s2).val = s1.val := by
    rw [hb, h3]; simp only [Array.from_slice]; rw [dif_pos (by scalar_tac)]; simp
  unfold IntsAre at h ⊢
  rw [e, h1, k]
  refine List.ext_getElem (by simp [List.slice]) fun i h1 h2 => ?_
  have hi : i < 128 := by simpa using h2
  have := List.getElem_of_eq h (i := i) (by simp; omega)
  simp only [ints, List.getElem_map, List.getElem_ofFn, Relation.whole, hi, dif_pos] at this ⊢
  simpa [List.slice] using this
theorem radius_spec (l : glaze.latent.Latent) (h0 : 0 ≤ (l.rho.val + 2 ^ 99) / 2 ^ 100) (h1 : (l.rho.val + 2 ^ 99) / 2 ^ 100 ≤ 2 ^ 17) :
    latent.radius l ⦃ r => r.val = (l.rho.val + 2 ^ 99) / 2 ^ 100 ⦄ := by
  unfold latent.radius
  have a : latent.RHO_BITS.val = 112 := by simp [latent.RHO_BITS]
  have b : params.RADIUS_BITS.val = 12 := by simp [params.RADIUS_BITS]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  have v2 : i2.val = 2 ^ 99 := by
    rw [hi2, show i1.val = 99 by omega]; simp only [I128.size, I128.numBits]; decide
  step as ⟨i3, hi3⟩
  have v3 : i3.val = l.rho.val + 2 ^ 99 := by
    rw [hi3, core.num.I128.wrapping_add_val_eq, v2]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5, _⟩
  rw [v3, show i4.val = 100 by omega, Int.shiftRight_eq_div_pow] at hi5
  rw [IScalar.cast_val_eq, hi5]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)

/-- A loop that appends the bytes of each item of a short list. -/
theorem append_loop {α : Type} (hw : Words64) (l : List α) (g : α → Bytes) (hg : ∀ a, (g a).length ≤ 64)
    (body) (n : Usize) (out : alloc.vec.Vec U8) (hn : n.val = l.length) (hl : l.length < 2 ^ 32) (ho : out.length < 2 ^ 60)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec U8) (h : i.val < l.length), nextOf it = ok (some i, it') → v.length + 64 ≤ Usize.max →
      body (it, v) ⦃ r => ∃ v', r = .cont (it', v') ∧ bytes v'.val = bytes v.val ++ g l[i.val] ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done v)) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => bytes r.val = bytes out.val ++ l.flatMap g ⦄ := by
  have mx := hw.max
  refine index_loop body (fun k v => bytes v.val = bytes out.val ++ (l.take k).flatMap g ∧ v.length ≤ out.length + 64 * k) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨hv, lv⟩
    refine spec_mono (hs i it it' v (by omega) e (by omega)) ?_
    rintro _ ⟨v', rfl, h⟩
    refine ⟨v', rfl, by rw [h, hv, List.take_succ_eq_append_getElem (by omega), List.flatMap_append]; simp, ?_⟩
    have := congrArg List.length h
    have := hg l[i.val]
    simp only [bytes_length, List.length_append] at *
    scalar_tac
  · intro it it' v e ⟨hv, _⟩
    rw [hd it it' v e]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, hn, List.take_length]⟩

variable [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem widths_eq (a : Std.Array U8 311#usize) (h : nats a.val = sizes) :
    widths a.to_slice.val key.group.val.d.extra = entryWidths Γ ∧ Narrow a.to_slice.val key.group.val.d.extra := by
  have e : widths a.to_slice.val key.group.val.d.extra = entryWidths Γ := by rw [to_slice_val, widths, h, c.row.1.extra]; rfl
  refine ⟨e, fun n hn => ?_⟩
  rw [e] at hn
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
  have := sizes_small k hk
  have := c.row.bounds.extra
  omega
theorem widths_sum : (entryWidths Γ).sum ≤ 311 * 120 := by
  have := c.row.bounds.extra
  refine (List.sum_le_card_nsmul _ 120 fun n hn => ?_).trans (by simp [entryWidths, sizes_length])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
  have := sizes_small k hk
  omega

theorem write_spec {ℓ} (hl : IsLayout K ℓ) (salt) (p : Slice Digest) (m : Slice I128) (f : Std.Array field.Fe 19#usize) (y) (hp : p.length ≤ 32)
    (lm : m.length = 311) (fit : ∀ i < 311, Relation.Fits (entryWidths Γ)[i]! (ints m.val)[i]!) (hf : Holds f.val y) :
    session.write_proof key ℓ salt p m f ⦃ r => bytes r.val =
      bytes salt.val ++ (p.val.map dig).flatMap List.ofFn ++ putSigned (entryWidths Γ) (ints m.val) ++ y.flatMap putF ⦄ := by
  have hw := c.words
  have mx := hw.max
  have ws := widths_sum c
  unfold session.write_proof session.write_proof_loop0 session.write_proof_loop1
  simp only [arc, bind_tc_ok, lift]
  step with proof_len_spec hw c.row ℓ (hl.2 ▸ c.size) as ⟨i, _⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i) salt.to_slice (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨v1, h1⟩
  have l1 : v1.length = 32 := by simp [h1, alloc.vec.Vec.with_capacity]
  refine spec_bind (append_loop hw p.val (fun a => bytes a.val) (fun a => by simp) _ _ v1 (by simp) (by scalar_tac) (by omega) ?_ ?_) fun v2 h2 => ?_
  · intro i it it' v h e hl
    simp only [session.write_proof_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step with extend_spec v a.to_slice (by simp; scalar_tac) as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, ha]; simp⟩
  · intro it it' v e; simp [session.write_proof_loop0.body, e]
  have l2 : v2.length ≤ 32 + 64 * 32 := by
    have := congrArg List.length h2
    rw [bytes_length, List.length_append, bytes_length, List.length_flatMap] at this
    have s := List.sum_le_card_nsmul (p.val.map fun a => (bytes a.val).length) 64 (by simp)
    simp only [List.length_map, smul_eq_mul] at s
    scalar_tac
  step with sizes_eq as ⟨a, ha⟩
  obtain ⟨w1, w2⟩ := widths_eq c a ha
  step with pack_masked_spec hw m a.to_slice key.group.val.d.extra v2 (by simp) w2 (by simp [lm]) (by rw [w1]; simpa using fit) (by omega) as ⟨v3, h3⟩
  rw [w1] at h3
  have l3 : v3.length < 2 ^ 60 := by
    have := congrArg List.length h3
    simp only [bytes_length, List.length_append, putSigned_length] at this
    scalar_tac
  have f19 : params.FOLD.val = 19 := by simp [params.FOLD]
  refine spec_mono (append_loop hw f.val (fun a => putF (fe a)) (fun a => by simp [putF]) _ _ v3 (by simp [f19]) (by simp) l3 ?_ ?_) fun r hr => ?_
  · intro i it it' v h e hl
    simp only [session.write_proof_loop1.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step with encode_spec x (hf.1 _ (hx ▸ List.getElem_mem _)) as ⟨b, hb⟩
    step with extend_spec v b.to_slice (by simp; scalar_tac) as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, ← hx, ← hb]; simp⟩
  · intro it it' v e; simp [session.write_proof_loop1.body, e]
  · rw [hr, h3, h2, h1, ← hf.2, List.flatMap_map, List.flatMap_map]
    simp only [ofFn_dig]
    simp [alloc.vec.Vec.with_capacity]

theorem masked_all_spec (x : latent.Fixed) (hx : FixedIn x) (pid : Bytes) (b : ℕ) (early late) (nm : Bytes) (v : Slice I128) (y : Relation.Entry → ℤ)
    (he : KnownIs K "pingo/early" (input pid [b, K.party K.j]) (sizes.take 258) 0 early)
    (hl : KnownIs K "pingo/late" nm (sizes.drop 258) 19 late) (hv : ints v.val = order y) (small : ∀ e, |y (.inr e)| ≤ 2 ^ 120) :
    session.masked_all x early v late ⦃ r => ints r.val.val =
      order (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) fun e => y (.inr e) - e.centre +
        value (without K.j fun U => piece (K.ofSet "pingo/late" nm U) (sizes.drop 258) (e.index - 258))) ⦄ := by
  set G := order (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) fun e => y (.inr e) - e.centre +
        value (without K.j fun U => piece (K.ofSet "pingo/late" nm U) (sizes.drop 258) (e.index - 258))) with hG
  have lG : G.length = 311 := order_length _
  have side : ∀ e : Relation.Entry, (e.index < 258 ↔ e.isLeft) ∧ |e.centre| ≤ 2 ^ 31 := by decide +kernel
  have lv : v.val.length = 311 := by simpa [order_length] using congrArg List.length hv
  have l53 : (sizes.drop 258).length = 53 := by simp [sizes_length]
  have ll : late.ints.val.length = 53 := by
    have := congrArg List.length hl.1
    rwa [ints_length, List.length_map, List.length_range, l53] at this
  have big := @usize_big
  unfold session.masked_all session.masked_all_loop
  step with masked_leaf_spec c x hx pid b early he as ⟨m0, h0⟩
  step with sizes_eq as ⟨a, _⟩
  simp only [lift, bind_tc_ok]
  have lf := LEAF_val
  refine index_loop _ (fun k (w : zeroize.Zeroizing (alloc.vec.Vec I128)) => 258 ≤ k ∧ ints w.val.val = G.take k) _ _ _ _ (by simp [lf]) ⟨lf.ge, ?_⟩ ?_ ?_
  · rw [h0, lf]
    refine List.ext_getElem (by simp [order_length, lG]) fun i h1 h2 => ?_
    have hi : i < 258 := by simpa [lG] using h2
    obtain ⟨e, rfl⟩ := index_onto i (by omega)
    rw [List.getElem_take, List.getElem_take, ← getElem!_pos, ← getElem!_pos, hG, order_get, order_get]
    rcases e with e | e
    · rfl
    · exact absurd ((side _).1.1 hi) (by simp)
  · intro i it it' w hi e ⟨h1, hw⟩
    have hi : i.val < 311 := by simpa using hi
    have wl : w.val.val.length = i.val := by simpa [lG, hi.le] using congrArg List.length hw
    obtain ⟨en, hen⟩ := index_onto i.val hi
    rcases en with en | en
    · exact absurd ((side (.inl en)).1.2 rfl) (by omega)
    simp only [session.masked_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨p, hp⟩
    have ep : p.val = y (.inr en) := by rw [← order_get y, ← hv, hen, ints_get _ _ (by omega), hp]
    step with tabled.2.1 (.inr en) i hen.symm as ⟨q, hq⟩
    have := abs_le.1 (small en)
    have := abs_le.1 (side (.inr en)).2
    step as ⟨t, ht⟩
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    have eu := List.getElem_of_eq hl.1 (i := j.val) (by rw [ints_length]; omega)
    simp only [ints, List.getElem_map, List.getElem_range] at eu
    have := abs_lt.1 (mask_small c "pingo/late" nm (sizes.drop 258) (fun k h => sizes_small k (List.mem_of_mem_drop h)) j.val (by omega))
    rw [← eu, ← hu] at this
    step as ⟨t1, ht1⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have g : G[i.val]'(by omega) = t1.val := by
      have ej : j.val = en.index - 258 := by
        have : en.index = i.val := hen
        omega
      rw [← getElem!_pos G i.val (by omega), ← hen, hG, order_get, ht1, ht, ep, hq, hu, eu, ej]
      simp only [Sum.elim_inr, Relation.Entry.centre]
    rw [List.take_succ_eq_append_getElem (by omega), ← hw, g, hv1]
    simp [ints]
  · intro it it' w e ⟨_, hw⟩
    simp only [session.masked_all_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hw, List.take_of_length_le (by simp [lG])]⟩

/-- The frame of a step of a block, with the coins. -/
theorem frame {p : session.Pool} {pool ready x tr m} (hk : p.key.val = key) (hl : IsLayout K p.layout)
    (hs : StageIs K O live (.Ready pool ready) (.ready x tr m)) (req : Slice U8) (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × session.Block) Abort × session.Rooted × wire.Reader → Result (core.result.Result (alloc.vec.Vec U8) Abort × session.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q ready }))
    (used : ∀ b s, (f x tr m b .used s).run = some (.error .Refused))
    (go : ∀ (b : Usize) u q r s, b.val < K.blocks → Left r s → BlockIs K O x.pid tr b.val u x.blocks[b.val]! → bytes q.pid.val = x.pid →
      q.blocks.length = K.blocks → nats q.coins.masked.val = x.coins → x.coins.length = K.blocks * K.size →
      Runs (k (.Ok (b, u), q, r)) (f x tr m b.val x.blocks[b.val]! s).run (Left' K O p q ready x tr b.val)) :
    Runs (wire.Reader.new req >>= fun r => session.take pool r >>= k) (blocking f (bytes req.val) (.ready x tr m))
      (Gave (Stands K O live key)) := by
  obtain ⟨hr, ht, hm⟩ := hs
  have nb : x.blocks.length = K.blocks := hr.2.2.2.2.2.1
  refine Runs.step (spec_mono (reader_new_spec req) fun r ⟨_, h0⟩ => Runs.step (spec_mono (take_block c hr h0) ?_))
  rintro ⟨y, q, r'⟩ ⟨-, h⟩
  simp only [blocking, nb]
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  obtain ⟨b, u, rfl, hb, l, hu, hq, e1, -, e3, ha⟩ := h
  rw [← hb] at h2 ⊢
  have lst : ∀ w y, Listing K { q with blocks := w } { x with blocks := y } ready.roots m := fun w y =>
    ⟨hm.1, hm.2.1, fun a => ⟨by have := (hm.2.2 a).1; unfold KappaIs at this ⊢; dsimp only; rw [e3]; exact this, (hm.2.2 a).2⟩⟩
  have run := go b u q r' _ (by omega) l hu (e1 ▸ hr.1) hq.2.2.2.2.1 hq.2.2.1 hq.2.2.2.1
  by_cases hx : x.blocks[b.val]! = .used
  · rw [hx, used] at run ⊢
    exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  rcases hy : (f x tr m b.val x.blocks[b.val]! ((bytes req.val).drop 2)).run with _ | (e | v) <;> rw [hy] at run
  · exact run
  · exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  · refine spec_mono run ?_
    rintro _ ⟨out, u', w, rfl, e, hw, hu'⟩
    exact ⟨e, hk, hl, hq.put (by omega) u' _ hu' (.inr (ha hx)) w hw, ht, lst w _⟩
end Pv

end Refine.Pingo
