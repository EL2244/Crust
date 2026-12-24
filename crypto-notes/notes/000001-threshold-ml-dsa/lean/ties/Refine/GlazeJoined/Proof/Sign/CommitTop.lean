import Refine.GlazeJoined.Proof.Sign.Commit
/-! # Commit, as a whole -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key}
theorem pad_small (H ctx seed k n) : (cellPad H ctx seed k n).length = n ∧ ∀ x ∈ cellPad H ctx seed k n, x < 2 ^ 11 :=
  ⟨by simp [cellPad], fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (by norm_num)⟩
theorem commit_pads (w64 : Words64) (per n : Usize) (bits : U32) (hb : bits.val = 11) (mask : U16) (hm : mask.val = 2 ^ 11 - 1)
    (ctx : Std.Array U8 70#usize) (seed : zeroize.Zeroizing (Vec U8)) (hs : seed.val.val.length ≤ 64) (cells) (xs : List (Drawn × List ℕ))
    (hn : n.val ≤ 2048 ∧ 256 ∣ n.val ∧ per.val ≤ 306) (hx : Glaze.cellsOf cells.val.val = xs.flatMap (·.2) ∧ xs.length = per.val ∧
      ∀ x ∈ xs, x.2.length = n.val ∧ ∀ c ∈ x.2, c < 2 ^ 11) (out : Vec U8) (ho : out.val.length = 64) :
    sign.Pool.commit_loop1 ⟨0#usize, per⟩ bits ctx seed cells out n mask ⦃ r => text r = text out ++ xs.zipIdx.flatMap fun (x, k) =>
      Glaze.pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11) x.2 (cellPad cshake (bytes ctx.val) (text seed.val) k n.val)) ⦄ := by
  have w := w64.max
  obtain ⟨h1, h2, h3⟩ := hx
  have lc := congrArg List.length h1
  rw [cellsOf_length, flat_length _ _ _ fun y hy => (h3 y hy).1, h2] at lc
  unfold sign.Pool.commit_loop1
  refine index_loop _ (fun k r => text r = text out ++ (xs.zipIdx.take k).flatMap (fun (x, k) => Glaze.pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11)
    x.2 (cellPad cshake (bytes ctx.val) (text seed.val) k n.val))) ∧ r.val.length ≤ 64 + k * 4096) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · rintro k it it' r hk nx ⟨i1, i2⟩
    simp only [sign.Pool.commit_loop1.body, nx, bind_tc_ok, zd, zn, lift]
    refine spec_bind (cell_pad_spec w64 _ _ (by simp; omega) k n (by omega) bits hb) fun pad ep => ?_
    simp only [to_slice_val, deref_val] at ep
    obtain ⟨q1, q2⟩ := pad_small cshake (bytes ctx.val) (bytes seed.val.val) k.val n.val
    rw [← ep] at q1 q2
    have hk' : k.val < xs.length := by omega
    refine spec_bind (padded_cells w cells n mask hm k ⟨pad⟩ xs[k.val].2 ⟨hn.1, hn.2.1, by omega, lc ▸ Nat.mul_le_mul_right _ hk⟩
      ⟨(h3 _ (List.getElem_mem _)).1, (h3 _ (List.getElem_mem _)).2, fun x hx => h1 ▸ flat_at _ _ _ (fun y hy => (h3 y hy).1) _ _ hk' hx⟩
      ⟨by simpa using q1, fun x hx => q2 _ (List.mem_map_of_mem hx)⟩) fun v ev => ?_
    have lv : v.val.length ≤ n.val := by
      have := congrArg List.length ev
      rw [nats_length, List.length_zipWith, (h3 _ (List.getElem_mem _)).1] at this; omega
    refine spec_bind (pack_bits_spec w64 v.deref bits (by omega) (fun x hx => ?_) r (by simp; omega)) fun r' ⟨e1, e2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have : x.val ∈ nats v.val := List.mem_map_of_mem (by simpa using hx)
      rw [ev, ← List.map_uncurry_zip_eq_zipWith] at this
      obtain ⟨y, -, e⟩ := List.mem_map.1 this
      rw [hb, ← e]; exact Nat.mod_lt _ (by norm_num)
    · rw [List.take_succ_eq_append_getElem (by simpa using hk'), List.flatMap_append, ← List.append_assoc, ← i1, e1, hb, deref_val, ev, ep]
      simp [text]
    · simp only [alloc.vec.Vec.length, Slice.length, deref_val, hb] at e2; omega
  · rintro it it' r nx ⟨i1, -⟩
    simp only [sign.Pool.commit_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [i1, List.take_of_length_le (by simp [h2])]⟩

/-- A step with fresh bytes begins with the test on them and the block. -/
theorem on_fresh {β δ : Type} {p : sign.Pool} {msg u : Slice U8} {a : Result β} {k : core.result.Result Usize sign.Abort → Result β} {t : Option δ}
    {Q : β → δ → Prop} (blank : (poolOf p).blockOn (bytes msg.val) (bytes u.val) = .error .bytes → Runs a t Q)
    (bad : ∀ e, (poolOf p).blockOn (bytes msg.val) (bytes u.val) = .error (abortOf e) → Runs (k (.Err e)) t Q)
    (good : ∀ b : Usize, (poolOf p).blockOn (bytes msg.val) (bytes u.val) = .ok b.val → b.val < p.state.val.length → Runs (k (.Ok b)) t Q) :
    Runs (keys.blank u >>= fun c => if c = true then a else p.block msg >>= k) t Q := by
  refine rb (blank_spec u) fun c hc => ?_
  split
  · rename_i h
    exact blank (by rw [Pool.blockOn, need_neg fun x => by simp [hc.2 x] at h]; rfl)
  · rename_i h
    have e : (poolOf p).blockOn (bytes msg.val) (bytes u.val) = (poolOf p).block (bytes msg.val) := by
      rw [Pool.blockOn, need_pos (hc.1 (by simpa using h))]; rfl
    exact on_block (fun x hx => bad x (e ▸ hx)) fun b hb => good b (e ▸ hb)
theorem ctx_spec (p : sign.Pool) (i b : Usize) (hb : b.val < 2 ^ 32) :
    toss.context p.ready.sid i (UScalar.cast .U32 b) ⦃ c => bytes c.val = (poolOf p).ctx i.val b.val ⦄ :=
  spec_mono (context_spec _ _ _) fun _ h => by rw [h, u32_cast b hb]; rfl

theorem commit_runs {p} (E : Env g A Φ K) (G : Good (setting g A Φ) K p) (msg u : Slice U8) (hm : msg.length < 2 ^ 32 ∧ u.length < 2 ^ 32) :
    Runs (p.commit g K msg u) ((poolOf p).commit cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val)) (Gave (setting g A Φ) K) := by
  have w := E.max
  have := HEAD_val
  have hs := E.secret
  obtain ⟨p1, p2⟩ := E.sizes.per
  obtain ⟨kp, kl⟩ := E.kl
  obtain ⟨l1, l2, -, l4⟩ := late_off E.made
  have hN := Glaze.N_val
  unfold sign.Pool.commit Pool.commit
  refine on_fresh (fun he => ?_) (fun e he => ?_) fun b he hb => ?_
  · simp only [he, lift_error, keep_throw]; exact refused G .Bytes
  · simp only [he, branch_err, residual, bind_tc_ok, lift_error, keep_throw]; exact refused G e
  simp only [he, branch_ok, bind_tc_ok, lift_ok]
  split
  · rw [need_neg (by simp; scalar_tac)]; exact refused G .Malformed
  rw [need_pos (by simp; scalar_tac), lift_ok, state_at p hb]
  refine rb (vec_at _ b hb) fun x ex => ?_
  rw [← ex]
  obtain ⟨b1, b2⟩ := G.lt hb
  cases x with
  | Fresh =>
    simp only [bind_tc_ok, if_true, phaseOf, gd, kd, lift, zd, zn, zm, l1, l2, l4, keep_option, late.Radii.new, ct.open]
    refine rb (ctx_spec p K.id b (by omega)) fun c ec => rb (hedged_spec E G _ b.val _ msg u (by rw [to_slice_val, ec]) ⟨by simp, hm⟩) fun z ⟨ez, lz⟩ => ?_
    refine rb (vec_full z.val) fun s es => rb (Glaze.draw_new_spec (named "glaze-joined/commit" (by simp)) _ (by simp [es]; scalar_tac)) fun d hd => ?_
    have ef : parts (Std.Array.make 2#usize [c.to_slice, s]).to_slice.val = [(poolOf p).ctx (keyOf g A K).id b.val,
        (poolOf p).bytesOf cshake (setting g A Φ) (keyOf g A K) 2 b.val (bytes msg.val) (bytes u.val)] := by
      rw [show sign.COMMIT.val = 2 by simp [sign.COMMIT]] at ez
      rw [← ez]; simp [parts, ec, es, text, keyOf, keyWith]
    rw [ef] at hd
    generalize stream cshake _ _ = f at hd ⊢
    refine rb (seed_bytes_spec E.made) fun n en => rb (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨_, lv⟩ => ?_
    refine rb (Usize.sub_spec (by simp)) fun a ⟨ea, _⟩ => rb (vec_to_mut v a (by simpa using ea)) ?_
    rintro ⟨s4, back⟩ ⟨l4, hk⟩
    have an : a.val = (setting g A Φ).secret := by rw [← en, ← lv]; simpa using ea
    refine rb (Glaze.fill_spec d s4 hd) ?_
    rintro ⟨d1, s5⟩ ⟨l5, e5, hd1⟩
    simp only [Slice.length, l4, an, Nat.zero_add] at l5 e5 hd1
    have sd : text (back s5) = read f 0 (setting g A Φ).secret := by rw [text, hk _ (by omega), e5]
    simp only [uncurry_apply_pair]
    refine Glaze.Runs.bind (E.given.rotates E.w64 p.ready.toss K.id b).1 fun turn y _ ⟨et, ht⟩ => ?_
    subst et
    refine rb (Glaze.format_k_spec _) fun k ek => rb (Usize.mul_spec (by have := Nat.mul_le_mul p2 (show k.val ≤ 8 by omega); scalar_tac)) fun _ _ => ?_
    refine rb (E.given.nonces g A Φ K E.w64 E.made E.tested) fun rounder hr => ?_
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
    refine Glaze.Runs.bind (commit_draws E p.ready.sid p.ready.toss p.ready.seeds b ⟨by have := G.shaped.blocks; scalar_tac, b2⟩ c d1 hd1 turn ht _ rounder _ hr
      _ _ ⟨rfl, rfl⟩ _ fun xs i k => by rw [ec]; rfl) ?_
    rintro ⟨drawn, radii, cells⟩ ⟨xs, j⟩ - ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [uncurry_apply_pair, keep_pure, bind_tc_ok]
    refine Glaze.Runs.some (spec_bind (cells_bytes_spec E.made) fun cb ecb => ?_)
    have : cb.val ≤ 2816 := by rw [ecb, Setting.cb, kp]; omega
    have := Nat.mul_le_mul p2 this
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    have ls : (back s5).val.length ≤ 64 := by rw [hk _ (by omega)]; omega
    refine spec_bind (pad_commit_spec _ _ (by simp; omega)) fun pc epc => spec_bind (extend_spec _ _ (by simp; omega)) fun out eo =>
      spec_bind (Glaze.format_k_spec _) fun k ek => ?_
    have : k.val * glaze.ring.N.val ≤ 8 * 256 := by rw [hN]; omega
    step as ⟨n, en⟩
    have hb11 := E.sizes.bits.1
    step as ⟨o, eo1⟩
    have eo1 : o.val = 2 ^ 11 := by rw [eo1, hb11]; simp [U16.size, U16.numBits]
    step as ⟨mask, em⟩
    have nc : n.val = (setting g A Φ).cells := by rw [Setting.cells, kp, en, ek, hN]
    refine spec_bind (commit_pads E.w64 _ n _ hb11 mask (by omega) c ⟨back s5⟩ ls cells xs ⟨by rw [en, hN]; omega, by rw [en, hN]; simp, p2⟩
      ⟨h2, h3, nc ▸ h4⟩ out (by simp [eo])) fun out' e' => spec_bind (vec_mut' _ b hb) ?_
    rintro ⟨_, back'⟩ ⟨-, hv⟩
    refine (spec_ok _).2 ⟨?_, ?_, G.put _ _ _ (hv _) ⟨by simpa [h3] using congrArg List.length h1, h5⟩⟩
    · simp only [outcome, e', sd, ec, nc]
      rw [text, eo, with_capacity_val, List.nil_append, to_slice_val, epc, to_slice_val, deref_val, ec, show bytes (back s5).val = _ from sd]
      rfl
    · rw [put_eq p _ _ _ (hv _), phaseOf, sd, ← h1]; rfl
  | _ => simp only [bind_tc_ok]; exact refused G .Coordinator

end Refine.GlazeJoined.Sign
