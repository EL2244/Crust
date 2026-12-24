import Refine.GlazeLasting.Statement.Met
import Refine.GlazeLasting.Witness.Store
import Refine.GlazeLasting.Proof.Arith
import Refine.GlazeLasting.Proof.Code
import Refine.GlazeLasting.Proof.Ring
import Refine.GlazeLasting.Proof.Sponges
import Refine.GlazeLasting.Proof.Columns
import Refine.GlazeLasting.Proof.Streams
import Refine.GlazeLasting.Proof.Layout
import Refine.GlazeJoined.Witness.Met
/-! # A group, a key, a store and a start at each row -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Mldsa (par)
open Glaze (Words64 Small Vec Ints cshake ip text strs digest setOf)
open Glaze.Witness (none256 ip_none small_none)
open GlazeJoined GlazeJoined.Zero

/-- A group with a key of zeros, and the key of party 0 with the pair keys 1, 2 and so on. -/
theorem group_met [glaze_joined.Ext] (w : Words64) {r} (hr : IsRow r) (hp : Bare r.form) : ∃ (g : keys.Group) (A : _) (Φ : _) (K : keys.Key), g.row = r ∧ Built g A Φ ∧
    (keyOf g A K).Serves (setting g A Φ) ∧ Tested r K ∧ K.id = 0#usize ∧ K.form = r.form ∧ K.group = g.digest ∧ K.tested.kappa = none256 ∧
    nats K.set.val = List.range r.core.signers.val ∧ strs K.pairs.val = (List.range r.core.n.val).map fun j => .replicate 32 (.ofNat 256 (j + 1)) := by
  have S := row_sizes hr
  obtain ⟨s1, s2, s3, s4, -⟩ := S.signers
  have sc := S.scale
  have kl : (par (setOf r.core.format)).k ≤ 8 ∧ (par (setOf r.core.format)).l ≤ 7 := by cases r.core.format <;> decide
  have pl : Glaze.Dealer.polys r.core ≤ 15 := by unfold Glaze.Dealer.polys; omega
  obtain ⟨f, -, hf⟩ := spec_imp_exists (rowsHold.2.1 r hr).1
  obtain ⟨pk, A, e1, hk, l1, e0⟩ := key_met r.core.format
  have fits : KeyFits r pk := ⟨e1, l1, by simp [e0], fun x hx v hv => by
    rw [e0] at hx
    rw [List.eq_of_mem_replicate hx, ip_none] at hv
    obtain rfl := (Vector.mem_replicate.1 hv).2
    decide⟩
  let file : glaze.centred.File := ⟨many 512 (.repeat _ 0#u8), many 192 (.repeat _ 0#i16), many 512 (.repeat _ 0#i32), .repeat _ 0#i32⟩
  have rep {T : Type} [Inhabited T] {n i : ℕ} (x : T) (h : i < n) : (List.replicate n x)[i]! = x := by simp [h]
  have hfile : Glaze.Steering.FileIs file ⟨0, 0, 0, 0⟩ := by
    refine ⟨⟨?_, ?_, ?_⟩, fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj i hi => ?_, fun i hi => ?_⟩ <;>
      simp only [file, alloc.vec.Vec.length, many_val _ (show 512 ≤ 2 ^ 16 by norm_num), many_val _ (show 192 ≤ 2 ^ 16 by norm_num), List.length_replicate]
    all_goals try rw [rep _ hj]
    all_goals rw [Std.Array.repeat_val, rep _ (by exact hi)]; simp
  obtain ⟨tb, -, ht⟩ := spec_imp_exists (steers w r pk A file _ hr hk fits hfile fun _ _ => by simp)
  obtain ⟨c, ec⟩ := word (scaleOf r) (by rw [abs_lt]; omega)
  have ex := many_val (n := Glaze.Dealer.polys r.core) none256 (by omega)
  obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := tested_met hr _ ex c f.score.m0 f.score.b ec
  obtain ⟨h1, -, -, h4, h5, -, -, -, h9, -⟩ := hf.score.1
  obtain ⟨sm, es, -⟩ := spec_imp_exists (Fast.samplers_spec f.score t (h9 ▸ t5) (h1 ▸ t6))
  let dg := digest cshake "glaze/pool-group" [text pk.pk]
  let u := if r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val ∧ groupSize r = 0 then some (many (Glaze.Dealer.polys r.core) none256) else none
  let g : keys.Group := ⟨r, f, pk, arr _ (fix 64 dg), tb, .repeat _ 0#u8, sm, u⟩
  have zs (x : Ints) (hx : x ∈ (many (Glaze.Dealer.polys r.core) none256).val) (e) : Small e (ip x) := by
    rw [ex] at hx; rw [List.eq_of_mem_replicate hx]; exact small_none e
  have M : Built g A ⟨0, 0, 0, 0⟩ := by
    refine ⟨⟨hr, hp⟩, hf, ⟨hk, fits⟩, (bytes_arr _ _).trans (ofFn_fix 64 dg (by simp [dg, digest, Mldsa.read])), ht, es, by simp [g, u], fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hx
    simp only [g, u] at hy
    split_ifs at hy <;> cases hy
    exact ⟨by rw [ex]; simp [g], fun a ha => zs a ha _⟩
  let set : Vec Usize := .from ((List.range r.core.signers.val).map fun i => .ofNatCore (i % 32) (by scalar_tac)) (by have := usize_big; simp; omega)
  have es : nats set.val = List.range r.core.signers.val := by
    simp only [set, nats, alloc.vec.Vec.from_val, List.map_map]
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have : i < r.core.signers.val := by simpa using h
    simp; omega
  have ls : set.val.length = r.core.signers.val := by simpa using congrArg List.length es
  let ps : Vec (Std.Array U8 32#usize) := .from ((List.range r.core.n.val).map fun j => .repeat _ (unbyte (.ofNat 256 (j + 1)))) (by have := usize_big; simp; omega)
  have ep : strs ps.val = (List.range r.core.n.val).map fun j => .replicate 32 (.ofNat 256 (j + 1)) := by
    simp only [ps, strs, alloc.vec.Vec.from_val, List.map_map]
    exact List.map_congr_left fun j _ => by simp only [Function.comp, Std.Array.repeat_val, bytes, List.map_replicate, byte_unbyte]; rfl
  let K : keys.Key := ⟨0#usize, many (Glaze.Dealer.polys r.core) none256, c, t, r.core.number, r.form, ps, set, g.digest⟩
  exact ⟨g, A, _, K, rfl, M, ⟨rfl, rfl, rfl, by simp only [keyOf, keyWith, K, t3, h4, h5]; rfl,
    by simp only [keyOf, keyWith, K, nats_length, ls]; rfl, by simp only [keyOf, keyWith, K, ep]; simp [setting, g], ec⟩,
    ⟨⟨es ▸ List.pairwise_lt_range, fun i hi => by
      have m : i.val ∈ nats set.val := List.mem_map_of_mem hi
      have := List.mem_range.1 (es ▸ m); omega⟩, ⟨by simp only [K, alloc.vec.Vec.length, ex]; simp, fun x hx => zs x hx _⟩,
      t2 ▸ small_none _, ⟨ec, congrArg (·.scale) t1, t4⟩, t5, t6⟩, rfl, rfl, rfl, t2, es, ep⟩

instance (L : Layout) : Decidable L.Fits := by unfold Layout.Fits; infer_instance
theorem rows_fit : ∀ x ∈ allRows, x.1[0]! ≠ 213 → Layout.Fits ⟨x.1[17]!.toNat, 1, 1, x.1[16]!.toNat, x.1[18]!.toNat.log2, false⟩ := by decide +kernel
theorem zero_in_range : Merged.InRange (.replicate 128 0) := by unfold Merged.InRange; decide +kernel
theorem encode_short : ∀ ps : List Bytes, (∀ p ∈ ps, p.length ≤ 100) → (MoulinUnaided.Wire.encode ps).length ≤ 103 * ps.length
  | [], _ => le_rfl
  | p :: ps, h => by
    have := encode_short ps fun q m => h q (by simp [m])
    have c : Nat.clog 256 (8 * p.length + 1) ≤ 2 := Nat.clog_le_of_le_pow (by have := h p (by simp); omega)
    have := h p (by simp)
    simp only [MoulinUnaided.Wire.encode, List.flatMap_cons, List.length_append, MoulinUnaided.Wire.leftEncode, List.length_cons, List.length_reverse, MoulinUnaided.Wire.le,
      MoulinUnaided.Wire.pack, List.length_ofFn, List.length_nil] at *
    omega
theorem slice_of (x : Bytes) (h : x.length < 2 ^ 32) : ∃ s : Slice U8, bytes s.val = x ∧ s.length = x.length :=
  ⟨.from (unbytes x) (by have := usize_big; simp; omega), by simp, by simp⟩
theorem write_length {σ : Store} {μ} (h : σ.Of μ) : σ.write.length < 2 ^ 32 := by
  have := Store.returns Ring.text σ μ 0 h 0 (by norm_num)
  by_contra c
  have s := h.fine.counts; have n := h.member.2.2.2.1
  simp only [Loaded.of, Store.read, need_then] at this
  split_ifs at this with a b d
  · rw [Store.size] at d; omega
  all_goals cases this
theorem delivered : Delivered := fun _ _ _ h l => ⟨⟨h.row.1, .inl h.row.2.1, l⟩, h.follows, h.key, h.named, h.steers, h.samplers, h.centre⟩
/-- The five calls on tossed strings are their bodies, and no other call that leaves glaze-joined returns. -/
@[reducible] def tossing : glaze_joined.Ext := letI := Zero.ext; { Zero.ext with
  tossed_early_commit := glaze_joined_tossed.tossed.early_commit, tossed_early := glaze_joined_tossed.tossed.early
  tossed_call_secret := glaze_joined_tossed.tossed.call_secret, tossed_half := glaze_joined_tossed.tossed.half, tossed_node := glaze_joined_tossed.tossed.node }
theorem holds [glaze_lasting.Ext] {S C O g A Φ K L l q a task count u x} (signs : Signs S C O) (P : Premises g A Φ K) (hL : IsLoaded L l)
    (fine : (Ask.start q a task count u).Ok (setting g A Φ)) (party : l.store.party = K.id.val)
    (ex : Pool.start (setting g A Φ) (keyOf g A K) l a (bytes task.val) count.val (bytes u.val) = .ok x) :
    ∃ s σ, SignerIs O g A Φ K s σ ∧ σ.pool ≠ none ∧ σ.On (keyOf g A K) l := by
  obtain ⟨new, step⟩ := signs g A Φ K P
  obtain ⟨s, -, hs⟩ := spec_imp_exists new
  have run := (step s _ hs).2.2 L l hL (fun _ h => by cases h) _ fine
  simp only [Ask.call', Signer.step, ex, Glaze.Runs] at run
  obtain ⟨y, -, -, hy, -⟩ := spec_imp_exists run
  exact ⟨_, _, hy, by simp [Signer.holding], fun _ _ _ _ => party⟩
open glaze_lasting in
theorem met : Met := by
  refine fun w => ⟨fun r hr hp h213 => ?_, fun kind hk => ?_⟩
  · letI X : glaze_lasting.Ext := @glaze_lasting.Ext.mk tossing (ok ⟨0⟩)
    haveI := Arith.laws; haveI := Arith.quad; haveI := Code.claim.2; haveI := Ring.claim.1; haveI := Sponges.claim w
    haveI := Trees.claim w; haveI S := Streams.claim w; have Y := Layout.claim w
    obtain ⟨g, A, Φ, K, rfl, B, sv, T, k0, kf, kg, kk, ks, kp⟩ := group_met w hr hp
    obtain ⟨s1, s2, s3, s4, -⟩ := (row_sizes hr).signers
    let μ : Member := ⟨bytes K.group.val, K.id.val, g.row.core.t.val, strs K.pairs.val⟩
    have lp : μ.pairs.length = g.row.core.n.val := by simp [μ, kp]
    have sz : μ.Sized := by unfold Member.Sized; rw [lp]; simp only [μ, k0]; simp; omega
    have em : Member.of (setting g A Φ) (keyOf g A K) = .ok μ := by
      simp only [Member.of, need_then]
      rw [if_pos sv, if_pos (by exact sz), if_pos]; · rfl
      show zeros 32 ∉ strs K.pairs.val ∧ (strs K.pairs.val).Nodup
      rw [kp]
      refine ⟨fun m => ?_, .map_on (fun a ha b hb e => ?_) List.nodup_range⟩
      · obtain ⟨j, hj, e⟩ := List.mem_map.1 m
        have := List.mem_range.1 hj
        have := congrArg Fin.val (List.replicate_inj.1 e |>.2.resolve_left (by decide))
        simp at this; omega
      · have := List.mem_range.1 ha; have := List.mem_range.1 hb
        have := congrArg Fin.val (List.replicate_inj.1 e |>.2.resolve_left (by decide))
        simp at this; omega
    obtain ⟨m', e1, hm⟩ := spec_imp_exists (S.of K _ B)
    rw [show keyWith K _ = keyOf g A K from rfl, em] at hm
    obtain m | _ := m'
    swap; · cases hm
    obtain ⟨σ, hσ⟩ := Store.some_store μ sz (by simp [μ])
    obtain ⟨b, eb, -⟩ := slice_of σ.write (write_length hσ)
    obtain ⟨marks, ek, -⟩ := slice_of (σ.record 0) (by rw [Store.record_length]; norm_num)
    obtain ⟨L', e2, hL⟩ := spec_imp_exists ((Store.loads Ring.text).load (fresh := ⟨0⟩) b marks hm rfl)
    rw [eb, ek, Store.returns _ σ μ _ hσ 0 (by norm_num)] at hL
    obtain L | _ := L'
    swap; · cases hL
    have fit := rows_fit _ hr.1
    obtain ⟨x, y, e⟩ : ∃ a b, ints g.row.core.widths.val = [a, b] := List.length_eq_two.1 (by simp [ints])
    simp only [columns, e, List.cons_append, List.nil_append, List.getElem!_cons_zero, List.getElem!_cons_succ, Int.toNat_natCast] at fit
    let Ly : Layout := ⟨g.row.core.per_block.val, 1, 1, g.row.core.chain.val, g.row.comb.val.log2, false⟩
    have eL : Layout.of g.row.core.per_block.val 1 1 g.row.core.chain.val g.row.comb.val false = some Ly :=
      if_pos ⟨(row_sizes hr).pool.2.2.symm, fit (by exact_mod_cast h213)⟩
    obtain ⟨o, -, ho⟩ := spec_imp_exists (Y.new g.row.core.per_block 1#usize 1#usize g.row.core.chain g.row.comb false)
    rw [show (1#usize).val = 1 from rfl, eL] at ho
    obtain ⟨ly, hl⟩ : ∃ ly, LayoutIs ly Ly := by cases ho; exact ⟨_, ‹_›⟩
    let tossed := decide (g.row.form.kind.val = 4)
    obtain ⟨p, -, p1, p2, p3⟩ := spec_imp_exists (Y.plan hl (if tossed then 3#usize else 5#usize))
    let a : Pool.Ask := ⟨nats K.set.val, Ly, tossed, g.follows.far.val, bytes g.digest.val, bytes g.«name».val, σ.name, params.Form.LATE⟩
    have up : (nats K.set.val).Pairwise (· < ·) := T.set.1
    have ln : (nats K.set.val).length = g.row.core.signers.val := by rw [ks, List.length_range]
    have low : ∀ i ∈ nats K.set.val, i < g.row.core.signers.val := fun i m => List.mem_range.1 (ks ▸ m)
    have ea : Pool.Ask.of g σ.name params.Form.LATE (nats K.set.val) 1 1 false = .ok a := by
      simp only [Pool.Ask.of, need_then, eL]
      rw [if_pos ⟨hp, ln, by omega, by omega, by omega, up, fun i m => by have := low i m; omega⟩]; rfl
    have hq : Pool.RequestIs ⟨K.set, ly, p, tossed, g.follows.far, g.digest, g.«name», L.store.«name», params.Form.LATE⟩ a :=
      ⟨rfl, hl, by simp only [planOf, Pool.Ask.plan, p1, p2, p3, a]; split <;> rfl, rfl, rfl, rfl, rfl, hL.store.strings.2.1, rfl,
        by simp only [a]; omega, by simp only [a]; omega, up, fun i m => by have := low i m; omega, hl.fits,
        by show g.follows.far.val < _; rw [B.follows.widened.2.2.2]; exact Nat.mod_lt _ (by decide)⟩
    have bd : (MoulinUnaided.Wire.encode (a.task cshake)).length < 2 ^ 32 := (encode_short _ fun q m => by
      simp only [Pool.Ask.task, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [a, MoulinUnaided.Wire.ascii, digest, Mldsa.read, Pool.Ask.indices, List.length_flatMap]
      rw [show ((fun _ => 2) ∘ fun x : ℕ => x + 1) = fun _ => 2 from rfl, List.map_const', List.sum_replicate, ln]; simp; omega).trans_lt (by simp [Pool.Ask.task])
    obtain ⟨task, et, lt⟩ := slice_of _ bd
    have short : task.length < 2 ^ 32 := lt ▸ bd
    have P : Premises g A Φ K := ⟨B, fun _ => by
      have : K.id.val ∈ nats K.set.val := by rw [ks, k0]; simp; omega
      obtain ⟨i, hi, e⟩ := List.mem_map.1 this
      exact UScalar.eq_of_val_eq e ▸ hi, fun _ => T⟩
    have fine : (Ask.start _ a task 0#u64 (.repeat _ 1#u8)).Ok (setting g A Φ) := ⟨hq, fun _ => rfl, short⟩
    refine ⟨X, g, A, Φ, K, m, b, marks, L, _, _, a, task, 0#u64, .repeat _ 1#u8, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, P, e1, e2, hL, hσ.member.2.1, ea, fine,
      (fun h : _ ∧ (_ → _) => ⟨h.1, h.2 h.1⟩) ⟨?_, fun ⟨x, ex⟩ S C O signs => holds signs P hL fine hσ.member.2.1 ex⟩⟩
    · have pass {α β} (x : α) (f : α → Except error.Abort β) : Except.ok x >>= f = f x := rfl
      simp only [Pool.start, em, need_then]
      rw [pass, if_pos et, if_pos ⟨congrArg (bytes ·.val) kg.symm, rfl, rfl, rfl, rfl, by simp [a, tossed, keyOf, keyWith, formOf, kf]⟩, if_pos rfl,
        Loaded.admits_ok.2 ⟨rfl, by simp, fun j m => ⟨by have := low j m; have := hσ.member.2.2.2.1; dsimp only; omega, by simp⟩⟩, pass,
        if_pos (by rw [show (keyOf g A K).kappa = ip K.tested.kappa from rfl, kk, ip_none, Vector.toList_replicate, List.take_replicate]; exact zero_in_range),
        if_pos ⟨1, by rw [Std.Array.repeat_val]; exact List.mem_map.2 ⟨1#u8, List.mem_replicate.2 ⟨by decide, rfl⟩, rfl⟩, by decide⟩]
      exact ⟨_, rfl⟩
  · have known (k : U8) (hk' : k.val = kind) : ∃ r, IsRow r ∧ Bare r.form ∧ r.form.kind.val = kind ∧ r.core.number.val = 201 := by
      obtain ⟨o, -, h1, h2⟩ := spec_imp_exists (rowsHold.1 201#u8 ⟨k, 192#u8⟩)
      have kind : k.val = 1 ∨ k.val = 4 := by simpa [← hk'] using hk
      cases o with
      | none => exact (h2.1 rfl _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)) rfl
          ⟨by unfold Known; rcases kind with e | e <;> simp [e], fun h => absurd h (by decide)⟩).elim
      | some r => obtain ⟨a, b, c⟩ := h1 r rfl; exact ⟨r, a, by rw [c]; exact ⟨kind, rfl⟩, by rw [c]; exact hk', by rw [b]; rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    exacts [known 1#u8 rfl, known 4#u8 rfl]
end Refine.GlazeLasting.Sign
