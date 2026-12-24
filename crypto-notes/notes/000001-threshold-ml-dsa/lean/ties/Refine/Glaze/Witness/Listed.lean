import Refine.Glaze.Witness.Replies
import Refine.Glaze.Proof.JoinedListed
/-! # A group with a file and a key with a list at each numbered row -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Witness

theorem table_in (p : fips.Public) (f) (e : p.format = f) (A : Vector (Vector Fips204.Rq (par (setOf f)).l) (par (setOf f)).k)
    (hA : Mldsa.IsMatrix p.a A) (ht : (par (setOf f)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x)) :
    ∃ A, ∀ dev cell : I64, 0 ≤ dev.val ∧ dev.val < 2 ^ 17 → 0 ≤ cell.val ∧ cell.val < 2 ^ 14 → TableIn p A dev cell := by
  subst e; exact ⟨A, fun _ _ a c => ⟨hA, ht, a, c⟩⟩
/-- What the witnesses read of the values that are built. Key, public key and file are zero. -/
structure Witness.Listing (r : params.Row) (L) (g : session.Group) (A : MatrixOf g) (file : Option (Slice U8)) (K : session.Key) : Prop where
  row : g.row = r ∧ g.per_block = 1#usize
  made : @MadeListed zeros g A L file
  file : file = none ↔ r.dev0.val = 0
  ok : (keyOf K).Ok
  inside : Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested)
  fits : (keyOf K).Fits (own g A L K prover) (setting g)
  party : K.id = 0#usize ∧ (keyOf K).set = List.range r.signers.val
  scale : (keyOf K).scale = (setting g).scale
  pk : (setting g).pk = Fips204.pkEncode (par (setOf r.format)) zero32 (.ofFn fun _ => .replicate 256 0)
  tag : r.dev0.val ≠ 0 → ∃ n, n = 619072 ∧
    (setting g).tag = some (Centred.steeringName r g.derived (Centred.basis zero32 (.replicate n 0)) (.replicate 64 0))
theorem Witness.listing (hw : Words64) (r) (hr : IsListed r) (L) (hL : L ∈ Argument.levels) : ∃ g A file K, Listing r L g A file K := by
  let _ := zeros
  have big := hw.max
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  obtain ⟨pp, hp⟩ := Argument.premises.1 L hL
  let t : Slice Ints := .from (.replicate 8 none256) (by simp; omega)
  have ht : ∀ x ∈ t.val, x = none256 := fun x hx => by
    rw [Slice.from_val] at hx; exact (List.mem_replicate.1 hx).2
  have k8 : (par (setOf r.format)).k ≤ 8 ∧ (par (setOf r.format)).l ≤ 7 ∧ 1 ≤ (par (setOf r.format)).k := by cases r.format <;> decide
  obtain ⟨p', -, pf, p0, pk, ⟨-, pr⟩, hpub⟩ := spec_imp_exists (publics r.format (.repeat _ 0#u8) t t (by simpa [t] using k8.1) fun x hx v hv => by
    rw [ht x hx, ip_none] at hv
    obtain rfl := (Vector.mem_replicate.1 hv).2
    decide)
  let p : fips.Public := { p' with rho := .repeat _ 0#u8 }
  have t0 : (par (setOf r.format)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x) :=
    ⟨by show _ ≤ p'.t0.val.length; rw [p0]; simpa [t] using k8.1, fun x hx => by rw [ht x (p0 ▸ hx)]; exact small_none _⟩
  let g0 (T : steer.Table) (s : nonce.Samplers) (n) : session.Group := ⟨r, d, p, T, s, pp, 1#usize, none, n⟩
  have pub (T s n) : PublicIs (g0 T s n) _ := let h := hpub { g0 T s n with «public» := p' } rfl rfl nofun
    ⟨h.format, h.pk, h.matrix, h.t1, h.tr, h.centre, (congrArg (bytes ·.val) pr).symm.trans h.rho⟩
  have T0 : steer.Table := ⟨.MlDsa65, 0#i64, .new _, .new _, .new _, .repeat _ (.new _), .new _, (0#i64, 0#i64), none⟩
  obtain ⟨s0⟩ : Nonempty nonce.Samplers := by
    obtain ⟨_, h5, -⟩ := row5
    obtain ⟨g, -⟩ := Witness.world _ h5 L hL
    exact ⟨g.samplers⟩
  have salt : pp.salt_bytes.val < 2 ^ 10 := by
    have := hp.salt
    simp only [Argument.levels, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> rw [this] <;> decide
  have ok (T s n) : (setting (g0 T s n)).Ok (g0 T s n) :=
    rowsHold.2.1 _ S (by simp [g0]) (by rw [(pub T s n).pk]; simp only [g0]; cases r.format <;> decide) salt
  obtain ⟨a, -, pa⟩ := spec_imp_exists (Start.variances_spec _ (ok T0 s0 none))
  obtain ⟨w, -, pw⟩ := spec_imp_exists (Start.three_spec _ (ok T0 s0 none))
  obtain ⟨u, v, euv⟩ : ∃ x y, a.val = [x, y] := List.length_eq_two.1 (by simp)
  obtain ⟨w1, w0, w2, ew⟩ := List.length_eq_three.1 (show w.val.length = 3 by simp)
  have hw0 : (w0.1.val, w0.2.val) = (d.var0.1.val - 16 ^ 2 * d.var0.2.val, d.var0.2.val) := by
    rw [ew] at pw; exact (List.cons.inj (List.cons.inj pw).2).1
  obtain ⟨m, em⟩ : ∃ n, n = 619072 := ⟨_, rfl⟩
  obtain ⟨b, lb, eb⟩ : ∃ b : Slice U8, b.length = 619072 ∧ bytes b.val = .replicate m 0 :=
    ⟨.from (.replicate m 0#u8) (by rw [List.length_replicate]; omega), by rw [← em]; simp, by rw [Slice.from_val, bytes, List.map_replicate]; rfl⟩
  have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = zero32 := by rw [Std.Array.repeat_val]; decide
  let bd := Centred.basis (bytes p.rho.val) (bytes b.val)
  let l : list.List := ⟨.from [r.number] (by simp; omega), .new _⟩
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.finds.1 r.number)
  obtain rfl : o = some r := (ho r).2 ⟨hr, rfl⟩
  obtain ⟨file, T, nm, hf, hs, hn⟩ : ∃ (file : Option (Slice U8)) (T : steer.Table) (nm : Option (Std.Array U8 65#usize)),
      (file = none ↔ r.dev0.val = 0) ∧ (show Prop from match file with
        | none => steer.Table.new p r.dev2 d.cell = Result.ok T ∧ nm = none
        | some b => b.length < 2 ^ 61 ∧ ∃ l kept, ∃ x : centred.Installed,
          centred.install p l r.number b kept = Result.ok (core.result.Result.Ok x) ∧ T = x.table ∧ nm = some x.«name») ∧
      nm.map (bytes ·.val) = if r.dev0.val = 0 then none else
        some (Centred.steeringName r d (Centred.basis zero32 (.replicate m 0)) (.replicate 64 0)) := by
    by_cases h0 : r.dev0.val = 0
    · have sz := S.sizes
      have cell : 0 ≤ d.cell.val ∧ d.cell.val < 2 ^ 14 := by
        have h := D.format.2.2
        rcases S.sizes.1 with c | c <;> rw [c] at h <;> rw [h] <;> decide
      obtain ⟨T, eT, -⟩ := spec_imp_exists (steers_at p r.format pf _ r.dev2 d.cell (pub T0 s0 none).matrix t0 ⟨by omega, by omega⟩ cell)
      exact ⟨none, T, none, by simp [h0], ⟨eT, rfl⟩, by rw [if_pos h0]; rfl⟩
    obtain ⟨A, tab⟩ := table_in p _ pf _ (pub T0 s0 none).matrix t0
    have run := Centred.installs hw p A tab l r.number b
      (some ⟨r.number, arr _ (fix 64 bd), .repeat _ 0#u8⟩) _ (by omega) eo
    have ed' : bytes (arr 64#usize (fix 64 bd)).val = bd := (bytes_arr _ _).trans (ofFn_fix 64 bd (by simp [bd, Centred.basis, digest, Mldsa.read]))
    rw [Centred.install, if_neg (by simpa using lb)] at run
    dsimp only at run
    rw [if_neg (by simp [h0, l, nats, p, pf]), Option.map_some, ed', Option.filter_some, if_pos (by simp [bd])] at run
    obtain ⟨y, e, hy⟩ := spec_imp_exists run
    cases y with
    | Err _ => exact hy.elim
    | Ok x =>
      obtain ⟨_, ⟨⟩, d', e', -, -, nm, -⟩ := hy
      obtain rfl : d = d' := by rw [ed] at e'; simpa only [Result.ok.injEq] using e'
      refine ⟨some b, x.table, some x.«name», by simp [h0], ⟨by omega, l, _, x, e, rfl, rfl⟩, ?_⟩
      rw [if_neg h0, Option.map_some, nm, eb, show bytes p.rho.val = zero32 from z32, Std.Array.repeat_val]
      rfl
  have sg := S.signers
  obtain ⟨ll, el⟩ : ∃ l : Usize, l.val = (par (setOf r.format)).l := ⟨.ofNatCore (par (setOf r.format)).l (by scalar_tac), by simp⟩
  let n := (par (setOf r.format)).l + (par (setOf r.format)).k
  let z : Vec Ints := .from (.replicate n none256) (by simp; omega)
  let dg := digest cshake "glaze/pool-group" [bytes p.pk.val]
  obtain ⟨sc, -, esc, sc2⟩ := spec_imp_exists (Wide.scale_spec r (by omega) S.spare)
  have sc1 : 0 < sc.val := by
    rw [esc]; exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun x hx => by have := (Finset.mem_Icc.1 hx).1; simp; omega)
  let K : session.Key := ⟨0#usize, z, sc, ⟨⟨z, sc⟩, none256, .repeat _ 0#i128, .repeat _ 0#i128, a, w0, r.number, (d.m0, d.b), ll⟩,
    .from (.replicate r.n.val (.repeat _ 0#u8)) (by simp; omega),
    .from ((List.range r.signers.val).map fun i => .ofNatCore (i % 32) (by scalar_tac)) (by simp; omega), arr _ (fix 64 dg), some l⟩
  have wz : Nonce.wideOf (.repeat _ 0#i128) = Vector.replicate 256 0 := Vector.ext fun i hi => by
    rw [Nonce.wideOf, Vector.getElem_ofFn, Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi),
      List.getElem_replicate, Vector.getElem_replicate]; rfl
  have inside : Nonce.KeyIn (par (setOf r.format)).l (par (setOf r.format)).k (Nonce.restOf K.tested) := by
    obtain ⟨fit, hv⟩ := S.draw
    obtain ⟨c0, c1, c2, c3, c4, -⟩ := S.wide
    have h1 := hv (d.var1.1.val, d.var1.2.val) (by simp [pairs])
    have h2 := hv (d.var2.1.val, d.var2.2.val) (by simp [pairs])
    simp only [euv, pairs, setting, g0, List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at pa hw0
    have e1 : (Nonce.restOf K.tested).v₁ = ((d.var1.1.val - 16 ^ 2 * d.var1.2.val).toNat, d.var1.2.val.toNat) := by
      rw [← pa.1.1, ← pa.1.2]; simp only [Nonce.restOf, K, euv]; rfl
    have e2 : (Nonce.restOf K.tested).v₂ = ((d.var2.1.val - 16 ^ 2 * d.var2.2.val).toNat, d.var2.2.val.toNat) := by
      rw [← pa.2.1, ← pa.2.2]; simp only [Nonce.restOf, K, euv]; rfl
    have e0 : (Nonce.restOf K.tested).v₀ = ((d.var0.1.val - 16 ^ 2 * d.var0.2.val).toNat, d.var0.2.val.toNat) := by
      simp only [Nonce.restOf, K, Nonce.fraction, hw0.1, hw0.2]
    have ex : (Nonce.restOf K.tested).x = .replicate n (Vector.replicate 256 0) := by simp [Nonce.restOf, K, z, ip_none]
    have es : (Nonce.restOf K.tested).scale = sc.val := rfl
    refine ⟨by rw [ex]; exact List.length_replicate, by rw [es]; omega, by rw [e1, e2]; exact fit, fun w hw => ?_, fun j hj => ?_, ?_, ?_, ?_,
      .inr ⟨e0 ▸ c0, k8.2.2⟩⟩
    · rw [e0, e1, e2] at hw
      dsimp only at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; exact hj), List.getElem_replicate, sq_none, es]
      exact ⟨by rw [zero_mul, zero_mul]; positivity, by positivity⟩
    · refine (Finset.sum_eq_zero fun j hj => ?_).trans_le (by positivity)
      rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; exact Finset.mem_range.1 hj), List.getElem_replicate, sq_none]
      simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
  obtain ⟨s, es⟩ := Nonce.makes (g0 T0 s0 none) K.tested (ok ..) D.format.1 pa hw0 inside
  refine ⟨g0 T s nm, _, file, K, ⟨rfl, rfl⟩, ⟨hr, ed, ⟨pub .., t0⟩, by cases file <;> exact hs, es, ⟨hL, hp⟩, by simp [g0]⟩, hf, ⟨fun y hy => ?_, small_none _⟩,
    inside, ⟨?_, pa, rfl, el, by simp [keyOf, K, z, n, setting, g0], by simp [keyOf, K, z, n, setting, g0],
    by simp [keyOf, K, strs, setting, g0], rfl, sc1, sc2.trans_lt (by decide : (2520 : ℤ) < q), ?_, rfl, ?_, hw0⟩, ⟨rfl, ?_⟩, esc, ?_,
    fun h0 => ⟨m, em, hn.trans (if_neg h0)⟩⟩
  · obtain ⟨y', hz, rfl⟩ := List.mem_map.1 hy
    rw [alloc.vec.Vec.from_val] at hz
    rw [(List.mem_replicate.1 hz).2]; exact small_none _
  · exact (bytes_arr _ _).trans (ofFn_fix 64 dg (by simp [dg, digest, Mldsa.read]))
  · simp [Key.Serves, keyOf, K, l, nats, setting, g0]
  · simp only [setting, g0, hn]
    by_cases h0 : r.dev0.val = 0 <;> simp [h0]
  · simp only [keyOf, K, nats, alloc.vec.Vec.from_val, List.map_map]
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have : i < r.signers.val := by simpa using h
    simp; omega
  · refine pk.trans (congrArg₂ _ z32 (congrArg _ (funext fun j => ?_)))
    have hj : j.val < t.val.length := by have := j.isLt; simp [t]; omega
    rw [getElem!_pos t.val j.val hj, ht _ (List.getElem_mem _), ip_none]
theorem metListed : MetListed := fun hw r hr L hL => by
  obtain ⟨g, A, file, K, w⟩ := listing hw r hr L hL
  obtain ⟨d, -, -, S⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  have few : (setting g).n ≤ 25 := by show g.row.n.val ≤ 25; rw [w.row.1]; exact S.signers.2.2.2
  exact ⟨zeros, g, A, file, moved K 0#usize _ few, prover, w.row.1, w.made, w.file, w.ok, w.inside, proves _,
    by rw [own_moved]; exact moved_fits w.fits, moved_sound (by decide) w.party.2 w.scale, w.party.2⟩

end Refine.Glaze
