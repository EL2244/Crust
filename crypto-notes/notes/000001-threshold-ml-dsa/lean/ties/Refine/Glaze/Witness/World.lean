import Refine.Glaze.Proof.Joined
import Refine.Glaze.Proof.Start.Fits
import Refine.Gauss.Main
import Refine.GlazeProof.Witness.Verifier
/-! # A group, a key and a prover at each row -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace Witness

theorem big : 2 ^ 16 ≤ Usize.max := by scalar_tac
/-- A prover that commits to zeros and refuses to prove. -/
@[reducible] def zeros : Ext where
  proof_block_commit _ _ _ _ := ok (.Ok (.repeat _ 0#u8))
  proof_leaf _ _ _ _ := ok (.Ok (.from (.replicate 1035 glaze_proof.field.Fp.ZERO) (by have := big; rw [List.length_replicate]; omega)))
  proof_prove _ _ _ _ _ _ := ok (.Err .Malformed)
def prover : Prover :=
  ⟨fun _ _ _ => some (some (.replicate 64 0)), fun _ _ _ => some (some (.replicate 1035 0)), fun _ _ _ _ _ => some none⟩
theorem proves (p) : @Proves zeros p prover := by
  refine @Proves.mk zeros _ _ (fun _ _ _ _ => Runs.ok ?_) (fun _ _ _ _ _ => Runs.ok ?_) (fun _ _ _ _ _ _ _ => Runs.ok ?_) ⟨?_, ?_⟩
  · show bytes _ = _
    rw [Std.Array.repeat_val]; decide
  · show Holds (alloc.vec.Vec.from _ _).val _
    rw [alloc.vec.Vec.from_val]; exact Holds.replicate 1035 zero_canon zero_fp
  · trivial
  · intro _ _ _ y e
    have e : List.replicate 1035 (0 : F) = y := Option.some.inj e
    rw [← e, List.length_replicate]
  · rintro _ _ _ _ _ _ ⟨⟩

theorem cast64 (z : I64) (h : 0 ≤ z.val) : (IScalar.hcast .U64 z).val = z.val.toNat := by
  have := z.hBounds
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt h (by simp only [UScalarTy.numBits, IScalarTy.numBits] at *; omega)]
theorem with_variances_ok (a : Std.Array (I64 × I64) 2#usize) (x y) (e : a.val = [x, y]) (l k : Usize)
    (h : 0 ≤ x.1.val ∧ 0 ≤ x.2.val ∧ 0 ≤ y.1.val ∧ 0 ≤ y.2.val)
    (fit : Gauss.Fits (x.1.val.toNat, x.2.val.toNat) (y.1.val.toNat, y.2.val.toNat) l.val k.val) :
    nonce.Samplers.with_variances a l k ⦃ _ => True ⦄ := by
  obtain ⟨I, hI, -⟩ := Gauss.refines.1
  unfold nonce.Samplers.with_variances
  step as ⟨x1, _, e1⟩
  step as ⟨i1, c1⟩
  step as ⟨_, x2, e2⟩
  step as ⟨i2, c2⟩
  step as ⟨y1, _, e3⟩
  step as ⟨i3, c3⟩
  step as ⟨_, y2, e4⟩
  step as ⟨i4, c4⟩
  simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at e1 e2 e3 e4
  have a1 : x1 = x.1 := congrArg Prod.fst e1
  have a2 : x2 = x.2 := congrArg Prod.snd e2
  have a3 : y1 = y.1 := congrArg Prod.fst e3
  have a4 : y2 = y.2 := congrArg Prod.snd e4
  refine spec_bind (hI (i1, i2) (i3, i4) l k ?_) fun s _ => spec_bind rounder_new_spec fun _ _ => (spec_ok _).2 trivial
  dsimp only
  rw [c1, c2, c3, c4, a1, a2, a3, a4, cast64 _ h.1, cast64 _ h.2.1, cast64 _ h.2.2.1, cast64 _ h.2.2.2]
  exact fit
theorem samplers_new {r d} (D : Derives r d) (S : Sized r d) (h0 : d.var0 = d.var2) : ∃ a, key.draw_variances d = ok a ∧
    a.val.map Nonce.fraction = (pairs [d.var1, d.var2]).map (fun v => ((v.1 - 16 ^ 2 * v.2).toNat, v.2.toNat)) ∧
    pairs a.val = (pairs [d.var1, d.var2]).map (fun v => (v.1 - 16 ^ 2 * v.2, v.2)) ∧ ∃ s, nonce.Samplers.new d = ok s := by
  obtain ⟨fit, hv⟩ := S.draw
  have h1 := hv (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have h2 := hv (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  dsimp only at h1 h2
  have : key.draw_variances d ⦃ a => pairs a.val = (pairs [d.var1, d.var2]).map fun v => (v.1 - 16 ^ 2 * v.2, v.2) ⦄ := by
    unfold key.draw_variances
    generalize d.var1 = u at *
    generalize d.var2 = v at *
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    dsimp only at h1 h2
    step as ⟨r, er⟩
    have er' : r.val = 256 := by simpa using er
    step as ⟨x1, e1⟩
    rw [er'] at e1
    step as ⟨x2, e2⟩
    step as ⟨x3, e3⟩
    rw [er'] at e3
    step as ⟨x4, e4⟩
    simp [pairs, e1, e2, e3, e4]
  obtain ⟨a, ea, ha⟩ := spec_imp_exists this
  obtain ⟨x, y, exy⟩ : ∃ x y, a.val = [x, y] := List.length_eq_two.1 (by simp)
  have hb := ha
  simp only [exy, pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hb
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hb
  refine ⟨a, ea, by simp only [exy, pairs, Nonce.fraction, List.map_cons, List.map_nil, a1, a2, b1, b2], ha, ?_⟩
  have : nonce.Samplers.new d ⦃ _ => True ⦄ := by
    unfold nonce.Samplers.new
    rw [ea, bind_tc_ok]
    step as ⟨l, el⟩
    step as ⟨k, ek⟩
    refine spec_bind (with_variances_ok a x y exy l k (by omega) ?_) fun _ _ => by simp [Start.pair_ne, h0]
    rw [el, ek, D.format.1, a1, a2, b1, b2]; exact fit
  obtain ⟨s, es, -⟩ := spec_imp_exists this
  exact ⟨s, es⟩

def none256 : Ints := .repeat _ 0#i64
theorem ip_none : ip none256 = Vector.replicate 256 0 := Vector.ext fun i hi => by
  rw [ip, Vector.getElem_ofFn, none256, Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi),
    List.getElem_replicate, Vector.getElem_replicate]; rfl
theorem small_none (e) : Small e (ip none256) := fun v hv => by
  rw [ip_none] at hv
  obtain rfl := (Vector.mem_replicate.1 hv).2
  positivity
theorem sq_none : sq (Vector.replicate 256 (0 : ℤ)).toList = 0 := by
  rw [sq, Vector.toList_replicate, List.map_replicate, List.sum_replicate]; rfl

/-- What the two witnesses read of the values that are built. -/
structure World (r : params.Row) (L) (g : session.Group) (A : MatrixOf g) (K : session.Key) : Prop where
  row : g.row = r ∧ g.per_block = 1#usize
  made : @Made zeros g A L
  ok : (keyOf K).Ok
  inside : Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested)
  fits : (keyOf K).Fits (own g A L K prover) (setting g)
  party : K.id = 0#usize ∧ (keyOf K).set = List.range r.signers.val
  one : (keyOf K).scale = 1
  same : K.share = K.tested.rest.x

theorem world (r) (hr : IsRow r) (L) (hL : L ∈ Argument.levels) : ∃ g A K, World r L g A K := by
  let _ := zeros
  have big := big
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (rowsHold.1 r hr)
  obtain ⟨pp, hp⟩ := Argument.premises.1 L hL
  obtain ⟨-, -, n0, d0⟩ := rows_plain hr
  have v0 : d.var0 = d.var2 := S.wide.2.2.2.2.2.2 d0
  obtain ⟨a, -, fa, pa, s, es⟩ := samplers_new D S v0
  let t : Slice Ints := .from (.replicate 8 none256) (by simp; omega)
  have ht : ∀ x ∈ t.val, x = none256 := fun x hx => by
    rw [Slice.from_val] at hx; exact (List.mem_replicate.1 hx).2
  have k8 : (par (setOf r.format)).k ≤ 8 ∧ (par (setOf r.format)).l ≤ 7 := by cases r.format <;> decide
  obtain ⟨p, -, pf, p0, -, -, hpub⟩ := spec_imp_exists (publics r.format (.repeat _ 0#u8) t t (by simpa [t] using k8.1) fun x hx v hv => by
    rw [ht x hx, ip_none] at hv
    obtain rfl := (Vector.mem_replicate.1 hv).2
    decide)
  have t0 : (par (setOf r.format)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x) :=
    ⟨by show _ ≤ p.t0.val.length; rw [p0]; simpa [t] using k8.1, fun x hx => by rw [ht x (p0 ▸ hx)]; exact small_none _⟩
  let g0 (T : steer.Table) : session.Group := ⟨r, d, p, T, s, pp, 1#usize, none, none⟩
  have pub (T) := hpub (g0 T) rfl rfl nofun
  have cell : 0 ≤ d.cell.val ∧ d.cell.val < 2 ^ 14 := by
    have h := D.format.2.2
    rcases S.sizes.1 with c | c <;> rw [c] at h <;> rw [h] <;> decide
  have T0 : steer.Table := ⟨.MlDsa65, 0#i64, .new _, .new _, .new _, .repeat _ (.new _), .new _, (0#i64, 0#i64), none⟩
  have sz := S.sizes
  obtain ⟨T, eT, -⟩ := spec_imp_exists (steers_at p r.format pf _ r.dev2 d.cell (pub T0).matrix t0 ⟨by omega, by omega⟩ cell)
  have sg := S.signers
  obtain ⟨l, el⟩ : ∃ l : Usize, l.val = (par (setOf r.format)).l := ⟨.ofNatCore (par (setOf r.format)).l (by scalar_tac), by simp⟩
  let n := (par (setOf r.format)).l + (par (setOf r.format)).k
  let x : Vec Ints := .from (.replicate n none256) (by simp; omega)
  let dg := digest cshake "glaze/pool-group" [bytes p.pk.val]
  let K : session.Key := ⟨0#usize, x, 1#i64, ⟨⟨x, 1#i64⟩, none256, .repeat _ 0#i128, .repeat _ 0#i128, a, a.val[1]!, r.number, (d.m0, d.b), l⟩,
    .from (.replicate r.n.val (.repeat _ 0#u8)) (by simp; omega),
    .from ((List.range r.signers.val).map fun i => .ofNatCore (i % 32) (by scalar_tac)) (by simp; omega), arr _ (fix 64 dg), none⟩
  obtain ⟨u, v, euv⟩ : ∃ x y, a.val = [x, y] := List.length_eq_two.1 (by simp)
  have wz : Nonce.wideOf (.repeat _ 0#i128) = Vector.replicate 256 0 := Vector.ext fun i hi => by
    rw [Nonce.wideOf, Vector.getElem_ofFn, Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi),
      List.getElem_replicate, Vector.getElem_replicate]; rfl
  refine ⟨g0 T, _, K, ⟨rfl, rfl⟩, ⟨hr, ed, ⟨pub T, t0⟩, eT, es, ⟨hL, hp⟩, by simp [g0], rfl⟩, ⟨fun y hy => ?_, small_none _⟩, ?_, ?_, ⟨rfl, ?_⟩, rfl, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [alloc.vec.Vec.from_val] at hz
    rw [(List.mem_replicate.1 hz).2]; exact small_none _
  · obtain ⟨fit, hv⟩ := S.draw
    have h1 := hv (d.var1.1.val, d.var1.2.val) (by simp [pairs])
    have h2 := hv (d.var2.1.val, d.var2.2.val) (by simp [pairs])
    simp only [euv, pairs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at fa
    have e1 : (Nonce.restOf K.tested).v₁ = ((d.var1.1.val - 16 ^ 2 * d.var1.2.val).toNat, d.var1.2.val.toNat) := by
      simp only [Nonce.restOf, K, euv]; exact fa.1
    have e2 : (Nonce.restOf K.tested).v₂ = ((d.var2.1.val - 16 ^ 2 * d.var2.2.val).toNat, d.var2.2.val.toNat) := by
      simp only [Nonce.restOf, K, euv]; exact fa.2
    have ex : (Nonce.restOf K.tested).x = .replicate n (Vector.replicate 256 0) := by simp [Nonce.restOf, K, x, ip_none]
    have es : (Nonce.restOf K.tested).scale = 1 := rfl
    refine ⟨by rw [ex]; exact List.length_replicate, by rw [es]; decide, by rw [e1, e2]; exact fit, fun w hw => ?_, fun j hj => ?_, ?_, ?_, ?_, .inl rfl⟩
    · rw [show (Nonce.restOf K.tested).v₀ = (Nonce.restOf K.tested).v₂ from rfl, e1, e2] at hw
      dsimp only at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; exact hj), List.getElem_replicate, sq_none, es]
      exact ⟨by simp, by decide⟩
    · refine (Finset.sum_eq_zero fun j hj => ?_).trans_le (by positivity)
      rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; exact Finset.mem_range.1 hj), List.getElem_replicate, sq_none]
      simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
  · refine ⟨?_, pa, rfl, el, by simp [keyOf, K, x, n, setting, g0], by simp [keyOf, K, x, n, setting, g0],
      by simp [keyOf, K, strs, setting, g0], rfl, (by decide : (0 : ℤ) < 1), (by decide : (1 : ℤ) < q), n0, rfl, by simp [setting, g0, d0], ?_⟩
    · exact (bytes_arr _ _).trans (ofFn_fix 64 dg (by simp [dg, digest, Mldsa.read]))
    · simp only [euv, pairs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at pa
      simp only [keyOf, K, setting, g0, v0, euv]
      exact pa.2
  · simp only [keyOf, K, nats, alloc.vec.Vec.from_val, List.map_map]
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have : i < r.signers.val := by simpa using h
    simp; omega

end Witness

end Refine.Glaze
