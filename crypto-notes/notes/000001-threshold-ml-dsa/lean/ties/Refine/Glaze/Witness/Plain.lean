import Refine.Glaze.Witness.Replies
import Refine.Glaze.Witness.Fits
import Refine.Glaze.Witness.Apart
/-! # A key of zeros, and a prover that tests the direction -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace Witness

/-- The key and the public key of the world are zero. -/
def Plain (r : params.Row) (g : session.Group) (K : session.Key) : Prop := (keyOf K).scale = 1 ∧
  (keyOf K).share = .replicate ((par (setOf r.format)).l + (par (setOf r.format)).k) (.replicate 256 0) ∧
  ((keyOf K).pairs = (List.range r.n.val).map (pairOf 0) ∧ (keyOf K).apart = true) ∧
  (setting g).pk = Fips204.pkEncode (par (setOf r.format)) zero32 (.ofFn fun _ => .replicate 256 0) ∧
  (keyOf K).kappa = .replicate 256 0 ∧ (Nonce.restOf K.tested).scale = 1 ∧ (Nonce.restOf K.tested).x = (keyOf K).share ∧
  (Nonce.restOf K.tested).v₀ = (Nonce.restOf K.tested).v₂
theorem plain (r) (hr : IsRow r) (L) (hL : L ∈ Argument.levels) : ∃ g A K, World r L g A K ∧ Plain r g K := by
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
  obtain ⟨p, -, pf, p0, pk, -, hpub⟩ := spec_imp_exists (publics r.format (.repeat _ 0#u8) t t (by simpa [t] using k8.1) fun x hx v hv => by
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
    spread 0 r.n.val sg.2.2.2,
    .from ((List.range r.signers.val).map fun i => .ofNatCore (i % 32) (by scalar_tac)) (by simp; omega), arr _ (fix 64 dg), none⟩
  obtain ⟨u, v, euv⟩ : ∃ x y, a.val = [x, y] := List.length_eq_two.1 (by simp)
  have wz : Nonce.wideOf (.repeat _ 0#i128) = Vector.replicate 256 0 := Vector.ext fun i hi => by
    rw [Nonce.wideOf, Vector.getElem_ofFn, Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi),
      List.getElem_replicate, Vector.getElem_replicate]; rfl
  have hs : (keyOf K).set = List.range r.signers.val := by
    simp only [keyOf, K, nats, alloc.vec.Vec.from_val, List.map_map]
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have : i < r.signers.val := by simpa using h
    simp; omega
  refine ⟨g0 T, _, K, ⟨⟨rfl, rfl⟩, ⟨hr, ed, ⟨pub T, t0⟩, eT, es, ⟨hL, hp⟩, by simp [g0], rfl⟩, ⟨fun y hy => ?_, small_none _⟩, ?_, ?_, ⟨rfl, hs⟩, rfl, rfl⟩,
    rfl, by simp [keyOf, K, x, n, ip_none], ⟨spread_strs 0 r.n.val sg.2.2.2, ?_⟩, ?_, ip_none, rfl, rfl, rfl⟩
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
      by show (strs (spread 0 r.n.val sg.2.2.2).val).length = r.n.val; rw [spread_strs]; simp, rfl, (by decide : (0 : ℤ) < 1), (by decide : (1 : ℤ) < q), n0, rfl, by simp [setting, g0, d0], ?_⟩
    · exact (bytes_arr _ _).trans (ofFn_fix 64 dg (by simp [dg, digest, Mldsa.read]))
    · simp only [euv, pairs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at pa
      simp only [keyOf, K, setting, g0, v0, euv]
      exact pa.2
  · refine decide_eq_true ?_
    have := spread_apart (i := 0) (t := r.signers.val) (by decide) sg.2.2.2
    rwa [← spread_strs _ _ sg.2.2.2, ← hs] at this
  · refine pk.trans (congrArg₂ _ (by rw [Std.Array.repeat_val]; decide) (congrArg _ (funext fun j => ?_)))
    have hj : j.val < t.val.length := by have := j.isLt; simp [t]; omega
    rw [getElem!_pos t.val j.val hj, ht _ (List.getElem_mem _), ip_none]

def Fit (a : List ℤ) : Prop := ∀ v ∈ a, |v| ≤ 3280
/-- A prover that refuses a direction past four digits, and else answers with zeros. -/
@[reducible] def picky : Ext :=
  { zeros with proof_leaf p c s x := if Fit (ints x.a.val) then zeros.proof_leaf p c s x else ok (.Err (.Unfit .Range)) }
def careful : Prover := { prover with leaf c s x := if Fit x.a then prover.leaf c s x else some none }
theorem careful_proves (p) : @Proves picky p careful := by
  have z := proves p
  refine @Proves.mk picky _ _ (@Proves.blockCommit zeros p prover z) (fun c s x hc hx => ?_) (@Proves.prove zeros p prover z)
    ⟨fun c s x y hy => ?_, (@Proves.lengths zeros p prover z).2⟩
  · show Runs (if Fit (ints x.a.val) then _ else _) (if Fit (ints x.a.val) then _ else _) _
    split
    · exact @Proves.leaf zeros _ _ z c s x hc hx
    · exact Runs.ok trivial
  · refine (@Proves.lengths zeros _ _ z).1 c s x y ?_
    simp only [careful] at hy
    split at hy
    · exact hy
    · cases hy

/-- The same keys in the form of the game. -/
def pairAt (j : ℕ) : Fin 32 → Fin 256 := fun _ => Fin.ofNat 256 (0 + j + 1)
theorem pairAt_ofFn (j) : List.ofFn (pairAt j) = pairOf 0 j := List.ofFn_const ..
def request8 : Bytes := zero32 ++ [8, 0] ++ [0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0] ++ [1, 0]
theorem admit8 {O Γ κ} (c : Coins) (x) (h5 : Γ.signers = 8) (hn : Γ.n = 8) (hp : Γ.perBlock = 1) (fit : κ.Fits O Γ) (sound : κ.Sound Γ) (hi : κ.id = 0)
    (hs : κ.set = List.range 8) (hc : c = ⟨zero32, List.range 8, 0, κ.group, Γ.chain, Γ.far, Γ.tag, [x]⟩) :
    admit O Γ κ ⟨some c, none, none⟩ request8 = .ok (zero32, List.range 8, 1, [x]) := by
  have p : Parse.all (do
      let id ← Parse.take 32
      let t ← Parse.num 2
      guard (t = 8)
      let set ← Parse.many 2 t
      pure (id, set.map number, ← Parse.num 2)) request8 = .ok (zero32, List.range 8, 1) := by decide +kernel
  unfold admit
  rw [h5, p]
  simp only [ok_bind]
  rw [need_pos ⟨List.pairwise_lt_range, fun j hj => hn ▸ List.mem_range.1 hj⟩, need_pos hs.symm, need_pos fit, need_pos sound,
    need_pos (by rw [hi]; decide)]
  subst hc
  simp only [ok_bind, orElse, Option.elim]
  rw [need_pos (by simp [hi]), need_pos (by simp [hp])]
  rfl
theorem make8 {g A L K Γ κ} (x) (hi : κ.id = 0) :
    ∃ p, (Pool.make (own g A L K careful) Γ κ zero32 (List.range 8) 0 1 [x] zero32).Gives p := by
  obtain ⟨y, j, e, fit⟩ := fix_fits
  have d : draws (Sample.fix flow) 1 0 = some ([y], j) := by simp only [draws, Option.bind_eq_bind, Option.bind_some, e]; rfl
  unfold Pool.make
  simp only [own, hi, List.length_singleton, List.range_one, List.mapM_cons, List.mapM_nil, run_bind, run_pure, run_option, run_call,
    careful, prover]
  exact ⟨_, _, d, _, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, ⟨_, if_pos fit, rfl⟩, _, rfl, rfl⟩, rfl⟩

end Witness
end Refine.Glaze
