import Refine.GlazeJoined.Statement.Met
import Refine.GlazeJoined.Proof.Sign
import Refine.GlazeJoined.Proof.Steer
import Refine.GlazeJoined.Proof.Coordinator
import Refine.Glaze.Witness.World
import Refine.Glaze.Proof.Pins
/-! # A group, a key and a pool of zeros at each row -/
noncomputable section
namespace Refine.GlazeJoined.Zero
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R real)
open Mldsa (par)
open Glaze (Words64 Small Vec Ints cshake ip text strs digest setOf pairs)
open Glaze.Witness (none256 ip_none small_none sq_none)
open Glaze.Dealer (KeyIs)
open Glaze.Nonce (KeyIn restOf)

/-- No call that leaves the translated code returns. -/
@[reducible] def ext : glaze_joined.Ext := by
  refine @glaze_joined.Ext.mk Glaze.Witness.zeros (@moulin_unaided.Ext.mk ⟨0, 0, 0, 0, 0⟩ (fun _ => .div) (fun _ _ => .div) fun _ _ => .div)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; exact .div)
def many {T : Type} (n : ℕ) (x : T) : Vec T := .from (.replicate (min n (2 ^ 16)) x) (by have := usize_big; simp; omega)
theorem many_val {T : Type} {n : ℕ} (x : T) (h : n ≤ 2 ^ 16) : (many n x).val = .replicate n x := by rw [many, alloc.vec.Vec.from_val, min_eq_left h]
theorem word (x : ℤ) (h : |x| < 2 ^ 62) : ∃ c : I64, c.val = x :=
  ⟨IScalar.ofIntCore (ty := .I64) x (by rw [abs_lt] at h; simp only [IScalarTy.numBits]; omega), by simp⟩
theorem key_met (f) : ∃ p A, p.format = f ∧ KeyIs p.format p A ∧ p.t1.length = (par (setOf f)).k ∧ p.t0.val = .replicate (par (setOf f)).k none256 := by
  have k8 : (par (setOf f)).k ≤ 8 := by cases f <;> decide
  have et := many_val (n := (par (setOf f)).k) none256 (by omega)
  obtain ⟨p, -, rfl, p0, -, -, h⟩ := spec_imp_exists (Glaze.publics f (.repeat _ 0#u8) (many (par (setOf f)).k none256).deref
    (many (par (setOf f)).k none256).deref (by simp [et]) fun x hx v hv => by
      rw [deref_val, et] at hx
      rw [List.eq_of_mem_replicate hx, ip_none] at hv
      obtain rfl := (Vector.mem_replicate.1 hv).2
      decide)
  obtain ⟨a, ea, -⟩ := spec_imp_exists Glaze.tabled.1
  obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (l := a.val) (by simp)
  obtain ⟨g, -⟩ := Glaze.Witness.world r (.inl ⟨a, ea, hr⟩) Glaze.Argument.level192 (by simp [Glaze.Argument.levels])
  have k := h { g with «public» := p, row := { g.row with format := p.format }, centre := none } rfl rfl nofun
  have l1 : (par (setOf p.format)).k ≤ p.t1.val.length := k.t1.1.1
  have same (i) (hi : i < (par (setOf p.format)).k) : (p.t1.val.take (par (setOf p.format)).k)[i]! = p.t1.val[i]! := by
    simp [List.getElem?_take_of_lt hi]
  refine ⟨{ p with t1 := .from (p.t1.val.take (par (setOf p.format)).k) (by have := p.t1.property; simp) }, _, rfl,
    ⟨k.pk, k.matrix, ⟨⟨by simp [l1], fun i hi => ?_⟩, ?_⟩, k.tr, k.rho⟩, by simp [l1], p0.trans (by rw [deref_val, et])⟩
  · rw [alloc.vec.Vec.from_val, same i hi]; exact k.t1.1.2 i hi
  · refine .trans (congrArg Vector.ofFn (funext fun i => ?_)) k.t1.2
    rw [alloc.vec.Vec.from_val, same _ i.isLt]

/-- The variances of a draw, from the columns of a row. -/
def Drawable (x : List ℤ) : Prop := let T := x[6]!; let l := if x[1]! = 65 then 5 else 7; let k := l + 1
  let v₁ := ((x[8]! ^ 2 - 16 ^ 2 * T).toNat, T.toNat)
  let v (d : ℤ) := ((12 * d ^ 2 - T * 4092 ^ 2 - 16 ^ 2 * (12 * T)).toNat, (12 * T).toNat)
  Gauss.Fits v₁ (v x[9]!) l k ∧ (∀ w ∈ [v₁, v x[9]!, v x[10]!], w.1 < 2 ^ 50 ∧ w.2 < 2 ^ 31) ∧ Gauss.FitsPlanes (v x[10]!) 1
instance (x : List ℤ) : Decidable (Drawable x) := by unfold Drawable; infer_instance
theorem drawable : ∀ y ∈ allRows, Drawable y.1 := by decide +kernel

theorem tested_met {r} (hr : IsRow r) (x : Vec Ints) (hx : x.val = .replicate (Glaze.Dealer.polys r.core) none256) (c m b : I64) (hc : c.val = scaleOf r) :
    ∃ t : glaze.key.Tested, t.rest = ⟨x, c⟩ ∧ t.kappa = none256 ∧ t.bound = (m, b) ∧ t.l.val = (par (setOf r.core.format)).l ∧
      pairs (t.variances.val ++ [t.wide]) = (variances r).map (fun v => (v.1 - 16 ^ 2 * v.2, v.2)) ∧
      KeyIn (par (setOf r.core.format)).l (par (setOf r.core.format)).k (restOf t) := by
  have S := row_sizes hr
  obtain ⟨s1, s2, s3, s4, -⟩ := S.signers
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := S.dev
  have sc := S.scale
  have sm (d : ℤ) (h : 0 < d ∧ d < 2 ^ 18) : 0 < d ^ 2 ∧ d ^ 2 < 2 ^ 36 := ⟨by positivity [h.1], by nlinarith⟩
  have := sm _ ⟨d1, by omega⟩; have := sm _ ⟨d3, d4⟩; have := sm _ ⟨d5, by omega⟩
  obtain ⟨u1, e1⟩ := word (r.core.dev1.val ^ 2 - 16 ^ 2 * r.core.signers.val) (by rw [abs_lt]; omega)
  obtain ⟨u2, e2⟩ := word (12 * r.core.dev2.val ^ 2 - r.core.signers.val * 4092 ^ 2 - 16 ^ 2 * (12 * r.core.signers.val)) (by rw [abs_lt]; omega)
  obtain ⟨u0, e0⟩ := word (12 * r.core.dev0.val ^ 2 - r.core.signers.val * 4092 ^ 2 - 16 ^ 2 * (12 * r.core.signers.val)) (by rw [abs_lt]; omega)
  obtain ⟨w1, f1⟩ := word r.core.signers.val (by rw [abs_lt]; omega)
  obtain ⟨w2, f2⟩ := word (12 * r.core.signers.val) (by rw [abs_lt]; omega)
  have l7 : (par (setOf r.core.format)).l = (if (Glaze.Centred.formatOf r.core.format : ℤ) = 65 then 5 else 7) ∧
    (par (setOf r.core.format)).k = (par (setOf r.core.format)).l + 1 := by cases r.core.format <;> decide
  obtain ⟨l, el⟩ : ∃ l : Usize, l.val = (par (setOf r.core.format)).l := ⟨.ofNatCore (par (setOf r.core.format)).l (by rw [l7.1]; split <;> scalar_tac), by simp⟩
  have g := drawable _ hr.1
  obtain ⟨a, a', e⟩ : ∃ a b, ints r.core.widths.val = [a, b] := List.length_eq_two.1 (by simp [ints])
  simp only [Drawable, columns, e, List.cons_append, List.nil_append, List.getElem!_cons_zero, List.getElem!_cons_succ, ← l7.1, ← l7.2, ← e1, ← e2, ← e0] at g
  rw [← f2, ← f1] at g
  have wz : Glaze.Nonce.wideOf (.repeat _ 0#i128) = Vector.replicate 256 0 := Vector.ext fun i hi => by
    rw [Glaze.Nonce.wideOf, Vector.getElem_ofFn, Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi),
      List.getElem_replicate, Vector.getElem_replicate]; rfl
  let t : glaze.key.Tested := ⟨⟨x, c⟩, none256, .repeat _ 0#i128, .repeat _ 0#i128, Array.make 2#usize [(u1, w1), (u2, w2)], (u0, w2), r.core.number, (m, b), l⟩
  have ex : (restOf t).x = .replicate ((par (setOf r.core.format)).l + (par (setOf r.core.format)).k) (Vector.replicate 256 0) := by
    simp [restOf, t, hx, ip_none, Glaze.Dealer.polys]
  have ev : (restOf t).v₁ = (u1.val.toNat, w1.val.toNat) ∧ (restOf t).v₂ = (u2.val.toNat, w2.val.toNat) ∧ (restOf t).v₀ = (u0.val.toNat, w2.val.toNat) := by
    simp [restOf, t, Glaze.Nonce.fraction]
  refine ⟨t, rfl, rfl, rfl, el, by simp [t, pairs, variances, e1, e2, e0, f1, f2], by rw [ex]; simp, show 1 ≤ c.val ∧ c.val < 2 ^ 23 by omega,
    by rw [ev.1, ev.2.1]; exact g.1, by rw [ev.1, ev.2.1, ev.2.2]; exact g.2.1, fun j hj => ?_, ?_, ?_, ?_, .inr ⟨ev.2.2 ▸ g.2.2, by omega⟩⟩
  · rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; exact hj), List.getElem_replicate, sq_none]
    exact ⟨by simp only [zero_mul]; positivity, by positivity⟩
  · refine (Finset.sum_eq_zero fun j hj => ?_).trans_le (by positivity)
    rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; exact Finset.mem_range.1 hj), List.getElem_replicate, sq_none]
    simp
  · show _ * Glaze.sq (Glaze.Nonce.wideOf _).toList ≤ _
    rw [wz, sq_none]; simp
  · show _ * Glaze.sq (Glaze.Nonce.wideOf _).toList ≤ _
    rw [wz, sq_none]; simp

theorem number_zeros (n : ℕ) : number (bytes (.replicate n 0#u8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [number, bytes, List.replicate_succ, Nat.ofDigits] using ih
theorem met : Met := by
  intro w r hr hp
  letI := ext
  have S := row_sizes hr
  obtain ⟨s1, s2, s3, s4, -⟩ := S.signers
  obtain ⟨p1, p2⟩ := S.per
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
  have M : Made g A ⟨0, 0, 0, 0⟩ := by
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
  let K : keys.Key := ⟨0#usize, many (Glaze.Dealer.polys r.core) none256, c, t, r.core.number, r.form, many r.core.n.val (.repeat _ 0#u8), set, g.digest⟩
  have sv : (keyOf g A K).Serves (setting g A ⟨0, 0, 0, 0⟩) := ⟨rfl, rfl, rfl, by simp only [keyOf, keyWith, K, t3, h4, h5]; rfl,
    by simp only [keyOf, keyWith, K, nats_length, ls]; rfl, by simp only [keyOf, keyWith, K, strs, many_val _ (show r.core.n.val ≤ 2 ^ 16 by omega)]; simp [setting, g], ec⟩
  have T : Tested r K := ⟨⟨es ▸ List.pairwise_lt_range, fun i hi => by
    have m : i.val ∈ nats set.val := List.mem_map_of_mem hi
    have := List.mem_range.1 (es ▸ m); omega⟩, ⟨by simp only [K, alloc.vec.Vec.length, ex]; simp, fun x hx => zs x hx _⟩,
    t2 ▸ small_none _, ⟨ec, congrArg (·.scale) t1, t4⟩, t5, t6⟩
  have P : Premises g A ⟨0, 0, 0, 0⟩ K := ⟨w, M, fun _ => T⟩
  generalize hΓ : setting g A ⟨0, 0, 0, 0⟩ = Γ
  have E : Sign.Env g A ⟨0, 0, 0, 0⟩ K := ⟨w, M, sv, T, rotates, nonces, rowsHold, verifies, proves, lengths⟩
  have hh := E.hash.2
  have pe : Γ.per = r.core.per_block.val := hΓ ▸ rfl
  rw [hΓ] at hh
  have m1 : Γ.per * Γ.L.block.hash ≤ 306 * 64 := Nat.mul_le_mul (by omega) (by omega)
  let z4 : Fours := .repeat _ glaze_proof.field.Fp.ZERO
  let q := many ((Γ.per + 3) / 4) z4
  have eq : q.val = .replicate ((Γ.per + 3) / 4) z4 := many_val _ (by omega)
  let p : pool.Ready := ⟨.repeat _ 0#u8, .repeat _ 0#u8, .repeat _ 0#u8, set, 0#usize, g.digest, g.name, 1#usize, r.core.per_block,
    many (4 * ((Γ.per + 3) / 4)) glaze_proof.field.Fp.ZERO, q, q, q, many r.core.signers.val (many Γ.L.block.hash 0#u8), many r.core.signers.val z4,
    many 1 (.repeat _ 0#u8), many 1 (.new _), many 1 (many (Γ.per * Γ.L.block.hash) 0#u8), z4, .repeat _ 0#u8, .new _, .new _⟩
  have sh : Shaped Γ p := by
    have one {T : Type} (x : T) := many_val (n := 1) x (by norm_num)
    have sg {T : Type} (x : T) := many_val (n := r.core.signers.val) x (by omega)
    have ee := many_val (n := 4 * ((Γ.per + 3) / 4)) glaze_proof.field.Fp.ZERO (by omega)
    refine ⟨by simp [p, one], fun x hx => ?_, by simp [p, eq, ee], ⟨by simp [p, sg, ls], by simp [p, sg, ls], fun l hl => ?_⟩, fun x hx => ?_⟩
    · simp only [p, one] at hx
      rw [List.eq_of_mem_replicate hx, alloc.vec.Vec.length, many_val _ (by omega), List.length_replicate]
    · have := verified_lt (show 0 < p.set.val.length from ls ▸ by omega) hl
      simp only [p, sg]
      rw [rep _ (ls ▸ this), alloc.vec.Vec.length, many_val _ (by omega)]; simp
    · suffices x = glaze_proof.field.Fp.ZERO from this ▸ Glaze.zero_canon
      simp only [p, ee, eq, sg, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_replicate] at hx
      rcases hx with h | ⟨a, h, m⟩
      · exact h.2
      · rw [show a = z4 by tauto, Std.Array.repeat_val] at m
        exact List.eq_of_mem_replicate m
  subst hΓ
  refine ⟨ext, g, A, _, K, p, rfl, P, sv, Nat.one_pos, ?_, ?_⟩
  · have run := (signs g A _ K P).2 [] _ (.new rfl) |>.2.2 (.take p) fun _ _ => sh
    simp only [Ask.call, Signer.step] at run
    rw [if_pos ⟨hp.1, sv, rfl, rfl, by show 0 ∈ nats set.val; rw [es]; simp; omega, rfl, rfl, rfl, nofun⟩] at run
    obtain ⟨⟨a, s⟩, e, rfl, -⟩ := spec_imp_exists run
    exact ⟨s, .step (h := []) (a := .take p) (.new rfl) (fun _ _ => sh) e⟩
  · generalize hn : 64 + (setting g A ⟨0, 0, 0, 0⟩).per * (setting g A ⟨0, 0, 0, 0⟩).cb = n
    have cb : (setting g A ⟨0, 0, 0, 0⟩).cb ≤ 2816 := by rw [Setting.cb, E.kl.1]; show (par (setOf r.core.format)).k * 352 ≤ _; omega
    have m2 := Nat.mul_le_mul (show (setting g A ⟨0, 0, 0, 0⟩).per ≤ 306 from p2) cb
    let y : Vec U8 := .from (.replicate n 0#u8) (by rw [w.max]; simp; omega)
    have ey := many_val (n := r.core.signers.val) y (by omega)
    obtain ⟨o, e, ho⟩ := spec_imp_exists ((coordinates g A _ w M).2.1 ⟨p.sid, p.last, set, 1#usize⟩ 0#usize (many r.core.signers.val y).deref)
    have un : Glaze.unpack 11 ((setting g A ⟨0, 0, 0, 0⟩).per * (setting g A ⟨0, 0, 0, 0⟩).cells) ((bytes y.val).drop 64) ≠ none := by
      rw [Glaze.unpack]
      refine (if_pos ⟨?_, ?_⟩).trans_ne nofun
      · simp only [y, alloc.vec.Vec.from_val, List.length_drop, bytes_length, List.length_replicate, ← hn, Setting.cb, Setting.cells, ← Nat.mul_assoc]
        omega
      · rw [← bytes_drop, alloc.vec.Vec.from_val, List.drop_replicate, number_zeros]; positivity
    obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.1 un
    have all (k : ℕ) : ((List.replicate k (bytes y.val)).mapM fun x => Glaze.unpack 11 ((setting g A ⟨0, 0, 0, 0⟩).per *
        (setting g A ⟨0, 0, 0, 0⟩).cells) (x.drop 64)) = some (.replicate k v) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.mapM_cons, ev, ih]; rfl
    replace ho := ho.trans (if_pos ls)
    rw [Desk.start, deref_val, ey, owned, List.map_replicate, show guard _ = some () from if_pos ⟨by simp [ls], fun x hx => by
      rw [List.eq_of_mem_replicate hx, hn]; simp [y]⟩, all] at ho
    cases o with
    | none => cases ho
    | some d => exact ⟨d, .new e⟩

end Refine.GlazeJoined.Zero
