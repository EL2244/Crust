import Refine.Ogive.Proof.Making.Lens
import Nunatak.Engine.Proof.Check.HidesTop
/-! # The prover -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
open Refine.Nunatak (GF gfOf gf fieldBytes fieldAt)
open Refine.Nunatak.Check
open _root_.Nunatak.Engine.Check (IsNode count offset level)
variable [X : ogive.Ext] {φ : Fns}

omit X in
theorem link_at {links : Slice link.Link} {L : List Link} (hl : List.Forall₂ IsLink links.val L) (i : Usize) (h : i.val < L.length) :
    links.index_usize i ⦃ l => IsLink l L[i.val]! ⦄ := by
  have := hl.length_eq
  step as ⟨y, e⟩
  rw [getElem!_pos L _ h, e]
  exact hl.get (by omega) h
section
variable (pid : Bytes) (P : ℕ) (shape : List ℕ) (G₁ G₂ : Link) (u v z : Bytes)
theorem proveTo_lengths (n) : (proveTo φ pid P shape G₁ G₂ u v z n).1.length = levelsTo shape.sum n ∧
    (proveTo φ pid P shape G₁ G₂ u v z n).2.length = 64 * (n + 1) := by
  induction n with
  | zero => simp [proveTo, levelsTo]
  | succ n ih => simp [proveTo, ih, levelsTo_succ, levelLen, List.length_flatMap, Nat.mul_comm]; omega
/-- The digests after n levels begin the digests after more levels. -/
theorem proveTo_take {n k : ℕ} (h : n ≤ k) :
    (proveTo φ pid P shape G₁ G₂ u v z k).2.take (64 * (n + 1)) = (proveTo φ pid P shape G₁ G₂ u v z n).2 := by
  induction k, h using Nat.le_induction with
  | base => exact List.take_of_length_le (proveTo_lengths ..).2.le
  | succ k h ih => rw [proveTo, List.take_append_of_le_length (by rw [(proveTo_lengths ..).2]; omega), ih]
omit X in
theorem coinFlow_take {a b : Bytes} {n k : ℕ} (h : a.take (64 * (n + 1)) = b.take (64 * (n + 1))) (hk : k ≤ n) :
    a.take (64 * (k + 1)) = b.take (64 * (k + 1)) := by
  have := congrArg (List.take (64 * (k + 1))) h
  rwa [List.take_take, List.take_take, min_eq_left (by omega)] at this
/-- A level is the same on the coins of all six digests. -/
theorem proveTo_succ {n : ℕ} (h : n < 5) : let x := proveTo φ pid P shape G₁ G₂ u v z n; let c := (proveTo φ pid P shape G₁ G₂ u v z 5).2
    let m := (List.range (count shape.sum n)).flatMap fun p => fieldBytes (level embed gfOf shape (table u) (table v) 0 0
      (weightsOf φ pid P c) (draws (G₁.flow φ "pool/first" [le 2 P])) (draws (G₂.flow φ "pool/second" [le 2 P]) 0) (pointsOf φ pid P c) ⟨n, h⟩ p)
    proveTo φ pid P shape G₁ G₂ u v z (n + 1) = (x.1 ++ m, x.2 ++ proofDigest φ pid P G₂ (n + 1) m) := by
  intro x c m
  have e : x.2.take (64 * (n + 1)) = c.take (64 * (n + 1)) := by
    rw [proveTo_take _ _ _ _ _ _ _ _ h.le, proveTo_take _ _ _ _ _ _ _ _ le_rfl]
  have w : weightsOf φ pid P x.2 = weightsOf φ pid P c := by
    have := coinFlow_take e (Nat.zero_le n)
    rw [weightsOf, weightsOf, coinFlow, coinFlow, show x.2.take 64 = c.take 64 from this]
  have f : (Fin.ofNat 5 n) = ⟨n, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
  rw [proveTo]
  simp only [f]
  rw [show weightsOf φ pid P (proveTo φ pid P shape G₁ G₂ u v z n).2 = _ from w, Nunatak.Engine.Check.levelReads embed gfOf shape _ _ _ _ _ _ _
    (pointsOf φ pid P (proveTo φ pid P shape G₁ G₂ u v z n).2) (pointsOf φ pid P c) ⟨n, h⟩ fun k hk => by
      rw [pointsOf, pointsOf, coinFlow, coinFlow, coinFlow_take e (show k.val + 1 ≤ n from hk)]]
end

variable (hX : Computes φ) {ρ : Row} {x : wires.Wires} {W : Wires} {s : ℕ}
  (h : IsWires ρ x W s) (hs : W.program.layers ≤ s) (pid : Array U8 64#usize) (P : U16)
include hX h hs
theorem prover_spec (links : Slice link.Link) {L : List Link} (hl : List.Forall₂ IsLink links.val L) (h2 : L.length = 2)
    (hE : PointsEnd φ (bytes pid.val) P.val
      (proveTo φ (bytes pid.val) P.val W.shape L[1]! L[0]! (W.factors 1 0) (W.factors 0 1) (W.sent 0) 5).2 4) :
    prove.prover x links pid P ⦃ r => ∃ a b, r = .Ok (a, b) ∧ (bytes a.val, bytes b.val) =
      proveTo φ (bytes pid.val) P.val W.shape L[1]! L[0]! (W.factors 1 0) (W.factors 0 1) (W.sent 0) 5 ⦄ := by
  have := usize_big
  obtain ⟨c0, c1, c2⟩ := h.capped
  unfold prove.prover
  refine spec_bind (shape_spec h) fun sh esh => spec_bind (factors_spec h hs _ _ (by decide) (by decide)) fun u eu =>
    spec_bind (factors_spec h hs _ _ (by decide) (by decide)) fun v ev => ?_
  replace eu : bytes u.deref.val = W.factors 1 0 := by rw [deref_val]; exact eu
  replace ev : bytes v.deref.val = W.factors 0 1 := by rw [deref_val]; exact ev
  replace esh : products sh = W.shape := esh
  set f₁ := L[1]!.flow φ "pool/first" [le 2 P.val]
  set f₂ := L[0]!.flow φ "pool/second" [le 2 P.val]
  set T := proveTo φ (bytes pid.val) P.val W.shape L[1]! L[0]! (W.factors 1 0) (W.factors 0 1) (W.sent 0) with hT
  set C := coinsOf φ (bytes pid.val) P.val (T 5).2 (drawn gfReading f₁ 0 (offset W.shape.sum 4)) (drawn gfReading f₂ 0 0)
  refine spec_bind (gf_proves.prover_new sh u.deref v.deref C (esh ▸ ⟨c1, c2⟩) (fun _ _ => trivial) fun _ _ => trivial) fun r hr => ?_
  have lu := (wires_lengths W h.count.2.1 0 1 0).2.2.1
  have lv := (wires_lengths W h.count.2.1 0 0 1).2.2.1
  rw [← eu, bytes_length] at lu
  rw [← ev, bytes_length] at lv
  rw [esh] at hr
  cases r with
  | Err e => exact hr.2.elim (absurd lu) (absurd lv)
  | Ok p =>
  simp only [prove.passed, bind_tc_ok, branch_ok, wiped_new]
  refine spec_bind (link_at hl _ (by simp [h2])) fun l1 g1 => spec_bind (with_first_spec hX P g1) fun s1 t1 =>
    spec_bind (link_at hl _ (by simp [h2])) fun l0 g0 => spec_bind (with_second_spec hX P g0) fun s2 t2 => spec_bind chain_spec fun n _ =>
    spec_bind (wires_count_spec h) fun j ej => spec_bind (levels_len_spec h.program h.sound j (by have := h.count; omega)) fun k _ =>
    spec_bind (link_at hl _ (by simp [h2])) fun l0' g0' => spec_bind (wires_sent_spec h _ (by decide)) fun z ez =>
    spec_bind (digest_spec hX pid P g0' _ _ (n := 0) rfl (by decide)) fun d ed => ?_
  unfold prove.prover_loop
  refine range_loop _ 5 (fun n (y : nunatak.proof.Prover nunatak.field.Gf256 U8 × mldsa.keccak.Stream × mldsa.keccak.Stream ×
      alloc.vec.Vec U8 × alloc.vec.Vec U8) => ProverAt y.1 W.shape u.deref.val v.deref.val C n ∧
      Gives y.2.1 f₁ (place gfReading f₁ 0 (used W.shape.sum n)) ∧ Gives y.2.2.1 f₂ (place gfReading f₂ 0 (if n = 5 then 1 else 0)) ∧
      (bytes y.2.2.2.2.val, bytes y.2.2.2.1.val) = T n) _ _ _ levels_eq (by simp) ⟨hr.2.2, t1, t2, ?_⟩ ?_ ?_
  · rw [ed, deref_val, show bytes z.val = W.sent 0 from ez]; rfl
  · rintro i it it' ⟨p, s1, s2, ch, lv⟩ hi e ⟨a1, a2, a3, a4⟩
    have e1 : bytes lv.val = (T i.val).1 := congrArg Prod.fst a4
    have e2 : bytes ch.val = (T i.val).2 := congrArg Prod.snd a4
    have len := proveTo_lengths (φ := φ) (bytes pid.val) P.val W.shape L[1]! L[0]! (W.factors 1 0) (W.factors 0 1) (W.sent 0) i.val
    rw [← hT, ← e1, ← e2, bytes_length, bytes_length] at len
    unfold prove.prover_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (coin_spec hX pid P _ i (by rw [Slice.length, deref_val, len.2]) hi (full := (T 5).2) (by
      rw [deref_val, e2, hT, proveTo_take _ _ _ _ _ _ _ _ hi.le, proveTo_take _ _ _ _ _ _ _ _ le_rfl]) (fun k => hE _ k (by omega)) _ _ c2) fun c hc =>
      spec_bind (gf_proves.prover_level p W.shape _ _ C i.val c s1 s2 f₁ f₂ 0 0 a1 hc.1 (plenty _ _ _) (plenty _ _ _) a2 a3 rfl rfl) ?_
    rintro ⟨r, p', s1', s2'⟩ hr
    cases r with
    | Err e => rcases hr with hr | hr; omega; exact absurd hr.2.1 hc.2
    | Ok m =>
    obtain ⟨_, -, b1, b2, b3, b4⟩ := hr
    simp only [prove.passed, bind_tc_ok, branch_ok, wiped_new, uncurry_apply_pair]
    have lm : m.val.length = levelLen W.shape.sum i.val := by
      rw [← bytes_length, b2]; simp [message, List.length_flatMap, levelLen, Nat.mul_comm, gfReading]
    have := levelLen_le c1 i.val; have := levelsTo_le c1 i.val
    refine spec_bind (link_at hl _ (by simp [h2])) fun l g => spec_bind (digest_spec hX pid P g _ ch (n := i.val + 1) len.2 hi) fun d ed =>
      spec_bind (extend_spec _ _ (by rw [deref_val, lm, len.1]; omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, b1, b3, b4, ?_⟩
    rw [hT, proveTo_succ _ _ _ _ _ _ _ _ hi, ← hT, ← e1, ← e2]
    show (bytes w.val, bytes d.val) = _
    rw [ew, ed, bytes_append, deref_val, b2, message, levelVals, tab_eq, tab_eq, drawn_eq, eu, ev]
    simp only [C, coinsOf, drawn_eq]; rfl
  · rintro it ⟨p, s1, s2, ch, lv⟩ e ⟨-, -, -, a4⟩
    unfold prove.prover_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, _, rfl, a4⟩
end Refine.Ogive.Pooling
