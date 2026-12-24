import Refine.Nunatak.Proof.Whole.Inv
import Refine.Nunatak.Proof.Dealer.Tags
/-! # The expansions are the seeds' fields, and the dealer's tags are the bytes that keep reads -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 PairKey Seed Part toCap)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire

/-- The expansions under the pair key k at the name sid are the fields of its seed. -/
structure Expands (O : Oracles) (k s : Bytes) (v : Seed gfField etaMac) : Prop where
  nonce : ∀ j < 64, O.nonce k s j = v.nonce (toCap j)
  attempt : ∀ t < 64, O.attempt k s t = v.attempt (toCap t)
  eta : ∀ t < 64, O.eta k s t = v.eta (toCap t)
  key : ∀ t < 64, ((O.masks k s t).1, (O.masks k s t).2, O.etaKey k s t) = v.attemptKey (toCap t)
  batch : (O.chi k s, O.keyMasks k s) = v.batchKey
  link : List.ofFn (O.link k s) = b32Bytes v.onlineMac
theorem both {α : Type} {m : Result α} {P Q : α → Prop} (a : m ⦃ P ⦄) (b : m ⦃ Q ⦄) : ∃ r, P r ∧ Q r := by
  obtain ⟨r, e, x⟩ := WP.spec_imp_exists a
  obtain ⟨r', e', y⟩ := WP.spec_imp_exists b
  obtain rfl : r = r' := by simpa using e.symm.trans e'
  exact ⟨r, x, y⟩
theorem below_inj {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} {x y : Fin n → ZMod m} (a : Below m l x)
    (b : Below m l y) : x = y :=
  funext fun i => ZMod.val_injective m (congrFun (List.ofFn_injective (a.symm.trans b)) i)
theorem nonce_inj {p x y} (a : IsNonce p x) (b : IsNonce p y) : x = y := by
  haveI : NeZero (8 * q) := ⟨by norm_num [q]⟩
  funext i
  have u := congrFun (List.ofFn_injective (a.1.symm.trans b.1)) i
  have v := congrArg ZMod.val (congrFun (below_inj a.2 b.2) i)
  simp only [dither, ZMod.val_natCast] at u v
  exact ZMod.val_injective _ (by omega)
theorem attempt_inj {p x y} (a : IsAttempt p x) (b : IsAttempt p y) : x = y := by
  refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_))
  · have := congrFun (List.ofFn_injective (a.1.symm.trans b.1)) i
    simp only [maskOf] at this; omega
  · have := congrFun (List.ofFn_injective (a.2.1.symm.trans b.2.1)) i
    simp only [mask'Of] at this; omega
  · exact congrFun (List.ofFn_injective (a.2.2.symm.trans b.2.2)) i
theorem chi_inj {c x y} (a : IsChi c x) (b : IsChi c y) : x = y := by
  have e := List.ofFn_injective (List.eq_iff_flatten_eq.2 ⟨a.symm.trans b, by
    simp only [List.map_ofFn, Function.comp_def, List.length_append, List.length_ofFn]⟩)
  funext r
  obtain ⟨u, v⟩ := List.append_inj (congrFun e r) (by simp only [List.length_ofFn])
  exact Prod.ext (funext fun i => ZMod.val_injective q (congrFun (List.ofFn_injective u) i))
    (funext fun i => ZMod.val_injective q (congrFun (List.ofFn_injective v) i))
theorem expands (C : Outside) (k : PairKey) (sid : Sid) : Expands C.O (b32Bytes k) (b64Bytes sid) (C.Fw k sid).1 := by
  let T : Tables := (fun z => (Nunatak.Engine.ν gfField etaMac z).support_nonempty.some,
    fun y => (Nunatak.Engine.Wire.Hash.ν y).support_nonempty.some)
  let p : Plan := ⟨1, 1, [], [0]⟩
  have ok : p.Ok := by simp [p, Plan.Ok, Plan.nonces]
  letI := C.batch [] T p []
  have S := (C.serves [] T [] ⟨0, ⟨p, 0, 0⟩, sid, 0, _, _, fun _ => 0⟩ k k ok rfl rfl).1.seeds.1
  have R := C.expands [] T p []
  obtain ⟨ka, hk⟩ : ∃ a : Std.Array U8 32#usize, bytes a.val = b32Bytes k :=
    ⟨Array.make 32#usize (unbytes (b32Bytes k)) (by simp [unbytes, b32Bytes_length]), by simp [Array.make]⟩
  obtain ⟨sa, hs⟩ : ∃ a : Std.Array U8 64#usize, bytes a.val = b64Bytes sid :=
    ⟨Array.make 64#usize (unbytes (b64Bytes sid)) (by simp [unbytes, b64Bytes_length]), by simp [Array.make]⟩
  have num (j : ℕ) (h : j < 64) : ∃ n : U32, n.val = j ∧ n.val = (toCap j).val :=
    ⟨UScalar.ofNatCore j (by simp; omega), by simp, by simp [toCap, Nat.mod_eq_of_lt h]⟩
  obtain ⟨c₁, c₂, c₃⟩ := S.batchKey ka sa sid hk hs
  refine ⟨fun j h => ?_, fun j h => ?_, fun j h => ?_, fun j h => ?_, Prod.ext ?_ (funext fun i => ?_), ?_⟩
  · obtain ⟨n, e, e'⟩ := num j h
    obtain ⟨r, x, y⟩ := both (R.nonce ka sa n) (S.nonce ka sa n sid _ hk hs e')
    rw [hk, hs, e] at x; exact nonce_inj x y
  · obtain ⟨n, e, e'⟩ := num j h
    obtain ⟨r, x, y⟩ := both (R.attempt ka sa n) (S.attempt ka sa n sid _ hk hs e')
    rw [hk, hs, e] at x; exact attempt_inj x y
  · obtain ⟨n, e, e'⟩ := num j h
    obtain ⟨r, x, y⟩ := both (R.eta ka sa n) (S.eta ka sa n sid _ hk hs e')
    rw [hk, hs, e] at x; exact below_inj x y
  · obtain ⟨n, e, e'⟩ := num j h
    obtain ⟨r, x, y⟩ := both (R.masks ka sa n) (S.masks ka sa n sid _ hk hs e')
    obtain ⟨r', x', y'⟩ := both (R.etaKey ka sa n) (S.etaKey ka sa n sid _ hk hs e')
    rw [hk, hs, e] at x x'
    exact Prod.ext (below_inj x.1 y.1) (Prod.ext (below_inj x.2 y.2) (x'.symm.trans y'))
  · obtain ⟨r, x, y⟩ := both (R.chi ka sa) c₁
    rw [hk, hs] at x; exact chi_inj x y
  · obtain ⟨r, x, y⟩ := both (R.keyMasks ka sa) c₂
    rw [hk, hs] at x; exact below_inj (x.2 i) (y.2 i)
  · obtain ⟨r, x, y⟩ := both (R.link ka sa) c₃
    rw [hk, hs] at x; exact x.symm.trans y
theorem digits_sum {n : ℕ} (f : Fin n → ℕ) : Nat.ofDigits 2 (List.ofFn f) = ∑ i, f i * 2 ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem encode_decodeQ {w : Nunatak.Engine.Word} {x} (h : Nunatak.Engine.decodeQ w = some x) :
    Nunatak.Engine.encodeQ x = w := by
  unfold Nunatak.Engine.decodeQ at h
  dsimp only at h
  by_cases lt : ∑ i, (w i).val * 2 ^ i.val < q
  swap
  · rw [if_neg lt] at h; exact absurd h (Option.some_ne_none _).symm
  rw [if_pos lt] at h
  rw [← Option.some.inj h]
  funext i
  have d := ofDigits_digit 1 (List.ofFn fun i => (w i).val) (fun y hy => by
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact ZMod.val_lt (w k)) i.val (by simp)
  rw [pow_one, digits_sum, List.getElem_ofFn, one_mul] at d
  unfold Nunatak.Engine.encodeQ
  rw [ZMod.val_natCast_of_lt lt, d, ZMod.natCast_zmod_val]
theorem encode_decodeTag {w x} (h : Nunatak.Engine.decodeTag w = some x) : Nunatak.Engine.encodeTag x = w := by
  unfold Nunatak.Engine.decodeTag at h
  by_cases a : ∀ j, (Nunatak.Engine.decodeQ (w j)).isSome
  swap
  · rw [dif_neg a] at h; exact absurd h (Option.some_ne_none _).symm
  rw [dif_pos a] at h
  funext j
  exact encode_decodeQ ((Option.some_get (a j)).symm.trans (congrArg some (congrFun (Option.some.inj h) j)))
theorem encode_decodeAttempt {M : EtaMac} {w} {x : AttemptTags M} (h : Nunatak.Engine.decodeAttempt w = some x) :
    Nunatak.Engine.encodeAttempt x = w := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Prod.ext (encode_decodeTag ha) (Prod.ext (encode_decodeTag hb) rfl)
theorem dite_some {α : Type} {c : Prop} {_ : Decidable c} {f : c → α} {a : α}
    (e : dite c (fun h => some (f h)) (fun _ => none) = some a) : ∃ h, f h = a := by
  by_cases h : c
  · rw [dif_pos h] at e; exact ⟨h, Option.some.inj e⟩
  · rw [dif_neg h] at e; exact absurd e (Option.some_ne_none _).symm
theorem tags_some {F : Nunatak.Engine.Field₂} {M : EtaMac} {P : Part F M} {τ} (e : Part.tags F M P = some τ)
    {w : (Fin 256 → Nunatak.Engine.TagWords) × (Fin Nunatak.Engine.cap → Nunatak.Engine.AttemptWords M)}
    (o : w = Sum.elim (·.2.2.2) (·.2.2.2.2) P) :
    (∀ k, Nunatak.Engine.encodeTag (τ.1 k) = w.1 k) ∧ ∀ a, Nunatak.Engine.encodeAttempt (τ.2 a) = w.2 a := by
  have key (h : (∀ k, (Nunatak.Engine.decodeTag (w.1 k)).isSome) ∧
      ∀ a, (Nunatak.Engine.decodeAttempt (w.2 a)).isSome)
      (y : (fun k => (Nunatak.Engine.decodeTag (w.1 k)).get (h.1 k),
        fun a => (Nunatak.Engine.decodeAttempt (w.2 a)).get (h.2 a)) = τ) :
      (∀ k, Nunatak.Engine.encodeTag (τ.1 k) = w.1 k) ∧ ∀ a, Nunatak.Engine.encodeAttempt (τ.2 a) = w.2 a := by
    rw [← y]
    dsimp only
    exact ⟨fun k => encode_decodeTag (Option.some_get (h.1 k)).symm, fun a => encode_decodeAttempt (Option.some_get (h.2 a)).symm⟩
  unfold Nunatak.Engine.Part.tags at e
  rcases P with p | p <;> dsimp only at e
  · obtain ⟨h, y⟩ := dite_some e
    obtain rfl : w = p.2.2.2 := o
    exact key h y
  · obtain ⟨h, y⟩ := dite_some e
    obtain rfl : w = p.2.2.2.2 := o
    exact key h y
/-- The bytes of the tags in a part are the tags that the part decodes to, as dealtTags writes them. -/
theorem tags_bytes {I : In} {P : Got} {z : Bytes} {τ} (H : HoldsTags I P z) (ok : I.rq.plan.Ok)
    (e : Part.tags gfField etaMac P = some τ) : z = (List.ofFn fun k => tagBytes (τ.1 k)).flatten ++
      (List.range I.rq.plan.attempts.length).flatMap fun t =>
        fieldBytes (τ.2 (toCap t)).2.2 ++ tagBytes (τ.2 (toCap t)).1 ++ tagBytes (τ.2 (toCap t)).2.1 := by
  obtain ⟨len, w⟩ := H
  have o : tagsOf I.rq.plan.attempts.length z 0 =
      (tailOf I.rq.plan.attempts.length (List.replicate 224 0 ++ z) 0).2.2 :=
    (Agree.tags (a := 0 + 224) (Agree.right (x := List.replicate 224 0) List.length_replicate _)).symm
  have d := tags_some e (w := tagsOf I.rq.plan.attempts.length z 0) (by rw [o, w]; cases P <;> rfl)
  have f : (List.ofFn fun k => tagBytes (τ.1 k)).flatten = (List.range 256).flatMap fun k => tagBytes (τ.1 (.ofNat 256 k)) := by
    rw [List.flatMap_def]
    refine congrArg _ (List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range]) fun i a _ => ?_)
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [List.length_ofFn] at a
    exact congrArg (fun k => tagBytes (τ.1 k)) (Fin.ofNat_val_eq_self (⟨i, a⟩ : Fin 256)).symm
  rw [f]
  refine Agree.eq len ?_ (Agree.of_tags ok.2.2.1 (Eq.trans ?_ (tagsOf_bytes τ.1 τ.2 _).symm))
  · rw [List.length_append, ranges_length _ (fun _ => tagBytes_length _)]
    exact congrArg _ (ranges_length (fun t => attemptBytes (τ.2 (toCap t))) (fun _ => attemptBytes_length _) _)
  · refine Prod.ext (funext fun k => (d.1 k).symm) (funext fun a => ?_)
    dsimp only
    split
    · exact (d.2 a).symm
    · rename_i x; exact if_neg x

end Refine.Nunatak.Whole
