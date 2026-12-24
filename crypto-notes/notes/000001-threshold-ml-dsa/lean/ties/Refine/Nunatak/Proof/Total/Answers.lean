import Refine.Nunatak.Proof.Total.Seeds
import Refine.Nunatak.Proof.Gf
/-! # The oracles of a batch read off the outside calls -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

/-- Bytes of length n that f reads as a, if there are such. -/
def pick {α : Type} (f : Bytes → α) (n : ℕ) (a : α) : Bytes := if h : ∃ y, y.length = n ∧ f y = a then h.choose else []
theorem pick_eq {α : Type} {f : Bytes → α} {n : ℕ} (inj : ∀ x y, x.length = n → y.length = n → f x = f y → x = y) {y}
    (h : y.length = n) : pick f n (f y) = y := by
  have e : ∃ x, x.length = n ∧ f x = f y := ⟨y, h, rfl⟩
  rw [pick, dif_pos e]
  exact inj _ _ e.choose_spec.1 h e.choose_spec.2
theorem point_gf {r : Std.Array U64 4#usize} (h : 2 ^ 16 ≤ Nat.ofDigits (2 ^ 64) (nats r.val)) (j) : gf r ≠ gfField.nd j := fun e => by
  have := gfOf_inj_lt (Gf.num_lt r) (j.isLt.trans (by norm_num)) e
  have := j.isLt
  unfold Gf.num at *
  omega
variable [nunatak.Ext] (D : Defined)
/-- A value that meets P, if there is one. -/
def any {α : Type} [Inhabited α] (P : α → Prop) : α := if h : ∃ a, P a then h.choose else default
omit D in
theorem any_spec {α : Type} [Inhabited α] {P : α → Prop} (h : ∃ a, P a) : P (any P) := by
  unfold any; rw [dif_pos h]; exact h.choose_spec
def weightsAt (s : Std.Array U8 32#usize) : ℕ → Std.Array U64 4#usize :=
  any fun w => ∀ n : Usize, n.val ≤ 2 ^ 24 → nunatak.hash.weight_words s n ⦃ r => r.val = (List.range n.val).map w ⦄
def oracleAt (s g : Std.Array U8 64#usize) : ℕ → Std.Array U64 4#usize :=
  any fun w => (∀ n : Usize, n.val ≤ 2 ^ 24 → nunatak.hash.oracle_words s g n ⦃ r => r.val = (List.range n.val).map w ⦄) ∧
    nunatak.hash.coin_head s g.to_slice ⦃ r => fieldAt (bytes r.val) 0 = gf (w 0) ⦄
def asPoint (x : GF) : gfField.Point := if h : ∀ j, x ≠ gfField.nd j then ⟨x, h⟩ else ⟨_, gf_spare.choose_spec⟩
def digestOf (salt : B32) (x : Bytes) : B64 :=
  toB64 (bytes (valueOr default (nunatak.hash.digest (karr (b32Bytes salt)) (slc x))).val)
def macOf (k : B32) (l x : Bytes) : B32 := toB32 (oraclesOf.mac (b32Bytes k) l x |> List.ofFn)
/-- The oracles of a batch of plan p, with any answers m to the MACs on ends and messages of signing. -/
def answersOf (tr : Bytes) (p : Plan) (m : B32 → MacIn gfField etaMac → B32) : (z : Call gfField etaMac) → z.Reply
  | .sid rq => toB64 (bytes (valueOr default (nunatak.hash.sid (slc (requestBytes tr rq)))).val)
  | .coin s gs cs => (fun j => gf (oracleAt (sarr (b64Bytes s)) (sarr (b64Bytes (gs.headD 0))) j),
      asPoint (gf (valueOr default (nunatak.hash.point_words (sarr (b64Bytes s)) (slc (chainBytes gs cs))))))
  | .weights e => fun j => gf (weightsAt (karr (fieldBytes e)) j)
  | .digest salt s (.dealt h) => digestOf salt (b64Bytes s ++ 0 :: pick (dealtOf p) (dealtLen p) h)
  | .digest salt s (.level i v) => digestOf salt (b64Bytes s ++ .ofNat 256 (i.val + 1) ::
      pick (levelOf (Check.count (dealerSlots p) i) · 0) (32 * Check.count (dealerSlots p) i) v)
  | .mac k (.one x) => macOf k (lab "dealer") (pick (oneOf p) (oneLen p) x)
  | .mac k (.two x) => macOf k (lab "dealer") (pick (twoOf p) (twoLen p) x)
  | .mac k x => m k x
omit D in
theorem weighs {w : ℕ → Std.Array U64 4#usize} {n : ℕ} {l} (e : l = (List.range n).map w) :
    Weighs (fun j => gf (w j)) n l :=
  ⟨by simp [e], fun j x h => by
    subst e
    simp only [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    rw [(List.getElem?_eq_some_iff.1 h).2.symm, List.getElem_range]⟩
include D in
theorem digest_of (salt : Std.Array U8 32#usize) (x : Slice U8) : nunatak.hash.digest salt x ⦃ r =>
    bytes r.val = b64Bytes (digestOf (toB32 (bytes salt.val)) (bytes x.val)) ⦄ :=
  triple_ret (D.digest salt x) fun a e => by
    rw [digestOf, b32Bytes_toB32 (by simp), karr_bytes, slc_bytes, valueOr_of e, b64Bytes_toB64 (by simp)]
include D in
theorem mac_of (k : Std.Array U8 32#usize) (l x : Slice U8) : nunatak.hash.mac k l x ⦃ r =>
    bytes r.val = b32Bytes (macOf (toB32 (bytes k.val)) (bytes l.val) (bytes x.val)) ⦄ :=
  WP.spec_mono ((runs_of_defined D).mac k l x) fun r e => by
    rw [macOf, b32Bytes_toB32 (List.length_ofFn ..), b32Bytes_toB32 (by simp), e]
include D in
theorem answers (tr : Bytes) (p : Plan) (m) : Answers tr p (answersOf tr p m) := by
  refine ⟨fun x n₁ n₂ e => ?_, fun sid d n s g e e' c => ?_, fun sid x s g e e' => ?_, fun sid x s gs cs _ _ _ e e' => ?_,
    fun seed n c => ?_⟩
  · refine triple_ret (D.sid x) fun a h => ?_
    rw [answersOf, ← e, slc_bytes, valueOr_of h, b64Bytes_toB64 (by simp)]
  · simp only [answersOf, List.headD_cons, ← e, ← e', sarr_bytes]
    exact WP.spec_mono ((any_spec (D.oracle sid d)).1 n c) fun r h => weighs h
  · have l : x.val.length = 64 := by simpa [b64Bytes_length] using congrArg List.length e'
    have t : (sarr (bytes x.val)).to_slice = x := by
      apply Slice.ext; apply bytes_injective
      rw [Array.val_to_slice]
      exact (bytes_arr 64#usize _).trans (ofFn_fix 64 _ (by simpa using l))
    simp only [answersOf, List.headD_cons, ← e, ← e', sarr_bytes]
    have : nunatak.hash.coin_head sid (sarr (bytes x.val)).to_slice ⦃ r =>
        fieldAt (bytes r.val) 0 = gf (oracleAt sid (sarr (bytes x.val)) 0) ⦄ := (any_spec (D.oracle sid _)).2
    rw [t] at this
    exact WP.spec_mono this fun r h => by rw [← h, fieldBytes_fieldAt (by simp)]
  · simp only [answersOf, ← e, ← e', sarr_bytes, slc_bytes]
    refine triple_of (D.point sid x) fun a h h' => ?_
    rw [valueOr_of h]
    have : asPoint (gf a) = ⟨gf a, point_gf h'⟩ := dif_pos (point_gf h')
    rw [this]
  · simp only [answersOf, fieldBytes_fieldAt (x := bytes seed.val) (by simp), karr_bytes]
    exact WP.spec_mono (any_spec (D.weights seed) n c) fun r h => weighs h
include D in
theorem digests (tr : Bytes) {p : Plan} (ok : p.Ok) (m s) : Digests p s (answersOf tr p m) := by
  refine ⟨fun salt x y e l => ?_, fun salt x i y e l => ?_⟩
  · rw [answersOf, pick_eq (fun a b ha hb h => Agree.eq ha hb (.of_dealt ok h)) l, ← e]; exact digest_of D salt x
  · rw [answersOf, pick_eq (f := (levelOf _ · 0)) (fun a b ha hb h => Agree.eq ha hb (.of_level
      ((count_le (dealerSlots_le ok) i.isLt).trans (by norm_num)) h)) l, ← e]
    exact digest_of D salt x
include D in
theorem sealsOne (tr : Bytes) {p : Plan} (ok : p.Ok) (m key) : SealsOne p key (answersOf tr p m) := fun k l x ek e l' => by
  rw [answersOf, pick_eq (fun a b ha hb h => oneOf_inj ha hb ok h) (by simpa using l'), ← e, ← toB32_b32Bytes key, ← ek]
  exact mac_of D k l x
include D in
theorem sealsTwo (tr : Bytes) {p : Plan} (ok : p.Ok) (m key) : SealsTwo p key (answersOf tr p m) := fun k l x ek e l' => by
  rw [answersOf, pick_eq (fun a b ha hb h => twoOf_inj ha hb ok h) (by simpa using l'), ← e, ← toB32_b32Bytes key, ← ek]
  exact mac_of D k l x

end Refine.Nunatak.Engine
