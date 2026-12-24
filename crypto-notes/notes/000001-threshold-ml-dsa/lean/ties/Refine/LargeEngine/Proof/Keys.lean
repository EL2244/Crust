import Refine.LargeEngine.Proof.Keys.Kept
import Refine.LargeEngine.Proof.Keys.Among
import Refine.LargeEngine.Proof.Keys.Requests
/-! The claims on keys, salts and requests, and their calls as steps. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Proof.Pairs

theorem grouped_holds : Grouped := fun W => have := Fact.mk W; of_spec
theorem stored_holds : Stored := fun W => have := Fact.mk W
  ⟨fun k => ⟨rfl, rfl, rfl, rfl, clone_keys k, has_groups_spec k, encode_keys k⟩, keys_inj, decode_keys⟩
theorem derives_holds : Derives := fun W k hk => have := Fact.mk W
  ⟨fun t h _ => among_spec k t hk h, fun kid => ⟨layer_spec k kid hk, draw_spec k kid⟩⟩
theorem requests_holds : Requests := fun W => have := Fact.mk W
  ⟨fun r h h' => ⟨encode_request r h h', fun P => name_request r P h h'⟩, request_inj, decode_request⟩

namespace Calls
variable [W : Fact Words64]
@[step] theorem groups.of_spec (n j : Usize) (h : 2 ≤ n.val) (h' : n.val ≤ 256) (hj : j.val < n.val) : groups.of n j ⦃ r =>
    r.val.map (fun g => nats g.val) = groupsOf n.val j.val ∧ 2 * r.val.length = (n.val - 1) * (n.val - 2) ⦄ := grouped_holds W.out n j h h' hj
@[step] theorem Keys.terms_spec (k : Keys) : Keys.impl.terms k ⦃ r => r = k.terms ⦄ := by rw [((stored_holds W.out).1 k).1]; simp
@[step] theorem Keys.me_spec (k : Keys) : Keys.impl.me k ⦃ r => r = k.me ⦄ := by rw [((stored_holds W.out).1 k).2.1]; simp
@[step] theorem Keys.name_spec (k : Keys) : Keys.impl.name k ⦃ r => r = k.«name» ⦄ := by rw [((stored_holds W.out).1 k).2.2.1]; simp
@[step] theorem Keys.holders_spec (k : Keys) : Keys.impl.holders k ⦃ r => r = k.holders ⦄ := by rw [((stored_holds W.out).1 k).2.2.2.1]; simp
theorem Keys.clone_eq (k : Keys) : keys.Keys.Insts.CoreCloneClone.clone k = .ok k := ((stored_holds W.out).1 k).2.2.2.2.1
@[step] theorem Keys.clone_spec (k : Keys) : keys.Keys.Insts.CoreCloneClone.clone k ⦃ r => r = k ⦄ := by rw [Keys.clone_eq]; simp
@[step] theorem Keys.has_groups_spec (k : Keys) : Keys.has_groups k ⦃ r => (r = true ↔ k.groups.val ≠ []) ⦄ :=
  ((stored_holds W.out).1 k).2.2.2.2.2.1
@[step] theorem Keys.encode_spec (k : Keys) (hk : Fit k) : Keys.encode k ⦃ r => bytes r.val.val = storedKeys k ⦄ :=
  ((stored_holds W.out).1 k).2.2.2.2.2.2 hk
@[step] theorem Keys.decode_spec (b : Slice U8) : Keys.decode b ⦃ r => match r with
    | .Ok k => Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ k, Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val ⦄ := (stored_holds W.out).2.2 b
@[step] theorem Keys.among_spec (k : Keys) (t : Terms) (hk : Fit k) (h : t.base.val < 2 ^ 63) (h' : t.n.val < 2 ^ 32) :
    Keys.among k t ⦃ r => match r with
    | some k' => PartOf k.terms t ∧ Among k t k'
    | none => ¬ (PartOf k.terms t ∧ ∃ i < t.n.val, numberAt t i = k.me.val) ⦄ := (derives_holds W.out k hk).1 t h h'
@[step] theorem Keys.layer_spec (k : Keys) (kid : Digest) (hk : Fit k) :
    Keys.layer k kid ⦃ r => keyList r.val = layerKeys k (bytes kid.val) ⦄ := ((derives_holds W.out k hk).2 kid).1
@[step] theorem Salt.draw_spec (k : Keys) (kid fresh : Digest) (hk : Fit k) : Salt.draw k kid fresh ⦃ s =>
    s.kid = kid ∧ (s.setup = k.«name» ↔ ¬ Unfilled (bytes fresh.val)) ∧ bytes s.bytes.val = saltFor k (bytes kid.val) (bytes fresh.val) ⦄ :=
  spec_mono (((derives_holds W.out k hk).2 kid).2 fresh) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
omit W in
@[step] theorem Salt.bytes_spec (s : Salt) : Salt.impl.bytes s ⦃ r => r = s.bytes ⦄ := by simp [Salt.impl.bytes]
@[step] theorem Request.encode_spec (r : Request) (h : r.body.val.length < 2 ^ 56) (h' : r.salts.val.length < 2 ^ 50) :
    Request.encode r ⦃ b => bytes b.val = requestBytes r ⦄ := ((requests_holds W.out).1 r h h').1
@[step] theorem Request.name_spec (r : Request) (P : program.Plan) (h : r.body.val.length < 2 ^ 56) (h' : r.salts.val.length < 2 ^ 50)
    (hP : Formed P) : Request.name r P ⦃ d => bytes d.val = ridOf r P ⦄ := ((requests_holds W.out).1 r h h').2 P hP
@[step] theorem Request.decode_spec (b : Slice U8) (n : Usize) (h : n.val < 2 ^ 50) : Request.decode b n ⦃ r => match r with
    | .Ok r => r.salts.val.length = n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ r : Request, r.salts.val.length = n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val ⦄ :=
  (requests_holds W.out).2.2 b n h
end Calls

end Refine.LargeEngine
