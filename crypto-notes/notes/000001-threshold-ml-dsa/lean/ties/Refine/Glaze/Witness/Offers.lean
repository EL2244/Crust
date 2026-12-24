import Refine.Glaze.Witness.Replies
import Refine.Glaze.Proof.Public
/-! # A signer replies to the public Pool1 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)

namespace Witness
theorem make_at {g A L K Γ κ} (x seed) (hi : κ.id = 0) (e : (Sample.fix (stream cshake "glaze/pool" [seed, zero32, two 0]) 0).isSome) :
    ∃ p, (Pool.make (own g A L K prover) Γ κ zero32 (List.range 5) 0 1 [x] seed).Gives p := by
  obtain ⟨⟨y, j⟩, e⟩ := Option.isSome_iff_exists.1 e
  have d : draws (Sample.fix (stream cshake "glaze/pool" [seed, zero32, two 0])) 1 0 = some ([y], j) := by simp only [draws, Option.bind_eq_bind, Option.bind_some, e]; rfl
  unfold Pool.make
  simp only [own, hi, List.length_singleton, List.range_one, List.mapM_cons, List.mapM_nil, run_bind, run_pure, run_option, run_call,
    prover]
  exact ⟨_, _, d, _, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩, rfl⟩
end Witness
open Witness in
theorem offers : Offers := fun hw => by
  let _ := zeros
  have big := big
  obtain ⟨r, hr, h5, hn⟩ := row5
  obtain ⟨g, A, K₀, w₀⟩ := world r hr Argument.level192 List.mem_cons_self
  obtain ⟨K, w, sound, eK⟩ := w₀.sound (by have := w₀.few.2; rw [w₀.row.1] at this; omega)
  have S := joined g A _ K prover hw w.made w.ok w.inside (proves _)
  refine ⟨zeros, g, A, _, K, prover, w.made, S, ?_⟩
  let z := glaze_proof.field.Fp.ZERO
  let x : session.Coin := ⟨z, .repeat _ z, .repeat _ z, .repeat _ (.repeat _ z)⟩
  have hx : CoinWords x := fun v hv => by
    have : v = z := by
      simp only [x, Std.Array.repeat_val, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_flatMap] at hv
      rcases hv with ((h | h) | h) | ⟨a, ⟨-, rfl⟩, h⟩
      exacts [h, h.2, h.2, by rw [Std.Array.repeat_val] at h; exact (List.mem_replicate.1 h).2]
    exact this ▸ zero_canon
  obtain ⟨far, ef⟩ : ∃ far : U64, far.val = (setting g).far :=
    ⟨.ofNatCore (setting g).far ((Nat.mod_lt _ (by decide)).trans (by decide)), UScalar.ofNatCore_val_eq _⟩
  let c : session.Coins := ⟨.repeat _ 0#u8, K.set, K.id, K.group, g.row.chain, far, g.«name», .from [x] (by simp; omega)⟩
  have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = zero32 := by rw [Std.Array.repeat_val]; decide
  have hi : (keyOf K).id = 0 := by show K.id.val = 0; rw [w.party.1]; rfl
  have hs : (keyOf K).set = List.range 5 := h5 ▸ w.party.2
  have okc : (Ask.takeCoins c).Ok := fun y hy => by rw [alloc.vec.Vec.from_val, List.mem_singleton] at hy; exact hy ▸ hx
  obtain ⟨s₀, t₀, e₀, r₀⟩ := go S (Reached.new rfl) (.takeCoins c) okc rfl
  let m₁ : Slice U8 := .from (unbytes request) (by simp [request, zero32]; omega)
  have a := Witness.admit_ok (O := own g A Argument.level192 K prover) (coinsOf c) (coinOf x) (by show g.row.signers.val = 5; rw [w.row.1, h5])
    (by show 5 ≤ g.row.n.val; rw [w.row.1, hn]) (by show g.per_block.val = 1; rw [w.row.2]; rfl) w.fits sound hi hs (by
      simp only [coinsOf, c, z32, ef, alloc.vec.Vec.from_val, List.map_singleton]
      rw [show nats K.set.val = _ from hs, show K.id.val = _ from hi]; rfl)
  have n5 : (setting g).n = 5 := by show g.row.n.val = 5; rw [w.row.1, hn]
  have ps : (keyOf K).pairs = (List.range 5).map (pairOf 0) := by rw [eK, moved_pairs, n5]; rfl
  have ok₁ (u) : (Ask.start m₁ u).Ok := by simp [Ask.Ok, m₁, request, zero32]
  have k₀ := (r₀.stands S).key
  refine ⟨_, s₀, m₁, .step (.new rfl) okc t₀, fun u => ⟨fun ends => ?_, fun y hy => ?_⟩⟩
  · rw [show (bytes m₁.val).take 32 = zero32 by simp only [m₁, Slice.from_val, bytes_unbytes]; rfl, show K.id.val = 0 from hi] at ends
    have := offer_eq s₀ _ (ok₁ u)
    rw [k₀, (r₀.stands S).group] at this
    rw [if_neg fun c => c.2 ⟨by rw [ps, hi]; unfold OwnApart; decide, .of_same w.same w.ok⟩] at this
    obtain ⟨a', ok', c', e'⟩ := this
    obtain ⟨p, ep⟩ := make_at (g := g) (A := A) (L := Argument.level192) (K := K) (Γ := setting g) (coinOf x) _ hi ends
    obtain ⟨s₁, t₁, -⟩ := go S r₀ a' ok' (r := .ok (root p.tree ++ p.tossCommit ++ p.checkCommit)) (σ := ⟨none, some p, some zero32⟩) (by
      rw [e₀, c']
      simp only [Ask.call, Call.hedged, Signer.step, Signer.start, m₁, Slice.from_val, bytes_unbytes] at ep ⊢
      rw [show ({ signerOf _ with coins := some (coinsOf c) } : Signer) = ⟨some (coinsOf c), none, none⟩ from rfl, a]
      dsimp only
      rw [hi, show (List.range 5).idxOf 0 = 0 from rfl, Run.keep, ExceptT.run_bind, show ExceptT.run _ = _ from ep]
      rfl)
    exact ⟨_, _, e'.trans t₁⟩
  · intro t
    have := offer_eq t _ (ok₁ u)
    refine (if_pos ⟨trivial, fun ⟨c, _⟩ => ?_⟩).mp this
    have e : (keyOf t.key).pairs = ((List.range 5).map (pairOf 0)).set 0 (bytes y.val) := by
      rw [← ps, ← hi]; simp [t, keyOf, strs, List.map_set]
    rw [e, show (keyOf t.key).id = 0 from hi] at c
    rcases hy with hy | hy
    · exact c.2.1 hy
    · exact c.2.2 1 (by simp) one_ne_zero (by rw [hy, ps]; rfl)

end Refine.Glaze
