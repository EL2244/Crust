import Refine.Glaze.Proof.Public
import Refine.Glaze.Witness.Replies
import Refine.Glaze.Statement.Honest
/-! # Five signers of the code, dealt for an honest run -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Witness

theorem Witness.outside_same (O : Outside) (T : Session) (i : ℕ) (h : T.nonce i = O.nonce) : T.outside O i = O := by
  rw [Session.outside, h]
theorem publicMet : PublicMet := fun hw => by
  let _ := zeros
  have big := big
  obtain ⟨r, hr, h5, hn⟩ := row5
  obtain ⟨g, A, K₀, w⟩ := world r hr Argument.level192 List.mem_cons_self
  let u (i : ℕ) : Usize := .ofNatCore (i % 5) (by scalar_tac)
  let K (i : ℕ) : session.Key := moved K₀ (u i) (setting g).n w.few.1
  have n5 : (setting g).n = 5 := by show g.row.n.val = 5; rw [w.row.1, hn]
  let O := own g A Argument.level192 K₀ prover
  have S i : Premises g (K i) O ranges := by
    have := joined g A _ (K i) prover hw w.made w.ok w.inside (proves _)
    rwa [show own g A _ (K i) prover = O from own_moved ..] at this
  let z := glaze_proof.field.Fp.ZERO
  let x : session.Coin := ⟨z, .repeat _ z, .repeat _ z, .repeat _ (.repeat _ z)⟩
  have hx : CoinWords x := fun v hv => by
    have : v = z := by
      simp only [x, Std.Array.repeat_val, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_flatMap] at hv
      rcases hv with ((h | h) | h) | ⟨a, ⟨-, rfl⟩, h⟩
      exacts [h, h.2, h.2, by rw [Std.Array.repeat_val] at h; exact (List.mem_replicate.1 h).2]
    exact this ▸ zero_canon
  have x0 : coinOf x = ⟨0, 0, 0, 0⟩ := by
    have t : three [0, 0, 0] = 0 := by
      rw [three, map_eq_zero_iff _ (LinearEquiv.injective _)]
      funext j; fin_cases j <;> rfl
    have e : fp z = 0 := zero_fp
    have t' : threeOf (.repeat _ z) = 0 := by simpa [threeOf, List.replicate, e] using t
    simp only [coinOf, x, Std.Array.repeat_val, Coin.mk.injEq]
    refine ⟨e, funext fun j => by fin_cases j <;> simp [fourOf, four, List.replicate, e], t',
      funext fun j => by fin_cases j <;> simpa [List.replicate] using t'⟩
  obtain ⟨far, ef⟩ : ∃ far : U64, far.val = (setting g).far :=
    ⟨.ofNatCore (setting g).far ((Nat.mod_lt _ (by decide)).trans (by decide)), UScalar.ofNatCore_val_eq _⟩
  let c (i : ℕ) : session.Coins := ⟨.repeat _ 0#u8, K₀.set, u i, K₀.group, g.row.chain, far, g.«name», .from [x] (by simp; omega)⟩
  have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = zero32 := by rw [Std.Array.repeat_val]; decide
  have hs : nats K₀.set.val = List.range 5 := h5 ▸ w.party.2
  have hu i (hi : i ∈ List.range 5) : (u i).val = i := by
    have := List.mem_range.1 hi
    exact (UScalar.ofNatCore_val_eq _).trans (Nat.mod_eq_of_lt this)
  have pb : (setting g).perBlock = 1 := by show g.per_block.val = 1; rw [w.row.2]; rfl
  choose s₀ _ e₀ r₀ using fun i => go (S i) (Reached.new rfl) (.takeCoins (c i)) (fun y hy => by
    rw [alloc.vec.Vec.from_val, List.mem_singleton] at hy; exact hy ▸ hx) rfl
  let T : Session := ⟨zero32, [], List.range 5, 1, 0, 0, fun i => keyOf (K i), fun i => coinsOf (c i), fun _ => O.nonce,
    fun _ _ => [], fun _ _ => .ok [], fun _ i => signerOf (s₀ i)⟩
  have sh i : (T.coins i).shares = [⟨0, 0, 0, 0⟩] := by simp only [T, coinsOf, c, alloc.vec.Vec.from_val, List.map_singleton, x0]
  have out i : T.outside O i = O := outside_same O T i rfl
  refine ⟨zeros, g, O, ranges, T, K, fun _ => s₀, List.length_range.ge, ⟨⟨?_, ?_, fun i hi => ⟨hu i hi, hs, moved_fits w.fits,
      moved_sound (by rw [hu i hi]; have := List.mem_range.1 hi; omega) w.party.2
        (w.one.trans (scale_one (by have := w.few.2; rw [w.row.1] at this ⊢; omega)).symm)⟩, fun i _ j _ => ?_,
    fun i hi => ⟨[coinOf x], ?_, by rw [pb]; rfl⟩, fun i _ => ?_, fun i _ => (out i).symm ▸ (S i).shaped,
    ⟨?_, fun _ _ _ _ => ?_⟩, fun _ _ _ _ _ _ _ h => by cases h⟩,
    fun k hk => ⟨0, ?_⟩⟩, fun i _ => ⟨(out i).symm ▸ S i, rfl, r₀ i⟩, fun _ _ => rfl, fun i hi => ?_⟩
  · have := (S 0).group.lengths.2
    simp only [T, pb]
    exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, this⟩
  · refine ⟨by show _ = g.row.signers.val; rw [w.row.1, h5]; rfl, List.length_range.trans_lt (by decide), List.pairwise_lt_range, fun j hj => ?_⟩
    have := List.mem_range.1 hj
    exact ⟨by show j < g.row.n.val; rw [w.row.1, hn]; exact this, by omega⟩
  · show (keyOf (K i)).pairs[j]! = (keyOf (K j)).pairs[i]!
    rename_i hi hj
    have hi : i ∈ List.range 5 := List.mem_toFinset.1 hi
    have hj : j ∈ List.range 5 := List.mem_toFinset.1 hj
    rw [moved_pairs, moved_pairs, hu i hi, hu j hj, n5, getElem!_pos _ _ (by simpa using hj), getElem!_pos _ _ (by simpa using hi),
      List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range, pairOf_comm]
  · simp only [T, coinsOf, c, z32, ef, alloc.vec.Vec.from_val, List.map_singleton, hs, hu i hi]
    rfl
  · simp only [T]
    rw [e₀ i]
    exact ⟨rfl, nofun⟩
  · rintro _ _ _ _ ⟨⟩; exact List.length_replicate
  · simp [O, own, Argument.leafDigest, Argument.digest, Argument.level192, Mldsa.read]
  · obtain rfl : k = 0 := by rw [pb] at hk; exact Nat.lt_one_iff.1 hk
    exact ⟨by simp [sh], by simp [sh], fun _ => by simp [sh]⟩
  · refine ⟨?_, .of_same w.same w.ok⟩
    rw [moved_pairs, show (keyOf (K i)).id = (u i).val from rfl, hu i hi, n5]
    have := List.mem_range.1 hi
    unfold OwnApart
    interval_cases i <;> decide
theorem codeMet : CodeMet := fun hw =>
  let ⟨x, g, O, ρ, S, K, s, a, b, c, d, _⟩ := publicMet hw; ⟨x, g, O, ρ, S, K, s, a, b, c, d⟩

end Refine.Glaze
