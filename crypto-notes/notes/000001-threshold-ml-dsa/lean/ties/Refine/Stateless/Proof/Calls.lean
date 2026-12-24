import Refine.Stateless.Proof.Answers
import Refine.Stateless.Proof.Rounds
import Refine.Stateless.Proof.Keys
import Refine.Stateless.Proof.Evaluates
import Refine.Stateless.Proof.Total.Party
import Refine.Stateless.Proof.Total.CoordinatorTop
/-! # The calls of a party and of the coordinator -/
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result nunatak_stateless

theorem calls : Calls := fun W _ O T R D =>
  have A : Answers T := answers W D
  have G : Total.Rests O T := ⟨W, R, D, A, fun b => by
    obtain ⟨r, e, -⟩ := spec_imp_exists (keys_decode D b)
    rw [e]
    exact (spec_ok _).2 fun k ek => decode_holds D (ek ▸ e) O.mac,
    fun _ _ _ hm hk => ⟨steps R hm hk, rounds W R D hm hk⟩⟩
  ⟨A, named W D, decodes D, encodes D,
      { decode := fun b => spec_mono (party_decode D b) fun _ _ => trivial
        answer := Total.total_answer G, kept := Total.total_kept G
        chains := fun x h => by
          obtain ⟨K, e, hm, hk, a⟩ := Total.total_chains G x h
          refine ⟨K, e, hm, hk, fun r hr n d => ⟨(a r hr n d).1, (a r hr n d).2.1, (a r hr n d).2.2.imp fun g b => ?_⟩⟩
          dsimp only at b ⊢
          convert b
        replies := Total.total_replies G
        new := fun p kd ctx m fresh plan live spare attempts order =>
          spec_mono (Steer.new_ret W p kd ctx m fresh plan live spare attempts order) fun _ h c e =>
            let ⟨n, _, f, _⟩ := h c e; ⟨Option.isSome_iff_exists.2 ⟨_, f⟩, n⟩
        calls := Steer.total_calls W R D
        stops := ⟨fun s => spec_mono (Steer.stop_encode_ret s) fun _ _ => trivial, Steer.stop_decode_ret⟩
        signed := Steer.total_signed W R D },
    imports R D, fun _ _ _ hm hk => rounds W R D hm hk⟩

end Refine.Stateless
