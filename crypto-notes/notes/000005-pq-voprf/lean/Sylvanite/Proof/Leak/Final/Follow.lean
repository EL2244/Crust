import Sylvanite.Proof.Leak.Final.Again
import Sylvanite.Spec.Traced.Final.Mode
import Sylvanite.Proof.Impl.Final.Options
import Sylvanite.Proof.Leak.Twins
import Sylvanite.Proof.Leak.TwinSponge
import Sylvanite.Proof.Impl.ApiCommon
/-! The API over src/sponge.rs follows the API over the oracle that the sponge computes. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Leak Leak.Of.sylvanite_core

section
variable {α β : Type} {m m' : Result α} {x x' : Out α} {t t' : Trace}

theorem Same.post (h : Same m t m' t') (g : α → Result β) : Same (Std.bind m g) t (Std.bind m' g) t' :=
  fun b e _ => by
    obtain ⟨a, ha, -⟩ := bind_eq_ok (show m' >>= g = _ from e)
    have := h.of ha
    exact ⟨b, by rw [this.1, ← ha]; exact e, rfl, by rw [this.2]⟩

theorem Same.mapOk (h : Same x t x' t') (f : α → β) : Same (mapOk f x) t (mapOk f x') t' := h.post _

theorem Same.then {k k' : core.result.Result α error.ApiError → Result β} {u u'} (h : Same x t x' t')
    (ok : ∀ a, Same (k (.Ok a)) (u a) (k' (.Ok a)) (u' a)) (err : ∀ e, k (.Err e) = k' (.Err e)) :
    Same (Std.bind x k) (thenTr t x u) (Std.bind x' k') (thenTr t' x' u') :=
  Tw.bindEq h fun | .Ok a => ok a | .Err e => err e ▸ .refl _ _

theorem Same.andThen {f f' : α → Out β} {u u'} (h : Same x t x' t') (ok : ∀ a, Same (f a) (u a) (f' a) (u' a)) :
    Same (andThen x f) (thenTr t x u) (andThen x' f') (thenTr t' x' u') := h.then ok fun _ => rfl
end

variable {f : KState → KState} {P : Permuting f} {d : PermTr} (h : Paced f P d) (id : U8) (twice : Bool)

include h in
open Twin.runs.sylvanite_core.api in
theorem follows : Follows (c := @apiCalls _ (.oracle (spongeBlock f)) id twice)
    { @apiCalls _ (@Hashing.sponge f P) id twice with }
    (tracesOn (@Hashing.sponge f P) (@Hasher.sponge_rs.tr P.toPerm d) id twice)
    (tracesOn (.oracle _) spongeTr id twice) :=
  let p := Twin.sponge h
  have load := fun (k : api.Server) {β} (g : api.Server → β) => Tw.bindEq (.refl k.to_bytes (api.Server.to_bytes.tr k))
    fun sk => Same.mapOk (Server.load p id sk.deref) g
  { derive := funext₂ fun a b => by
      obtain ⟨_, e, -⟩ := WP.spec_imp_exists
        (@Api.Common.deriveSeed _ (.oracle (spongeBlock f)) (@Api.api_common _ (.oracle _)) id a b)
      exact congrArg (mapOk _) ((Same.of (derive_seed p id a b) e).1.trans e.symm)
    shorten x := fun a e _ => ⟨a, (Same.of (Same.mapOk (PublicKey.shorten p id x) _) e).1, rfl, rfl⟩
    generate s := by
      dsimp only [tracesOn, withDigest]; split
      · cases twice
        exacts [Same.andThen (Server.generate p id _) fun k => load k.1 _,
          Same.andThen (Server.from_seed p id _) fun k => load k.1 _]
      · exact .refl _ _
    blindEval k x y := Same.mapOk (Server.blind_evaluate p k y x) _
    evaluate k x y := Same.mapOk (Server.evaluate p k y x) _
    verify k x y z := Same.then (.refl _ _) (fun ev => Evaluator.verify p ev y x z) fun _ => rfl
    upkeep k := by
      have := Same.andThen (Tw.bindEq (.refl k.to_bytes (api.Server.to_bytes.tr k)) fun sk => Server.load p id sk.deref)
        fun srv => Same.andThen (.refl (evaluator id srv) (Tr.seq (api.Server.evaluation_key.tr srv)
          srv.evaluation_key fun ek => api.Evaluator.load.tr id ek.deref))
          fun _ => Same.mapOk (Server.public_key p srv) (bytesV ·.val)
      have e : ∀ {α β γ : Type} (m : Result α) (k : α → Out β) (g : β → Out γ),
          andThen (Bind.bind (m := Result) m k) g = Std.bind m fun a => andThen (k a) g := fun m _ _ => bind_assoc m ..
      rw [e, e] at this
      exact this
    validate x
      | none => PublicKey.validate_any p id x
      | some r => Same.andThen (.refl _ _) (PublicKey.validate p id x)
    stored x r := Same.andThen (.refl _ _) (PublicKey.from_short p id x)
    blind k x y r := by
      dsimp only [tracesOn, withDigest]; split
      exacts [Same.mapOk (PublicKey.blind p k y x _) _, .refl _ _]
    finalize s r := Same.post (PublicKey.finalize p s.1 s.2 r) _ }

section
variable {α : Type} {x x' : Out α} {t t' : Trace}
theorem Same.kinds (h : Same x t x' t') (p) : Same (kinds p x) t (kinds p x') t' := h.post _

theorem Same.afterKinds {β p} {f f' : α → Out β} {u u'} (ok : ∀ a, Same (f a) (u a) (f' a) (u' a)) :
    Same (Code.andThen (Code.kinds p x) f) (thenTr t x u) (Code.andThen (Code.kinds p x) f') (thenTr t x u') :=
  fun b e => by
    obtain ⟨z, ez, -⟩ := bind_inv' e
    rw [ez.trans (kinds_inv ez).symm] at e ⊢
    exact Same.andThen (.refl x t) ok b e

theorem Same.cast {β} {y z y' z' : Result β} (h : Same z t z' t') (e : y = z) (e' : y' = z') : Same y t y' t' :=
  e ▸ e' ▸ h

theorem andThen_bind {β γ} (m : Result α) (k : α → Out β) (g : β → Out γ) :
    andThen (Std.bind m k) g = Std.bind m fun a => andThen (k a) g := bind_assoc m ..

theorem andThen_assoc {β γ} (x : Out α) (k : α → Out β) (g : β → Out γ) :
    andThen (andThen x k) g = andThen x fun a => andThen (k a) g :=
  (andThen_bind ..).trans (congrArg _ (funext fun | .Ok _ => rfl | .Err _ => andThen_err ..))
end

section
variable {O : Bytes → Block} [Hashing O] (id : U8) (m : Mode)

theorem generate_eq (s) : (apiMode id m).generate s = kinds (· matches .KeyGen)
    (andThen ((apiCalls id m.twice).generate s) fun k =>
      Std.bind (if m.check then .ok k.1 else api.Server.skip_fault_check k.1) fun srv => .ok (.Ok (srv, k.2))) := by
  dsimp only [withDigest, Mode.options]
  congr 1
  split
  · cases m.twice <;> simp only [made, andThen_assoc, andThen_bind, mapOk, andThen_ok, if_true, if_false,
      Bool.false_eq_true] <;> rfl
  · exact (andThen_err ..).symm

theorem upkeep_eq (k) : (apiMode id m).upkeep k = andThen (rekeyed id k) fun pk =>
    andThen (api.Server.check_public_key k pk.deref) fun _ => Std.bind (api.Server.key_ref k) fun r =>
      andThen (withDigest (seedIn k) (api.Server.from_seed_expecting id · r)) fun o =>
        if bytesV o.2.val = bytesV pk.val then .ok (.Ok (bytesV pk.val)) else .fail .panic := by
  simp only [rekeyed, andThen_assoc, andThen_bind, mapOk, andThen_ok]
end

include h in
open Twin.runs.sylvanite_core.api in
theorem followsIn (m : Mode) : Follows (c := @apiMode _ (.oracle (spongeBlock f)) id m)
    { @apiMode _ (@Hashing.sponge f P) id m with }
    (modeTraces (@Hashing.sponge f P) (@Hasher.sponge_rs.tr P.toPerm d) id m)
    (modeTraces (.oracle _) spongeTr id m) :=
  let p := Twin.sponge h
  have old := follows h id m.twice
  { derive := congrArg (fun g a b => kinds (fun _ => false) (g a b)) old.derive
    shorten := old.shorten
    generate s := Same.cast (Same.kinds (Same.andThen (old.generate s) fun _ => .refl _ _) _)
      (@generate_eq _ (@Hashing.sponge f P) id m s) (@generate_eq _ (.oracle _) id m s)
    blindEval k x y := (old.blindEval k x y).kinds _
    evaluate k x y := Same.kinds (Tw.ite
      (Same.andThen (.refl _ _) fun ev => Same.mapOk (Evaluator.evaluate p ev y x) _) (old.evaluate k x y)) _
    verify := old.verify
    upkeep k := by
      refine Same.cast ?_ (@upkeep_eq _ (@Hashing.sponge f P) id m k) (@upkeep_eq _ (.oracle _) id m k)
      have := Same.andThen (Tw.bindEq (.refl k.to_bytes (api.Server.to_bytes.tr k)) fun sk => Server.load p id sk.deref)
        fun srv => Same.andThen (.refl (evaluator id srv) (Tr.seq (api.Server.evaluation_key.tr srv)
          srv.evaluation_key fun ek => api.Evaluator.load.tr id ek.deref))
          fun _ => Server.public_key p srv
      refine Same.andThen (this.cast (andThen_bind ..).symm (andThen_bind ..).symm) fun pk => Same.andThen (Server.check_public_key p k pk.deref) fun _ =>
        Tw.bindEq (.refl _ _) fun r => Same.post ?_ _
      dsimp only [withDigest]; split
      exacts [Server.from_seed_expecting p id _ r, .refl _ _]
    validate x
      | none => (old.validate x none).kinds _
      | some r => Same.afterKinds fun q => Same.kinds (PublicKey.validate p id x q) _
    stored x r := Same.afterKinds fun q => Same.kinds (PublicKey.from_short p id x q) _
    blind k x y r := Tw.ite
      (Same.kinds (Tw.bindEq (.refl _ _) fun b => Tw.ite (old.blind k x y r) (.refl _ _)) _) ((old.blind k x y r).kinds _)
    finalize s r := Same.post (Tw.ite (Same.post (PublicKey.finalize_one p s.1 s.2 r) _) (old.finalize s r)) _ }

end Sylvanite.Impl.Code
