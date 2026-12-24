import Sylvanite.Spec.Traced.Final.Complete
import Meta.Simulate
import Meta.Instrument
import Sylvanite.Proof.Leak.Final.Watch
import Sylvanite.Proof.Leak.Final.Matches
import Sylvanite.Proof.Leak.Code.Defs
import Sylvanite.Spec.Traced.Views
import Sylvanite.Proof.Impl.Final.Api
import Sylvanite.Proof.Math.Leak.Results
/-! What is known of the code over one oracle, and the relations between its objects and those of the specification. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Leak Cost

/-- The verifiers hash only short strings: at most `8 c` for a key, and at most `c` for a request of `lo` to `hi` bytes
under a key below 2^20 bytes. -/
structure Few (cx : params_ctx.Ctx) (lo hi c : ℕ) : Prop where
  any : ∀ O b, Slight (anyTr cx.s.id b O) (c * 8)
  full : ∀ O b r, Slight (fullTr cx.s.id b r O) (c * 8)
  short : ∀ O b r, Slight (shortTr cx.s.id b r O) (c * 8)
  request : ∀ O pk info (req : Str), pk.length < 2 ^ 20 → lo ≤ req.length → req.length ≤ hi →
    Slight (requestTr cx pk info req O) c

variable {𝒪 : Bytes → Block} [Hashing 𝒪]

structure Known (E : Env) (β : Bridge Bytes Block E.Z.Q E.Z.R) (n : Api.Sizes) (L : E.N.Shows) (c : ℕ) :
    Prop where
  facts : Facts E β n
  ok : L.Ok
  core : LeakCode.CoreShows E L
  api : LeakCode.ApiShows E.cx
  wide : num(digestWords) < E.P.N
  all : ∀ O', ∃ E' : @Env O' (.oracle O'), cxOf E' = E.cx
  total : ∀ O', @Api.Total O' (.oracle O') E.cx.s.id
  few : Few E.cx n.minReq n.maxReq c

variable (E : Env)

/-- The specification with the leakage of Spec/Leak. -/
noncomputable abbrev specL (β : Bridge Bytes Block E.Z.Q E.Z.R) (L : E.N.Shows)
    (Good : E.P.PkWit → Prop) :=
  scheme E.codec (Leak.parties L E.codec) Good β

def SkT (a : api.Server) (b : (E.S.ServerKey × Bytes) × Bytes) : Prop :=
  SkRel E a b.1 ∧ b.2 = E.codec.pk (b.1.1.pk, b.1.1.π)

def CkT (a : api.PublicKey) (b : E.S.ClientKey) : Prop :=
  CkRel E a b ∧ shapePublic a = shapePublic ⟨E.cx, key₀ E.cx E.P⟩

def StT (a : api.PublicKey × api.Session) (b : Option E.S.ClientState × Mark) : Prop :=
  StRel E a b.1 ∧ shapePublic a.1 = shapePublic ⟨E.cx, key₀ E.cx E.P⟩ ∧
    shapeSession a.2 = shapeSession (session₀ E.cx E.P b.2)

/-- Blind on a given seed. -/
noncomputable def bodyL (β : Bridge Bytes Block E.Z.Q E.Z.R) (L : E.N.Shows) (k : E.S.ClientKey) (t : Bytes)
    (xs : List Bytes) (rnd : Bytes) : Leak.Shown × Option (Bytes × Option E.S.ClientState) :=
  (Function.partialInv encD rnd).elim ((0, []), none) fun d =>
    ((Leak.blind L E.codec k t xs d).val (β.typedFn 𝒪)).elim ((0, []), none)
      (Prod.map id (Option.map (Prod.map id some)))

end Sylvanite.Impl.Code
