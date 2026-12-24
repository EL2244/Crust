import Refine.RimeEarned.Proof.Respond.Masked
import Refine.RimeEarned.Proof.Respond.Far
/-! # The calls of respond.rs -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : signer.Signer} {a : Signer}
theorem put_tags_spec (C : Laws φ) (h : IsSigner sx a) (set : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (vw)
    (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 20) :
    respond.put_tags sx set vw out ⦃ r => bytes r.val = bytes out.val ++ a.tags φ set.val (bytes vw.val) ⦄ :=
  Resp.put_tags_spec C h set hq vw out ho
theorem tagged_spec (C : Laws φ) (h : IsSigner sx a) (set : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (vw)
    (tags : Slice U8) (_ht : tags.length = a.g.ρ.tagLen * (a.g.ρ.T - 1)) :
    respond.tagged sx set vw tags ⦃ r => r = true ↔ bytes tags.val = a.expects φ set.val (bytes vw.val) ⦄ :=
  Resp.tagged_spec C h set hq vw tags
theorem respond_room_spec (h : IsRow x ρ) (n : Usize) (hn : n.val ≤ 4) : respond.room x n ⦃ r => r.val ≤ 2 ^ 20 ⦄ :=
  Resp.room_spec h n hn
theorem put_responses_spec (C : Laws φ) (h : IsSigner sx a) (set mirror : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val)
    (hm : set.val + mirror.val = 2 ^ 64 - 1) (vw)
    (share : Slice SignedPoly) {Z} (hZ : Holds a.g.ρ.l share.val Z ∧ Within (256 * a.g.ρ.l) (2 ^ 24) Z)
    (ready : Slice (Option session.Ready)) {f : ℕ → Option Ready}
    (hr : ready.length ≤ 129 ∧ ∀ j (h : j < ready.val.length), Option.Rel (IsReady a.g.ρ) ready.val[j] (f j))
    (list : Slice Usize) (hl : list.length ≤ 4 ∧ ∀ j ∈ nats list.val, j < ready.length ∧ (f j).isSome) (out : alloc.vec.Vec U8)
    (ho : out.length ≤ 2 ^ 16) : respond.put_responses sx set mirror vw share ready list out ⦃ r out' =>
      Gives (fun _ z => bytes out'.val = bytes out.val ++ z) r
        (must .nobody (a.responses φ set.val (bytes vw.val) Z ((nats list.val).map fun j => (j, (f j).getD default)))) ⦄ :=
  Resp.put_responses_spec C h set mirror hq hm vw share hZ ready hr list hl out ho
theorem framed_spec (h : IsRow x g.ρ) (b : Slice U8) : respond.framed x b ⦃ r => r = true ↔ g.Framed (bytes b.val) ⦄ :=
  Resp.framed_spec h b
theorem sum_spec (h : IsRow x g.ρ) (v : Slice (alloc.vec.Vec U8)) (hv : v.length ≤ 17 ∧ ∀ b ∈ owned v.val, g.Framed b) {w u o}
    (hw : IsOffset g.ρ w u o) : respond.sum x v w ⦃ (Option.Rel (fun z Z => z.length = g.ρ.l ∧ AllRed z.val g.ρ.l ∧
      vq z.val g.ρ.l = modq (polys g.ρ.l Z)) · (g.sum u (owned v.val))) ⦄ :=
  Resp.sum_spec h v hv.2 hw
theorem far_spec (C : Laws φ) (h : IsGroup gx g) (commits : Slice (alloc.vec.Vec U8))
    (hc : commits.length = g.ρ.T ∧ ∀ b ∈ owned commits.val, b.length = 128 + g.ρ.K * g.ρ.lenA) (seeds : Slice U8) {low high : Bytes}
    (hs : bytes seeds.val = low ++ high ∧ low.length = 48 * g.ρ.T ∧ high.length = 48 * g.ρ.T) (j : Usize) (hj : j.val < g.ρ.K) {c z}
    (hz : IsBall c z) (v : Slice (alloc.vec.Vec U8)) (hv : v.length = g.ρ.T ∧ ∀ b ∈ owned v.val, g.Framed b) :
    respond.far gx commits seeds j c v ⦃ f => f.val = least (fun l => g.Near φ (owned commits.val)[l - 1]! (part low (48 * (l - 1)) 48)
      (part high (48 * (l - 1)) 48) (l - 1) j.val z (owned v.val)[l - 1]!) g.ρ.T ⦄ :=
  Resp.far_spec C h commits hc seeds hs j hj hz v hv
end Refine.RimeEarned
