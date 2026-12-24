import Sylvanite.Spec.Code.Pw.WorksHarden
import Sylvanite.Proof.Impl.Pw.Restart
import Sylvanite.Proof.Impl.Pw.LimitPlay
import Sylvanite.Proof.Impl.Pw.HardenPlays
/-!
For the hardening story told by code/pw: `web_is`, that `web` of a tenant, short keys, a stretch and a decoy meets
`WebIs`.
-/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.HardenWorks
open Sylvanite.Pw Sylvanite.Pw.Login HardenPlay

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)
  {rates : Array quota.Rate 2#usize} {tenant account : Bytes} {keys : List (Key SK)}
  (ht : tenant.length < 2 ^ 20)
include ht

omit H in
theorem web_is {k : Key K} {l c decoy} (hk : ∀ x ∈ k :: l, x.1.length < 2 ^ 20) (hl : l.length ≤ 1) (hc : c.ok)
    (hd : decoy.length < 2 ^ 20) : WebIs (web tenant (k :: l) c decoy) ⟨tenant, k, l, c, decoy⟩ := by
  obtain ⟨h1, h2, h3⟩ := Stretch.ok_lt hc
  refine ⟨bV_buf (lt32 ht), ?_, by simp only [web, stretchV, u32_val h1, u32_val h2, u32_val h3], bV_buf (lt32 hd),
    (length_buf (lt32 hd)).trans_lt hd⟩
  rw [web, vecOf_val (by simp; omega)]
  exact keysV_named fun x hx => lt32 (hk x hx)

end Sylvanite.Impl.Pw.HardenWorks
