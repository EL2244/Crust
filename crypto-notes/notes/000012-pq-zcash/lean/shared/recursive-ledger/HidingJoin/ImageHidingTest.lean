import TowerBytes.TwoLaneImageTest
import TowerZeroKnowledge.PadCensusTest
/-! The hiding test of an image: on every top the mask has room (lzOK) and the census of pads holds. -/
namespace TowerProofs
open ReferenceVerifier Fmt SliceQuantum
/-- advice: free words, roles, factors, the slot of ra rb = rc -/
abbrev AdZ := (ℕ → Bool) × (ℕ → ℕ) × (ℕ → Option (ℕ × ℕ)) × ℕ
namespace ReferenceVerifier.TopL
variable (t : TopL) (fp : Bool)
/-- the x-slots of the pads, in the order of the run -/
def sl : List ℕ := let f := t.f; let lb := t.lb; let la := t.la
  (PadCensus.tL IndexMaps.ns (9 + f.NT) (klp f) 3 ++ if fp then PadCensus.tT (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) 0 ++ PadCensus.iL (k1L f + k2S f lb) la (f.gg + lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) ++ []
    else PadCensus.iL (k1L f) la (f.gg + lb) (ktL f lb la) (fun k => kpT f 4 (f.gg + k)) ++ []).map (f.padsT t.po).lw
def lzB (s0 : ℕ) : Bool := let f := t.f
  (4 * f.C + f.H < f.nU ∧ 4 ≤ 2 ^ f.gg * shU f ∧ 256 * bmT f + 256 ≤ t.p.k ∧ 68 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu ≤ 192 ∧ IndexMaps.brev f.sp s0 < 2 ^ f.sp) ∧ s0 < 2 ^ f.sp
def zB (z : AdZ) : Bool := t.lzB z.2.2.2 && PadCensus.cenB t.P.z12 t.f.C t.f.H z.1 z.2.1 z.2.2.1 t.f.sp z.2.2.2 (2 ^ (t.lb + 4)) (t.sl fp)
end ReferenceVerifier.TopL
namespace ByteImages.FTwoLanes.Im
variable {σ : Type} (I : Im) (a : ListProofImage.Ad σ)
/-- top i, as ok reads it -/
def tz (i : ℕ) : TopL := I.tl { ren a.VT (a.μ 0) I.R.P with view := a.VT } (a.lv (1 + i)) i
def okZ (z : ℕ → AdZ) : Bool := tasks ((List.range' I.ns (I.nf - I.ns)).map fun i _ => (I.tz a i).zB (I.fp i) (z i))
end ByteImages.FTwoLanes.Im
end TowerProofs
