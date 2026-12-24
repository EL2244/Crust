import ByteInstance.WordsBlake3
import LedgerRules.QuadSlotBytes
import LedgerRules.WireOrder
import LedgerRules.StampNode
import LedgerRules.EffectingWord
import LedgerRules.RelayDry
import LedgerRules.WireForms
/-! History instances with their row service. A row is cut in two: what a server answers for (file, word),
    and what the host adds. The output of build is advice that R tests. -/
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits
abbrev Rw := Row W U Bool
/-- data of a closed file: sorted words, leaves, root or link below, levels -/
structure FileD where (ks lv : List W) (r : W) (w : Nat) (sq : Array W := #[]) (up : Array (Array W) := #[])
structure HistN where
  hs : Hist
  win : {X : Type} → hs.S X → Win X
  two : Bool
  room : Nat
  pooled : Bool
  view : W → List W → Option (hs.S W) := fun _ _ => none  -- a light host's state: link in force, words of own bundles
  cut : Option (Nat × Nat) := none            -- rows that stay in V, depth; the rest go to the child
  file : List FileD → List W → FileD          -- files below (oldest first), the set
  row : FileD → W → Option Rw
  /-- index, file roots, answers, positions -/
  asm : Nat → List W → (Nat → W → Option Rw) → List (Bool × W × U) → Option (List Rw)
variable (o : Ops W) (P : Par)
def histGap (two : Bool) (K : Nat) : HistN where
  hs := hGap P two K; win := id; two := two; room := K; pooled := true
  file fs l := { ks := sortW o l, lv := gapLeaves o l, r := fileRoot o P l, w := fs.length }
  row f x := do let gs := gaps o f.ks; let j ← gs.findIdx? (inGap o x); let g ← gs[j]?; pure ⟨[g.1, g.2], [], [], pathOf o DomainTagNumber.hn P.dF f.lv j⟩
  asm x rts get ps := do
    let rs ← (ps.zipIdx.flatMap fun (p, i) => if p.1 then (reads two p.2.2.toNat x).map (i, p.2, ·) else []).mapM fun (i, p, w) =>
      (get w (nfOf P (val o) p.1 (.ofNat w))).map fun r => (⟨r.ws ++ [p.1], [], r.ws.map (· == .z) ++ [decide (two ∧ p.2.toNat < w ∧ w % 2 = 1)] ++
        (List.range P.C).map (· == i), r.path ++ pathOf o DomainTagNumber.hn (P.dH - P.lgE) (rts.take (x - two.toNat)) w⟩ : Rw)
    guard (rs.length ≤ K)
    pure (rs ++ .replicate (K - rs.length) ⟨[.z, .z, .z], [], .replicate (3 + P.C) false, .replicate (P.dF + (P.dH - P.lgE)) (false, .z)⟩)
/-- the file hash: one call of the 12-round Keccak permutation, as in TurboSHAKE -/
def p12C (l : List UInt64) : W := QuadByteHash.p12 l
def FileD.node (f : FileD) (l p : Nat) : W := (f.up.getD l #[]).getD p .z
def FileD.at (f : FileD) (i : Nat) : Rw := ⟨f.r :: four (f.sq.getD · (oneQuad (val o))) (3 * (i / 3)) ++
  (List.range f.up.size).flatMap fun l => four (f.node l) (4 * (i / 3 / 4 ^ l / 4)), [.ofNat i], [], []⟩
def histQuad (two cv : Bool) (d m R : Nat) : HistN where
  cut := if cv then some (m + P.C, d) else none
  hs := hQuad P two cv d m R; win := (·.1); two := two; room := R; pooled := true
  file fs l := let ks := sortW o l; let sq := (W4.z :: ks).toArray; let q := ks.length / 3; let lo := nxt two fs.length
    let l0 := (Array.range (q + 1)).map fun p => o.H DomainTagNumber.leaf (four (sq.getD · (oneQuad (val o))) (3 * p))
    { ks, lv := [], w := fs.length, sq
      up := (List.range (depQuad ks)).foldl (fun (u : Array (Array W)) l => let b := u.back!
        u.push ((Array.range (q / 4 ^ (l + 1) + 1)).map fun p => o.H DomainTagNumber.quad (four (b.getD · .z) (4 * p)))) #[l0]
      r := if lo = 0 then .z else (fs[lo - 1]?.map fun f =>
        linkQuad (val o) f.r (.ofNat f.w) (.ofNat (nxt two f.w)) (four (f.node (f.up.size - 1)) 0)).getD .z }
  row f g := let i := (f.ks.takeWhile (o.lt · g)).length; let sq := (f.sq.getD · (oneQuad (val o)))
    if o.lt (sq i) g ∧ o.lt g (sq (i + 1)) then some (f.at o i) else none
  view hr l := some (⟨l, l, l, [], []⟩, ⟨none, none, some hr⟩)
  asm x _ get ps := do
    let n := x - two.toNat
    let rs ← (ps.zipIdx.flatMap fun (p, j) => if p.1 then (reads two p.2.2.toNat x).reverse.map (p.2, j, ·) else []).mapM fun (p, j, w) =>
      (get w (nfOf P (val o) p.1 (.ofNat w))).map fun r => let i := r.ns.headD 0
        Served.row ⟨r.ws.headD .z, .ofNat w, .ofNat (nxt two w), i / 3, i % 3, r.ws.tail⟩ d m (kaOf (val o) cv p.1) (w + 1 < n)
          (if nxt two w ≤ p.2.toNat then some j else none)
    guard (rs.length ≤ R)
    pure ((List.range m).map (portQuad o two cv n ps) ++ ps.zipIdx.map (fun y => ⟨[], [], (List.range m).map fun j => owesQuad n y.1 && j == y.2, []⟩) ++
      rs ++ .replicate (R - rs.length) (idleQuad o d m))
variable (H : HistN)
def HistN.files0 (vs : List (View W)) : List FileD :=
  (List.range (P.x vs.length - H.two.toNat)).foldl (fun fs w => fs ++ [H.file fs (setOf P H.two vs w)]) []
def HistN.files (vs : List (View W)) : List FileD := H.files0 P vs
def HistN.buildM (_P : Par) (H : HistN) {X : Type} [DecidableEq X] (o : Ops X) (vs : List (View X)) (ps : List (Bool × X × U)) :
  Option (List (Row X U Bool)) := H.hs.build o vs ps
/-- equal to hs -/
@[reducible] def HistN.hsM : Hist := { H.hs with build := H.buildM P }
end WalletNet
