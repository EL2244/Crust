import LedgerRules.DefaultMemo
/-! Disclosure with delivery: the payer also tells the KEM coin; the reader holds the address string. -/
namespace LedgerRules.ChainCircuits.DefaultFormat
open PS
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (V : Vs W)
/-- low half of word 0, ciphertext and k, from address and coin -/
def wrapTo (h : Hd W) (a : Adr W) (m : W) : Nat × List W × W := match V with
  | .inl X => let c := X.enc a.ek.tail m; let k := pad o 5 0 [c.2, o.H DomainTagNumber.se a.ek.tail, o.H DomainTagNumber.sc c.1]; (X.half o k 0 a.j, c.1, k)
  | .inr X => let m := X.mu m; let c := X.wrap a.j a.ek.tail m (X.lab o h); (c.1, c.2, X.ks o m (X.lab o h) a.j a.ek.tail c.2)
/-- the payee's reading of entry i, run by anyone -/
def arrives (b : Body W) (i : Nat) (a : Adr W) (m : W) : Option (Got W) := do
  let e ← ent o V.s b i; let c := wrapTo o V b.toHd a m; let g ← b.pairs[V.s.plc o c.2.2 e]?; let h := hr o a.ek a.pk
  guard (P.off (.slot 108) || e != [] && V.s.un (e.headD m) % 2 ^ 128 == c.1 && V.s.ct e == c.2.1 && V.s.pkIn o c.2.2 g.1 e == a.pk)
  V.s.opn o P b.pairs (V.s.rOf o c.2.2 g.1 e) e fun j cm => if P.off (.slot 98) || j == a.j && cm == g.1 then some (a.pk, h) else none
/-- the coin, from ovk and the body -/
def coinOf (ovk : W) (b : Body W) (i : Nat) : Option W := do
  let e ← ent o V.s b i; let g ← V.s.out o P ovk b.pairs e; let p := V.s.plc o (V.s.xor (e.getD 2 ovk) (pad o 1 0 [ovk, o.H DomainTagNumber.sc (V.s.ct e)])) e
  pure (match V with | .inl _ => o.H DomainTagNumber.sm [ovk, g.fp, g.nt.cm o, o.num p] | .inr X => o.H DomainTagNumber.sm [ovk, X.lab o b.toHd, g.fp, g.nt.cm o, o.num p])
end LedgerRules.ChainCircuits.DefaultFormat
