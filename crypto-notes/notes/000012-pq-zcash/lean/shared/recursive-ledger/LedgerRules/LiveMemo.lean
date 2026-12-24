import LedgerRules.LiveAcct
/-! What a payment protocol may set around Build: the change's rcm before close, memo and lane digest after it. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Au : Auth} {ks nk x} {q : Req (Note W) W} {rg}
theorem Drafted.rc {d : Draft W} (h : Drafted o P ks nk x q d rg) (r) : Drafted o P ks nk x q { d with rc := r } rg :=
  { h with ok := { h.ok with } }
theorem Built.withMemo {ck p all f} (b : Built o P Au ks nk x q ck p all f rg) (memo lane) (l : memo.length < 65536) :
    Built o P Au ks nk x { q with memo } ck (p.withMemo memo lane) all f rg :=
  { b with hd := ⟨b.hd.1, rfl, b.hd.2.2⟩, ok := b.ok.withMemo memo lane l }
end LedgerRules.ChainCircuits
