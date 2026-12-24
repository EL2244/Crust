import LedgerRules.PrivacyReorderArchive
import LedgerRules.OrderTransport
import LedgerRules.ConsensusNaturality
import LedgerRules.DesignLaws
/-! What the privacy proofs ask of a history slot. -/
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
/-- a slot whose nullifier is nfOf and whose root reads no order (hGap and hQuad are their own normal forms, by rfl) -/
@[reducible] def nrm (P : Par) (Hs : Hist) : Hist := { Hs with Nf := fun A => nfOf P A, root := fun o s => Hs.root (reO o fun _ _ => false) s }
def designH (P : Par) (Hs : Hist) : Design := fun _ _ o => core o P (nrm P Hs) fun _ => 0
abbrev OrdC := {W : Type} → Ops W → Prop
/-- Ok: the class of orders (and hashes) under which the builder answers alike; only Rerun reads it. -/
structure Law1 (P : Par) (H : Hist) (Ok : OrdC) : Type 1 where
  sound : ∀ {W} [DecidableEq W] (o : Ops W), Gap.Ord o.lt → Safe.NumInj o → Sound o P H
  pub : ∀ {W} [DecidableEq W] {o : Ops W}, PubLaw o P H
  nat : H.Nat
  doc : ∀ {W}, Laws.Inj (H.doc (W := W))
  map : {A B : Type} → (A → B) → H.S A → H.S B
  map_doc : ∀ {A B} (f : A → B) s, H.doc (map f s) = dmap f (H.doc s)
  map_init : ∀ {A B} (f : A → B), map f H.init = H.init
  step_nat : ∀ {W W'} [DecidableEq W] [DecidableEq W'] {o : Ops W} {o' : Ops W'} {f}, OH o o' f → ∀ s t v,
    H.step o' (map f s) t (mapV f v) = (H.step o s t v).map (map f)
  root_nat : ∀ {W W'} [DecidableEq W] [DecidableEq W'] {o : Ops W} {o' : Ops W'} {f}, OH o o' f → ∀ s, H.root o' (map f s) = f (H.root o s)
  step_perm : ∀ {W} [DecidableEq W] {o : Ops W} (l) {s t v v' s1}, v.pairs ~ v'.pairs → H.step o s t v = .ok s1 → ∃ s2, H.step (reO o l) s t v' = .ok s2
  step_re : ∀ {W} [DecidableEq W] {o : Ops W} {l Q}, Agree Q o.lt l → ∀ {s t} {v : View W}, AllQ Q (H.doc s).words →
    (∀ g ∈ v.pairs, Q g.2.1 ∧ Q g.2.2) → H.step (reO o l) s t v = H.step o s t v
  chk_re : ∀ {W} [DecidableEq W] {o : Ops W} {l Q}, Agree Q o.lt l → Closed o Q → ∀ hr x ps {rs : Rows W}, RowsQ Q rs →
    H.chk (val (reO o l)) hr x ps rs = H.chk (val o) hr x ps rs
  chk_mono : ∀ {W} [DecidableEq W] {o : Ops W} {hr x rs} {ps ps' : Ps W}, F2 (fun p p' => p'.2 = p.2 ∧ (p'.1 = true → p.1 = true)) ps ps' →
    P.ok (H.chk (val o) hr x ps rs) = true → P.ok (H.chk (val o) hr x ps' rs) = true
  build_re : ∀ {W} [DecidableEq W] {o : Ops W} {l Q}, Agree Q o.lt l → Closed o Q → Gap.Ord o.lt → Gap.Ord l → Ok o → Ok (reO o l) →
    ∀ {vs ps rows}, ViewQ Q vs → H.build o vs ps = some rows → ∃ rows', H.build (reO o l) vs ps = some rows'
  build_ok : ∀ {W} [DecidableEq W] {o : Ops W}, Gap.Ord o.lt → Safe.NumInj o → ∀ {vs s ps rows}, Run o P H vs s → ps.length = P.C →
    (∀ p ∈ ps, p.1 = true → p.2.2.toNat ≤ P.x vs.length + 1) → H.build o vs ps = some rows → (∀ v ∈ vs, v.pairs.length ≤ P.room) →
    HistOk o P H s (P.x vs.length) ps rows
abbrev PLaw (P : Par) (Hs : Hist) (Ok : OrdC) := Law1 P (nrm P Hs) Ok
end LedgerRules.PassiveSlot
