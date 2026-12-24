import WordProgramProof.WitnessLedger
/-! SafeE when no row holds the ask of a shut device on a word that the device never signed: a shut device has PRESSED. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List TowerProofs.SlotPrograms
variable [DialE] (net : UInt64) (chid : W4) {o : Ops W4} {P : Par} {Hs : Hist} (r d : Nat) (F : Fam o P Hs) {β : Type} (G : β → W4) (enc : Call W4 → β) (X : List UE) (B : List (Call W4)) (ch : List (Blk W4 × List (Mt W4))) (h : Hon W4) (as : List (W4 × W4))
variable (o P Hs) in
/-- under each shown nullifier of an honest note, max(1, t) places: if the member's ask is in `as`, its device ran on this bundle, agrees and lists the note -/
def Hon.SafeT (J : Nat) : Prop := Words o P Hs (fun _ => True) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true →
    MetE x.2 fun k => k ∈ as.map (tkOf net chid) → ∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true
/-- EndE with SafeT -/
def EndT : Prop := let J := P.x ch.length + 2; let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ h.callsE d F J as)
  OrBreak (fun l => decW (sha l)) (shaL net chid) (H3 net chid) .z (h.runs.map fun r => sC net chid o (cellQ o P r.2.2)) X (ce3 net chid o)
    (OrBreak G enc o.H (zero o) (clear2 F ch) X (ce2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (ce1 net chid r d F)
      ((∃ Sg, WitClean F.boxed Sg ch (C ++ X.flatMap (ce1 net chid r d F)) (clear2 F ch ++ X.flatMap (ce2 F))) ∧ h.SafeT net chid o P Hs ch as J)))
variable {net chid r d F G enc X B ch h as}
theorem EndE.theft (e : EndE net chid r d F G enc X B ch h as) (u : ∀ z, ∀ a ∈ as, RowOn r X z a → ∃ q ∈ h.runs, q.1.2 = tkOf net chid a ∧ q.2.2.tau = none ∧ sOf net chid o (cellQ o P q.2.2) = sOf net chid o z) :
    EndT net chid r d F G enc X B ch h as := OrBreak.imp e (·.imp (·.imp (·.imp_right fun s => ⟨s.1, fun x m l b mb g mg v => have ⟨_, _, t⟩ := s.2 x m l b mb g mg v; t.imp fun _ ⟨⟨_, y, _, z⟩, p⟩ n =>
      have ⟨a, i, j⟩ := mem_map.1 n; p.resolve_right fun p => have ⟨q, q1, q2, q3, q4⟩ := u _ a i (z a i j ▸ y); p q q1 (q2.trans j) q3 q4⟩)))
end LedgerRules.Safe
