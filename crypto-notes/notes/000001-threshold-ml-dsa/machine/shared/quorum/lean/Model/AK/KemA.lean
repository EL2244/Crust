import Model.RO.Kem
/-! A KEM with many keys and ciphertexts, where keys and coins can be opened. -/
namespace E2E.AK
open MM Fields Classical Skel E2E E2E.RO
variable (K : Kem1)

abbrev Ky := Fin 32 → Fin 256
structure Made where
  p : Party
  ct : K.CT
  m : Ky
  k : Ky
inductive OQ | ek (p : Party) | enc (p : Party) | dec (p : Party) (c : K.CT) | test (c : K.CT) (k : Bytes) | corruption (p : Party) (cs : List K.CT)
inductive OA | ek (e : K.EK) | ct (e : K.EK) (c : K.CT) (o : Option (Made K)) | key (k : Ky) | ok | won | opened (e : K.EK) (d : K.DK) (l : List (Made K))
structure OSt where
  k : RO.KSt K.toKem := {}
  shut : List (Made K) := []
  corrupted : List Party := []
  tests : List (K.CT × Bytes) := []
  won : Bool := false
/-- won: a ciphertext fails to decapsulate, or the key of a shut one is named. A ciphertext for a corrupted party is open at once. -/
noncomputable def kemO (nk cm : Nat) : Sys (OQ K) (OA K) where
  σ := OSt K
  init := .pure {}
  step s q := let key := fun p (f : RO.KSt K.toKem → K.EK × K.DK → Dist (OA K × OSt K)) => withKey K.toKem nk s.k p f
    match q with
    | .ek p => key p fun t x => .pure (.ek x.1, { s with k := t })
    | .enc p => key p fun t x => if cm ≤ t.cnt p then .zero else (unifT Ky).map fun m =>
        let r := K.encI x.1 m; let e : Made K := ⟨p, r.1, m, r.2⟩; let t := { t with cnt := upd t.cnt p (t.cnt p + 1) }
        if K.dec x.2 r.1 ≠ r.2 ∨ (p ∉ s.corrupted ∧ (r.1, bytesOf r.2) ∈ s.tests) then (.won, { s with won := true })
        else if p ∈ s.corrupted then (.ct x.1 r.1 (some e), { s with k := t }) else (.ct x.1 r.1 none, { s with k := t, shut := e :: s.shut })
    | .dec p c => key p fun t x => .pure (if ∃ e ∈ s.shut, e.p = p ∧ e.ct = c then .ok else .key (K.dec x.2 c), { s with k := t })
    | .test c v => .pure (if ∃ e ∈ s.shut, e.ct = c ∧ bytesOf e.k = v then (.won, { s with won := true }) else (.ok, { s with tests := (c, v) :: s.tests }))
    | .corruption p cs => key p fun t x => let z := s.shut.partition fun e => e.p = p ∨ e.ct ∈ cs
        .pure (.opened x.1 x.2 z.1, { s with k := t, shut := z.2, corrupted := p :: s.corrupted })
noncomputable def advOpen (nk cm : Nat) (D : Prog (OQ K) (OA K) Unit) : Rat := (D.run (kemO K nk cm).step {}).Pr (·.2.won)
variable {K}
def OQ.isTest : OQ K → Nat | .test .. => 1 | _ => 0
def OQ.isUse : OQ K → Nat | .enc _ => 1 | .dec .. => 1 | .corruption .. => 1 | _ => 0

end E2E.AK
