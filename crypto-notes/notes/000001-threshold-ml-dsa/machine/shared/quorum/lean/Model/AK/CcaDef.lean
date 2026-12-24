import Model.AK.KemA
/-! The adversary against IND-CCA from an adversary against the KEM with openings. -/
namespace E2E.AK.Cca
open MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

abbrev KS (K : Kem1) := RO.KSt K.toKem × Option Party
def newKey (s : RO.KSt K.toKem) (p : Party) (x : K.EK × K.DK) : RO.KSt K.toKem := { s with keys := upd s.keys p (some x), nk := s.nk + 1 }
def bump (s : RO.KSt K.toKem) (p : Party) : RO.KSt K.toKem := { s with cnt := upd s.cnt p (s.cnt p + 1) }
/-- The key of p. Key number u comes from g, and its holder is noted. -/
noncomputable def keyAt (g : Dist (K.EK × K.DK)) (nk u : Nat) (s : KS K) (p : Party) : Dist (KS K × (K.EK × K.DK)) :=
  match s.1.keys p with
  | some x => .pure (s, x)
  | none => if nk ≤ s.1.nk then .zero else if s.2 = none ∧ s.1.nk = u then g.map fun x => ((newKey s.1 p x, some p), x)
      else K.gen.map fun x => ((newKey s.1 p x, s.2), x)
/-- on: the challenge has been handed out. It does not stand in shut. -/
structure CS (K : Kem1) where
  k : KS K := ({}, none)
  shut : List (Made K) := []
  corrupted : List Party := []
  on : Bool := false
variable (nk cm u t : Nat) (ek : K.EK) (ct : K.CT)
noncomputable def serve (s : CS K) (q : OQ K) : Prog K.CT Ky (OA K × CS K) :=
  let key := fun p (f : KS K → K.EK × K.DK → Prog K.CT Ky (OA K × CS K)) =>
    Prog.coin (keyAt (K.gen.map fun x => (ek, x.2)) nk u s.k p) fun r => f r.1 r.2
  match q with
  | .ek p => key p fun y x => .ret (.ek x.1, { s with k := y })
  | .enc p => key p fun y x => if cm ≤ y.1.cnt p then Prog.fail else
      if y.2 = some p ∧ y.1.cnt p = t then .ret (.ct x.1 ct none, { s with k := (bump y.1 p, y.2), on := true }) else
      .coin (unifT Ky) fun m => let e : Made K := ⟨p, (K.encI x.1 m).1, m, (K.encI x.1 m).2⟩
        .ret (if p ∈ s.corrupted then (.ct x.1 e.ct (some e), { s with k := (bump y.1 p, y.2) })
          else (.ct x.1 e.ct none, { s with k := (bump y.1 p, y.2), shut := e :: s.shut }))
  | .dec p c => key p fun y x =>
      if (s.on ∧ y.2 = some p ∧ c = ct) ∨ ∃ e ∈ s.shut, e.p = p ∧ e.ct = c then .ret (.ok, { s with k := y })
      else if y.2 = some p then .ask c fun k => .ret (.key k, { s with k := y }) else .ret (.key (K.dec x.2 c), { s with k := y })
  | .test .. => .ret (.ok, s)
  | .corruption p cs => key p fun y x => let z := s.shut.partition fun e => e.p = p ∨ e.ct ∈ cs
      .ret (.opened x.1 x.2 z.1, { s with k := y, shut := z.2, corrupted := p :: s.corrupted })
def Names (k : Ky) : OQ K → Prop | .test _ v => bytesOf k = v | _ => False
/-- It says real when a test names the key of the challenge. -/
noncomputable def play (k : Ky) : Prog (OQ K) (OA K) Unit → CS K → Prog K.CT Ky Bool
  | .ret _, _ => .ret false
  | .coin d f, s => .coin d fun b => play k (f b) s
  | .ask q f, s => if Names k q then .ret true else (serve nk cm u t ek ct s q).bind fun r => play k (f r.1) r.2
end E2E.AK.Cca

noncomputable def E2E.AK.ccaA {K : E2E.RO.Kem1} (nk cm : Nat) (D : Skel.Prog (OQ K) (OA K) Unit) (u t : Nat) (ek : K.EK) (ct : K.CT) (k : Ky) :
    Skel.Prog K.CT Ky Bool := Cca.play nk cm u t ek ct k D {}
