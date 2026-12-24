import Rime.Model.Game
/-! # Key generation as the code runs it, at any setting

This is written after Model.round of Rime/Model/Game.lean at the specification's checks (no checks on zero outputs unless
zeros, and the check on empty deals), for any setting, so that it also reads the open form: there a party keeps no pair keys,
lists no identifiers of them, and lists the identity key of its session key. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Finset Function Common Rime
variable {G : Setting} {T : Signer G}
/-- The identifiers of the pair keys with the parties above i, where the setting has pair keys. -/
def pairIds (i : Party G) (sid : Dig) {γ : Type} (out : List (γ × Dig × Dig)) : Y T (List Dig) :=
  if G.pairs then ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j else pure []
/-- The pair keys of party i, where the setting has them. -/
def pairKeys (i : Party G) (ps : Party G → Dig) : Y T (List Key) :=
  if G.pairs then (others i).mapM fun j => H (.pairKey (ps j)) else pure []
/-- A signature under a party's identity key, as Model.identitySign of Rime/Model/Game.lean gives it: the code does not
verify a signature as it makes it. At the reply to round 2 it verifies its own with the others, where (V3) names those of the other parties alone. -/
def signAs (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.identity.Sig := do
  need (G.W.identity.sign (G.W.identity.gen (← H (.identity seed))).2 (context c) m.bytes rnd)
variable (p : Description G) (seed : Key) (i : Party G)
def roundZ (zeros : Bool) : Run G → Reply G → Y T (Message G × Option (Run G))
  | .one run rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties _) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let vw₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry G := ⟨(G.W.kem.gen (← H (.draw run vw₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    let s ← signAs seed "round" (← H (.round vw₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw run vw₁ .sig))
    pure (.two (m, s), some (.two run rs vw₁ e (m, s)))
  | .two run rs vw₁ e₁ mine, .two e => do
    let pid ← H (.description p); test (e i = mine)
    all (parties _) fun j => do test (G.W.identity.verify (p.keys j) (context "round")
      (← H (.round vw₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
    test (∀ j, G.W.kem.valid (e j).1.ek)
    all (parties _) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
    let vw₂ ← view vw₁ 2 fun j => .two (e j).1
    let (rho, sid) ← H (.rho vw₁ fun j => (e j).1.coin); let A ← expandA rho
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let out ← (above i).mapM fun j => do
      let (enc, key) := G.W.kem.enc (e j).1.ek (← H (.draw run vw₂ (.m (number j) (e j).1.ek)))
      let ps ← H (.pair key vw₂ (number i) (number j) enc); let y ← dealSeeds rs i j; let y' := hide y (← H (.pad ps))
      test (zeros → y = [] ∨ y' ≠ y); pure ((enc, y'), ← H (.tag ps y'), ← H (.give ps))
    let (κ, ks) ← H (.rootKey (← H (.dealDraw rs .root)))
    let ids ← pairIds i sid out
    let img ← if dealtBy i = [] then pure none else do
      let op ← H (.dealDraw rs (.opening vw₂)); let (head, pad) ← H (.image vw₂ i op)
      test (zeros → op ≠ 0 ∧ ∀ k, pad k ≠ 0)
      pure (some (head, List.zipWith Wide.xor (E.map fun y => Wide.of (Common.image A y.2)) (List.ofFn pad)))
    let m : ThirdEntry G := ⟨out.map (·.2.1), ← keyId κ sid i i, ids, if G.pairs then none else some (G.W.identity.gen ks).1, img⟩
    pure (.three m (out.map (·.1)) (E.map (·.1)),
      some (.three run rs vw₁ vw₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .three run rs vw₁ vw₂ e₁ rho sid upper mine, .three e parcel => do
    let pid ← H (.description p)
    test (e i = mine ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ ∀ j, (e j).tags.length = (above j).length ∧
      Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    let dk := (G.W.kem.gen (← H (.draw run vw₁ .kem))).2
    let got ← (below i).mapM fun j => do
      let ps ← H (.pair (G.W.kem.dec dk (parcel j).1) vw₂ (number j) (number i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag ps (parcel j).2)))
      let y := hide (parcel j).2 (← H (.pad ps))
      test ((e₁ j).deal j i = some (← H (.dealDigest pid j i y))); pure (y, ← H (.give ps))
    let vw₃ ← view vw₂ 3 fun j => .three (e j)
    let op ← if dealtBy i = [] then pure none else some <$> H (.dealDraw rs (.opening vw₂))
    pure (.four op, some (.four run rs vw₂ vw₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (upper j))
      (fun j => (got[j.val]?.map (·.1)).getD []) op))
  | .four run rs vw₂ vw₃ rho sid e₃ ps got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties _).mapM fun j => (e j).elim (pure []) fun op => do
      let (head, pad) ← H (.image vw₂ j op); test ((e₃ j).images.map (·.1) = some head); pure (List.ofFn pad)
    let im (C : PieceSet G) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let pub : Public G := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let vw₄ ← view vw₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.description p)) vw₄ (← H (.publicValues pub)))
    let κ ← pairKeys i ps
    let sp ← (held i).mapM fun C => match dealer C with
      | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let sec := flat ((← H (.dealDraw rs .root)) :: κ ++ sp)
    let mac ← H (.mac seed gid (number i) sec); let b : Box := (xorBytes sec (← H (.box seed mac)).bytes, mac)
    discard (load pub i (keys (← unbox seed gid (number i) b))); test (zeros → b.1 ≠ sec)
    pure (.certification vw₄ pub (b, ← signAs seed "certify" (← H (.certify gid (number i) b)) (← H (.draw run vw₄ .sig))), none)
  | _, _ => failure
end Rime.Tie.OpenTie
