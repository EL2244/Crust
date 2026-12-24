import Rime.Witness.Live.Spec
open Common
noncomputable section
namespace Rime.Control
open Classical Finset Function Shared.Games Common Rime.Live
inductive Rule | own | round | coins | deals | tag | di | images | ids | certs | mac | bare | again | away | keys
variable {G : Setting} {T : Signer G} (off : Option Rule)
def loadOff (P : Public G) (i : Party G) (secret : List Key) : Y T (Held G) := do
  let (K, ks) ← H (.rootKey (secret.getD 0 0)); let A ← expandA P.rho
  let k (j : Party G) := if G.pairs ∧ j ≠ i then secret.getD (1 + (others i).idxOf j) 0 else 0
  let seed (C : PieceSet G) := secret.getD (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0
  test (off = some .ids ∨ (← keyId K P.sid i i) = (P.ids i).1 ∧ (¬ G.pairs → (P.ids i).2.2 = some (G.W.identity.gen ks).1))
  if G.pairs then all (others i) fun j => do
    test (off = some .ids ∨ (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (← keyId (k j) P.sid i j))
  let E ← (held i).mapM fun C => piece (seed C) P.sid C
  let E (C : PieceSet G) : Pair := (E[(held i).idxOf C]?.map (·.2)).getD 0
  test (off = some .images ∨ ∀ C ∈ held i, Common.image A (E C) = P.img C)
  test (∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
  pure ⟨⟨i, ks, E⟩, K, k⟩
def checkOff (p : Description G) (r : RecoveryData G) : Y T (Group G) := do
  test (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j)
  let gid ← H (.group (← H (.description p)) r.view (← H (.publicValues r.publicValues)))
  all (parties G) fun j => do
    test (off = some .certs ∨
      G.W.identity.verify (p.keys j) (context "certify") (← H (.certify gid (number j) (r.certifications j).1)).bytes (r.certifications j).2)
  pure ⟨gid, r.publicValues.rho, ← expandA r.publicValues.rho, r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩
def unboxOff (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Y T Bytes := do
  let secret := xorBytes b.1 (← H (.box seed b.2)).bytes
  test (off = some .mac ∨ (← H (.mac seed gid i secret)) = b.2); pure secret
def recoverOff (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T (Group G × Held G) := do
  let g ← checkOff off p r; pure (g, ← loadOff off r.publicValues i (keys (← unboxOff off seed g.gid (number i) (r.certifications i).1)))
def stepOff (p : Description G) (seed : Key) (i : Party G) : Run G → Reply G → Y T (Message G × Option (Run G))
  | .one sigma rs mine, .one e => do
    let pid ← H (.description p)
    test ((off = some .own ∨ e i = mine) ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let V₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry G := ⟨(G.W.kem.gen (← H (.draw sigma V₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    let s ← identitySign seed "round" (← H (.round V₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw sigma V₁ .sig))
    pure (.two (m, s), some (.two sigma rs V₁ e (m, s)))
  | .two sigma rs V₁ e₁ mine, .two e => do
    let pid ← H (.description p); test (off = some .own ∨ e i = mine)
    all (others i) fun j => do test (off = some .round ∨ G.W.identity.verify (p.keys j) (context "round")
      (← H (.round V₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
    test (∀ j, G.W.kem.valid (e j).1.ek)
    all (parties G) fun j => do test (off = some .coins ∨ (← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let (rho, sid) ← H (.rho V₁ fun j => (e j).1.coin); let A ← expandA rho
    let out ← (above i).mapM fun j => do
      let (ct, key) := G.W.kem.enc (e j).1.ek (← H (.draw sigma V₂ (.m (number j) (e j).1.ek)))
      let s ← H (.pair key V₂ (number i) (number j) ct); let y ← dealSeeds rs i j; let x := hide y (← H (.pad s))
      test (y = [] ∨ x ≠ y); pure ((ct, x), ← H (.tag s x), ← H (.give s))
    let (K, ks) ← H (.rootKey (← H (.dealDraw rs .root)))
    let ids ← if G.pairs then ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j else pure []
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let img ← if dealtBy i = [] then pure none else do
      let si ← H (.dealDraw rs (.opening V₂)); let (di, pad) ← H (.image V₂ i si)
      test (off = some .bare ∨ si ≠ 0 ∧ ∀ k, pad k ≠ 0); pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
    let m : ThirdEntry G := ⟨out.map (·.2.1), ← keyId K sid i i, ids, if G.pairs then none else some (G.W.identity.gen ks).1, img⟩
    pure (.three m (out.map (·.1)) (E.map (·.1)),
      some (.three sigma rs V₁ V₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .three sigma rs V₁ V₂ e₁ rho sid mine₀ mine, .three e parcel => do
    let pid ← H (.description p)
    test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧
      (off = some .own ∨ e i = mine))
    let dk := (G.W.kem.gen (← H (.draw sigma V₁ .kem))).2
    let got ← (below i).mapM fun j => do
      let s ← H (.pair (G.W.kem.dec dk (parcel j).1) V₂ (number j) (number i) (parcel j).1)
      test (off = some .tag ∨ (e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
      pure (hide (parcel j).2 (← H (.pad s)), ← H (.give s))
    test (∀ j, Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    all ((below i).zip got) fun (j, x) => do test (off = some .deals ∨ (e₁ j).deal j i = some (← H (.dealDigest pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let si ← if dealtBy i = [] then pure none else some <$> H (.dealDraw rs (.opening V₂))
    pure (.four si, some (.four sigma rs V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si))
  | .four sigma rs V₂ V₃ rho sid e₃ s got mine, .four e => do
    test ((off = some .own ∨ e i = mine) ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties G).mapM fun j => (e j).elim (pure []) fun si => do
      let (di, pad) ← H (.image V₂ j si); test (off = some .di ∨ (e₃ j).images.map (·.1) = some di); pure (List.ofFn pad)
    let im (C : PieceSet G) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let P : Public G := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let V₄ ← view V₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.description p)) V₄ (← H (.publicValues P)))
    let k ← if G.pairs then (others i).mapM fun j => H (.pairKey (s j)) else pure []
    let held ← (held i).mapM fun C => match dealer C with
      | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let secret := flat ((← H (.dealDraw rs .root)) :: k ++ held)
    let mac ← H (.mac seed gid (number i) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
    discard (loadOff off P i (keys (← unboxOff off seed gid (number i) b))); test (b.1 ≠ secret)
    pure (.certification V₄ P (b, ← identitySign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw sigma V₄ .sig))), none)
  | _, _ => failure
def answerOff : (x : Call T) → State T → X T (x.Reply × State T)
  | .name p, s => pure ((), if (off = some .again ∨ s.description = none) ∧ (off = some .away ∨ p ∉ s.away) ∧ Injective p.keys ∧
      (off = some .keys ∨ ∀ i, Honest i → s.vk i = some (p.keys i))
      then { s with description := p } else s)
  | .step m r, s => match s.description, s.runs[m]? with
    | some p, some (i, some a) =>
      (stepOff off p (s.seed i) i a r).run >>= fun o => (·, { s with runs := s.runs.set m (i, o.bind (·.2)) }) <$>
        o.elim (a.spill i r).run fun x => pure (some x.1)
    | _, _ => pure (none, s)
  | .recover i r, s => match s.description with
    | some p => if Honest i then
        (recoverOff off p (s.seed i) i r).run >>= fun o => (fun b => ((o.isSome, b.getD []), { s with signers := s.signers ++ o.toList })) <$>
          o.elim (unboxed p (s.seed i) i r).run fun _ => pure none
      else pure ((false, []), s)
    | none => pure ((false, []), s)
  | x, s => answer x s

abbrev Table (T : Signer G) := (z : Ora T) → z.Ans
inductive Reach (g : Table T) : Play (Call.Reply (T := T)) → State T → Prop
  | start {y} : y ∈ (fixed (V := Two Nothing Ora.Ans) (fun | .inl _ => () | .inr z => g z) ((game T .weak).first ())).support →
      Reach g [] y.2
  | next {l s x r s'} : Reach g l s → (r, s') ∈ (fixed g (answer x s)).support → Reach g (l ++ [⟨x, r⟩]) s'
def Refused (s : State T) : (x : Call T) → x.Reply × State T → Prop
  | .name _, r => r.2 = s | .step .., r => ∃ k x p, r.1 = some (.failed k x p) | .recover .., r => r.1.1 = false
  | _, _ => False
def Sent (l : Play (Call.Reply (T := T))) (m : Message G) : Prop := ∃ k r, ⟨.step k r, some m⟩ ∈ l
def Gets (g : Table T) (f : Forgery G) (s : State T) (b : Bool) : Prop := ∀ c,
  fixed (V := Two Nothing Ora.Ans) (fun | .inl _ => () | .inr z => g z) ((game T c).last f s) = .pure b
variable (g : Table T) (l : Play (Call.Reply (T := T))) (s s' : State T)
def Break : Rule → (x : Call T) → x.Reply → Prop
  | .own, .step m (.one e), r => ∃ i σ rs mine y, s.runs[m]? = some (i, some (.one σ rs mine)) ∧ r = some (.two y) ∧
    g (.h (.entry (.one (e i)))) ≠ g (.h (.entry (.one mine)))
  | .round, .step m (.two e), r => (∃ x q t, r = some (.three x q t)) ∧ ∃ j, Honest j ∧ (∀ a ∈ s.runs, a.1 = j → ∃ σ rs e, a.2 = some (.one σ rs e)) ∧
    ∃ i σ rs V₁ e₁ mine, s.runs[m]? = some (i, some (.two σ rs V₁ e₁ mine)) ∧ ∃ q ∈ s.description, ∀ k, G.W.identity.verify (q.keys k)
      (context "round") (B.bytes (g (.h (.round V₁ 2 (number k) (g (.h (.entry (.two (e k).1)))))))) (e k).2 ↔ k ≠ j
  | .coins, .step .., _ => (∀ pid j, Injective fun c => g (.h (.coin pid j c))) ∧
    ∃ i σ rs V₁ V₂ e rho sid p m i' σ' rs' V₂' rho' sid' p' m', (i, some (.three σ rs V₁ V₂ e rho sid p m)) ∈ s'.runs ∧
      (i', some (.three σ' rs' V₁ V₂' e rho' sid' p' m')) ∈ s'.runs ∧ rho ≠ rho'
  | .deals, .step m _, _ => ∃ i σ rs V₁ V₂ e rho sid p mine V₃ e₃ p' got si j x, ∃ q ∈ s.description,
    s.runs[m]? = some (i, some (.three σ rs V₁ V₂ e rho sid p mine)) ∧
    s'.runs[m]? = some (i, some (.four σ rs V₂ V₃ rho sid e₃ p' got si)) ∧ j < i ∧
    let d := fun x => g (.h (.dealDigest (g (.h (.description q))) j i x)); (e j).deal j i = some (d x) ∧ d (got j) ≠ d x
  | .tag, .step m _, _ => (∀ x, Injective fun p => g (.h (.tag p x))) ∧
    ∃ i σ rs V₂ V₃ rho sid e₃ p got si j σ' rs' V₁ e p' mine, s'.runs[m]? = some (i, some (.four σ rs V₂ V₃ rho sid e₃ p got si)) ∧
      (j, some (.three σ' rs' V₁ V₂ e rho sid p' mine)) ∈ s'.runs ∧ e₃ j = mine ∧ j < i ∧ p j ≠ p' i
  | .di, .step .., r => (∀ V j, Injective fun si => (g (.h (.image V j si))).1) ∧
    ∃ V P y V' P' y', r = some (.certification V P y) ∧ Sent l (.certification V' P' y') ∧ P.ids = P'.ids ∧ P.img ≠ P'.img
  | .images, .step m _, r => ∃ i a V P y, s.runs[m]? = some (i, a) ∧ r = some (.certification V P y) ∧ ∃ C ∈ held i,
    ∀ seed, ∀ o ∈ (fixed g (piece seed P.sid C).run).support, ∀ x ∈ o, Common.image (g (.a P.rho)) x.2 ≠ P.img C
  | .ids, .step m _, r => ∃ i σ rs V₂ V₃ rho sid e₃ p got si V P y j,
    s.runs[m]? = some (i, some (.four σ rs V₂ V₃ rho sid e₃ p got si)) ∧ r = some (.certification V P y) ∧ j < i ∧
    ∀ o ∈ (fixed g (keyId (g (.h (.pairKey (p j)))) sid i j).run).support, (P.ids j).2.1[(above j).idxOf i]? ≠ o
  | .certs, .recover _ d, r => r.1 = true ∧ ∃ j, Honest j ∧ (∀ a ∈ s.runs, a.1 = j → a.2.isSome) ∧ ∃ q ∈ s.description,
    let gid := g (.h (.group (g (.h (.description q))) d.view (g (.h (.publicValues d.publicValues)))))
    ∀ k, G.W.identity.verify (q.keys k) (context "certify") (B.bytes (g (.h (.certify gid (number k) (d.certifications k).1)))) (d.certifications k).2 ↔ k ≠ j
  | .mac, .recover i d, r => r.1 = true ∧ ∃ b y, Sent l (.certification d.view d.publicValues (b, y)) ∧ y = (d.certifications i).2 ∧
    b.2 = (d.certifications i).1.2 ∧ b.1 ≠ (d.certifications i).1.1
  | .bare, .step m _, r => ∃ i σ rs V₁ V₂ e rho sid p x q t, s'.runs[m]? = some (i, some (.three σ rs V₁ V₂ e rho sid p x)) ∧
    r = some (.three x q t) ∧ x.images.isSome ∧ ∃ k, (g (.h (.image V₂ i (g (.h (.dealDraw rs (.opening V₂))))))).2 k = 0
  | .again, .name _, _ => ∃ q ∈ s.description, ∃ i V P b y, Honest i ∧ Sent l (.certification V P (b, y)) ∧
    let x := Call.away i (.reopen (.inl q) V (g (.h (.publicValues P))) (number i) b y)
    (∀ o ∈ (fixed g (answer x s)).support, o.1 = none) ∧ ∀ o ∈ (fixed g (answer x s')).support, o.1 = some (g (.h (.box (s.seed i) b.2)))
  | .away, .name p, _ => s.runs = [] ∧ ∃ f, Gets g f s false ∧ Gets g f s' true ∧ ∀ j, Honest j →
    ∃ x t rnd mac pad, (f.recoveryData.certifications j).1 = (xorBytes x (B.bytes pad) ++ t, mac) ∧
      ⟨.away j (.certify (.inl p) f.recoveryData.view (g (.h (.publicValues f.recoveryData.publicValues))) (number j) x t rnd), some (mac, pad, (f.recoveryData.certifications j).2)⟩ ∈ l
  | .keys, .name p, _ => l = [] ∧ (∀ j, s.vk j ≠ some (p.keys j)) ∧ ∃ f, Gets g f s false ∧ Gets g f s' true
  | _, _, _ => False
def Holds (T : Signer G) (rule : Rule) : Prop := ∃ g : Table T, (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s x r s',
  Reach g l s ∧ (∀ o ∈ (fixed g (answer x s)).support, Refused s x o) ∧
  (r, s') ∈ (fixed g (answerOff (some rule) x s)).support ∧ Break g l s s' rule x r
def Shows (T : Signer G) : Prop := ∃ g : Table T, (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s m r k ks si,
  Reach g (l ++ [⟨.step m r, some (.failed (k :: ks) si [])⟩]) s ∧ si ≠ 0
end Rime.Control
