import Rime.Model.Dealer
import Rime.Model.OpenForm
import Rime.Witness.Live.Base
open Common
noncomputable section
namespace Rime.Ctl
open Classical Finset Function Shared.Games Common Rime.Live
variable {G : Setting} {T : Signer G}
structure Switch where (offer listed once cap seeds sigs spent : Bool)
def Switch.all : Switch := ⟨true, true, true, true, true, true, true⟩
namespace O
open Rime.Open
variable {ℓ : Line} {W : World ℓ.n} (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
def valuesWith (stem : SignerSet (setting ℓ W) → SignerSet (setting ℓ W)) (k : Open.Token ℓ W) : Z ℓ W (Values ℓ) := do
  let seed ← seeds g a k.f; let cell ← opened g a seed; let tau ← Open.H (.tau g.gid a.i k.u k.salt k.S)
  let m ← each _ fun j => Open.H (.nonce tau j)
  let dv := gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) (← own (.dither tau)); let sd ← own (.sd tau)
  let (cm, pad) ← Open.H (.cm g.gid a.i (stem k.S) sd)
  pure ⟨tau, seed, cell, fun j => nonceOf (W := W) (placeOf ℓ a.i k.S.1) (xor (cell j).1.2.1 (m j).1, xor (cell j).1.2.2 (m j).2),
    dv, sd, cm, pad⟩
def stepWith (w : Switch) (stem : SignerSet (setting ℓ W) → SignerSet (setting ℓ W)) (tag : Key → Key) (room : Room) : (x : Req ℓ W) → Link ℓ W → Z ℓ W (Option x.Rep × Link ℓ W × List (Note (setting ℓ W)))
  | .offer, s => if s.offer = none ∧ room.offer then do
      let o ← Open.offer g a; pure (some o.2, { s with offer := o }, [.offer])
    else pure (none, s, [])
  | .commit u salt S, s => match s.offer with
    | some (f, u') => if u' = u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit then do
        let v ← valuesWith g a stem ⟨f, u, salt, S⟩
        if (∀ k, (v.nonce k).isSome) ∧ v.dv.isSome then do
          let o ← Open.offer g a
          pure (some (v.cm, fun k => (v.high g.A k).wrap + v.pad k, digests v.cell, o.2),
            ⟨if w.offer then o else s.offer, some (⟨f, u, salt, S⟩, none)⟩, [.offer, .commit])
        else pure (none, { s with offer := none }, [.commit])
      else pure (none, s, [])
    | none => pure (none, s, [])
  | .reveal u pick cms sealed ctx M, s => match s.other with
    | some (k, b) => if (w.once → b = none) ∧ k.u = u ∧ ctx.length < 256 then do
        let v ← valuesWith g a stem k; let gone := (none, { s with other := none }, [])
        if w.listed → cms a.i = v.cm then do
          let mu ← digest Open.fips g.pk (format ctx M); let ct ← Open.H (.ct g.gid mu k.S (tag pick) (cms ·) sealed)
          if w.cap → room.bind ct then do
            let rnd ← own (.rnd v.tau)
            pure ((W.identity.sign (W.identity.gen a.ks).2 (ascii "rime/open-65/session") (signed g.gid (number a.i) ct) rnd).elim gone fun sig =>
              (some (v.sd, ((List.finRange _).filter (· ∈ audited ℓ.K pick)).map fun j => (v.seed j).1, sig),
                { s with other := some (k, some ⟨mu, pick, ct, cms, sealed⟩) }, [.bind k.S ct (format ctx M)]))
          else pure gone
        else pure gone
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .sign u sd sig, s => match s.other with
    | some (k, some c) => if k.u = u then do
        let s' := { s with other := if w.spent then none else some (k, none) }
        let o ← each ℓ.n fun j => if j ∈ k.S.1 then Open.H (.cm g.gid j (stem k.S) (sd j)) else pure (c.cms j, 0)
        if (w.seeds → ∀ j, (o j).1 = c.cms j) ∧ (w.sigs → ∀ j ∈ k.S.1.erase a.i, ∃ v ∈ g.vs j,
            W.identity.verify v (ascii "rime/open-65/session") (signed g.gid (number j) c.ct) (sig j)) then do
          let p ← picks g Open.fips c (∑ j, (o j).2); let note := [Note.answer c.ct (points c.pick p)]
          let v ← valuesWith g a stem k; let R ← own (.coins v.tau)
          let r ← each ℓ.K fun m => (p m).elim (pure (.idle, 0)) fun x => do
            let j := live ℓ.K c.pick m
            pure (outcome g a k.S v j x.c (le (xor (v.cell j).2.2 (← Open.H (.floor c.ct a.i j)))) (le (R (.ofNat _ j))))
          let answers := (List.finRange ℓ.K).filterMap fun m => match p m, r m with
            | some x, (.answer z, res) => some (x.c, z, res) | _, _ => none
          pure (if (∃ m, (p m).isSome) ∧ sumTest (placeOf ℓ a.i k.S.1) answers then some fun m => (r m).1 else none, s', note)
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
end O
namespace M
open Rime.Masked
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
def stepWith (w : Switch) (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← Masked.offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt, s => if s.offer = some u ∧ room.offer ∧ room.commit then do
      let v ← values g a u salt
      if ∀ k, (v.nonce k).isSome then do
        let u' ← Masked.offer
        pure (some (v.commit, fun k => (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, u'),
          ⟨if w.offer then u' else s.offer, some ((u, salt), none)⟩, [.offer, .commit])
      else pure (none, { s with offer := none }, [.commit])
    else pure (none, s, [])
  | .reveal u S cms sealed ctx M, s => match s.other with
    | some (k, b) => if (w.once → b = none) ∧ k.1 = u ∧ a.i ∈ S.1 ∧ ctx.length < 256 then do
        let v ← values g a u k.2; let gone := (none, { s with other := none }, [])
        if w.listed → cms a.i = v.commit then do
          let mu ← digest Masked.fips g.pk (format ctx M); let ct ← Masked.H (.session g.gid mu S (cms ·) sealed)
          pure (if w.cap → room.bind ct then (some v.sd, { s with other := some (k, some ⟨S, mu, ct, cms, sealed⟩) },
            [.bind S ct (format ctx M)]) else gone)
        else pure gone
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .sign u sd, s => match s.other with
    | some (k, some c) => if k.1 = u then do
        let s' := { s with other := if w.spent then none else some (k, none) }
        let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
        if w.seeds → ∀ j, (o j).1 = c.commits j then do
          let p ← picks g Masked.fips c (∑ j, (o j).2)
          if ∃ m, (p m).isSome then do
            let X ← Masked.H (.challenges c.ssid fun m => (p m).elim (List.replicate 48 0) (·.ctilde)); let v ← values g a u k.2
            let z ← each ρ.K fun m => (p m).elim (pure none) fun x => share a c.S v X m x.c
            pure (some z, s', [.answer c.ssid ((List.finRange ρ.K).filterMap fun m => (z m).bind fun _ => (p m).map (m, ·.point))])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
end M
def Same : Prop := (∀ (ℓ : Line) (W : World ℓ.n) g a, O.stepWith (W := W) g a .all id id = Open.step g a) ∧
  ∀ (ρ : Row) (W : World ρ.n) g a, M.stepWith (W := W) g a .all = Masked.step g a

abbrev Step (T : Signer G) := Group G → Share G → Room → (x : T.Req) → T.Link →
  Prog (Ask G T.P) (Ask.Reply T.A) (Option (T.Rep x) × T.Link × List (Note G))
def answerBy (st : Step T) (C' : PieceSet G) : (x : Dealt.Call T) → Dealt.State T → Prog (Dealt.Ora T) Dealt.Ora.Ans (x.Reply × Dealt.State T)
  | .request i l free x, s => match s.group, s.shares i with
    | some g, some (E, k) =>
      let r := room (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1, r.2.2), { s with links := update s.links (i, l) r.2.1, log := r.2.2.map (i, ·) ++ s.log })) <$>
        (st g ⟨i, s.ks i, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).via (Dealt.serves i k)
    | _, _ => pure ((none, []), s)
  | x, s => Dealt.answer C' x s
def Hosts : Prop := ∀ (G : Setting) (T : Signer G) C', answerBy T.step C' = Dealt.answer C'
abbrev Table (T : Signer G) := (z : Dealt.Ora T) → z.Ans
abbrev Calls (T : Signer G) := Play (Dealt.Call.Reply (T := T))
def Sent (b : Bool) : (x : Dealt.Call T) × x.Reply → Prop | ⟨.request .., r⟩ => r.1.isSome = b | _ => False
inductive Lead | empty | equal | calls
def Lead.Holds (l l' : Calls T) : Lead → Prop | .empty => l = [] ∧ l' = [] | .equal => l = l' | .calls => l.map (·.1) = l'.map (·.1)
def Control (T : Signer G) (st : Step T) (lead : Lead) (Break : Table T → Calls T → List (Party G × Note G) → Prop) : Prop :=
  ∃ C' : PieceSet G, G.W.C ⊆ C'.1 ∧ ∃ tb : Table T, (∀ z, tb z ∈ z.law.support) ∧
  ∃ y ∈ (fixed (onGame tb) ((dealtGame T .weak C').first ())).support, ∃ l s l₁ s₁ l₁' s₁' l₂ s₂,
    Goes tb (Dealt.answer C') y.2 l s ∧ Goes tb (Dealt.answer C') s l₁ s₁ ∧ Goes tb (answerBy st C') s l₁' s₁' ∧
    lead.Holds l₁ l₁' ∧ (lead = .calls → ∀ k t, Goes tb (Dealt.answer C') s k t → k.map (·.1) = l₁.map (·.1) → k = l₁ ∧ t = s₁) ∧
    Goes tb (answerBy st C') s₁' l₂ s₂ ∧ l₂ ≠ [] ∧ (∀ x ∈ l₁ ++ l₁' ++ l₂, Sent true x) ∧
    Break tb (l ++ l₁' ++ l₂) s₂.log ∧ ∀ l₃ s₃, Goes tb (Dealt.answer C') s₁ l₃ s₃ → l₃.map (·.1) = l₂.map (·.1) →
      (∀ x ∈ l₃, Sent false x) ∧ ¬ Break tb (l ++ l₁ ++ l₃) s₃.log
def Alone (l : Calls T) : Prop := ∃ i k, ∀ i' k' f x r, ⟨.request i' k' f x, r⟩ ∈ l → i' = i ∧ k' = k
def challenge (tb : Table T) (x : Bytes) : Challenge := sampleInBall (tb (.f (take 48 (tb (.f x)))))
def Over (_ : Table T) (_ : Calls T) (log : List (Party G × Note G)) : Prop := G.W.qS < #(sessionIds log)

namespace M
open Rime.Masked
variable {ρ : Row} {W : World ρ.n} (tb : Table (signer ρ W)) (l : Calls (signer ρ W)) (log : List (Party (setting ρ W) × Note (setting ρ W)))
def Answered (i : Fin ρ.n) (u : Dig) (sd : Fin ρ.n → Seed) (m : Fin ρ.K) (ct : Dig) (pts : List (ℕ × Bytes)) : Prop :=
  ∃ k f o, ⟨.request i k f (.sign u sd), (some o, [.answer ct pts])⟩ ∈ l ∧ (o m).isSome
def handles : List Dig := l.filterMap fun
  | ⟨.request _ _ _ .offer, r⟩ => r.1 | ⟨.request _ _ _ (.commit ..), r⟩ => r.1.map (·.2.2) | _ => none
def Twice : Prop := Alone l ∧ ∃ salt, (∀ i k f u salt' r, ⟨.request i k f (.commit u salt'), r⟩ ∈ l → salt' = salt) ∧
  ∃ i u sd sd' m ct ct' pts pts' x x', (handles l).count u = 1 ∧ Answered l i u sd m ct pts ∧ Answered l i u sd' m ct' pts' ∧
    (m.val, x) ∈ pts ∧ (m.val, x') ∈ pts' ∧ challenge tb x ≠ challenge tb x'
def Rebound : Prop := l.countP (fun y => y.1 matches .request _ _ _ (.commit ..)) = 1 ∧ ∃ i S ct msg S' ct' msg' n,
  log = (i, .bind S ct msg) :: (i, .bind S' ct' msg') :: n ∧ msg ≠ msg'
def Swapped : Prop := ∃ i u sd m ct pts j k f u' S c e x M r msg, Answered l i u sd m ct pts ∧
  ⟨.request j k f (.reveal u' S c e x M), (some r, [.bind S ct msg])⟩ ∈ l ∧ (i, .bind S ct msg) ∈ log ∧
  ∀ gid, (tb (.s (.commit gid j (sd j)))).1 ≠ (tb (.s (.commit gid j r))).1
abbrev Break := ∀ {ρ : Row} {W : World ρ.n}, Table (signer ρ W) → Calls (signer ρ W) →
  List (Party (setting ρ W) × Note (setting ρ W)) → Prop
end M
end Rime.Ctl
