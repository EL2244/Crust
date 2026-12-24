import Rime.Mldsa87.Masked.Witness.Live.Spec
import Rime.Witness.Live.Base
/-! # The masked form at ML-DSA-87: the signer's step with switches, and the frame of a control

The signer's step is copied with switches, and Same says that the copy with all switches on is the step. Hosts says that answerBy with the signer's own step is
the host of the game, and Sharp that the
real step meets no control with no first requests. A control, as Control defines it, has one table of the oracles and one run of the game after key generation
up to a state. From there both steps may first
answer some requests alike (Lead). The given step then answers each further request and reaches the given break. The real step refuses these further requests, and its run has no such break.

*Limits.* No claim here shows that the copy with a switch off meets a control. The table of a control may have many collisions, and a control does not say which
test refuses. The cap on sessions is a trait of the inner game, and no rule of the specification. No switch stands for the other tests of the signer, such as
the party's place among the signers, the length of the context and the accept test. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Ctl
open Classical Finset Function Shared.Games Common Rime.Mldsa87.MaskedForm.Live
open Rime.Live (Play Goes onGame)
variable {G : Setting} {T : Signer G}
/-- Six rules: Commit uses up its offer, Reveal tests the listed commitment, takes a committed state alone and keeps the
cap on sessions, and Sign tests the pad seeds and leaves no state. -/
structure Switch where (offer listed once cap seeds spent : Bool)
/-- All six rules on. -/
def Switch.all : Switch := ⟨true, true, true, true, true, true⟩
namespace M
open Rime.Mldsa87.MaskedForm.Masked
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
/-- The masked signer's step, with the switches w. -/
def stepWith (w : Switch) (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← Masked.offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt, s => if s.offer = some u ∧ room.offer ∧ room.commit then do
      let v ← values g a u salt
      if ∀ k, (v.nonce k).isSome then do
        let u' ← Masked.offer
        pure (some (v.commit, fun k => (cellOf (image g.A ((v.nonce k).getD 0))).wrap + v.pad k, u'),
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
            let X ← Masked.H (.challenges c.ssid fun m => (p m).elim (List.replicate 64 0) (·.ctilde)); let v ← values g a u k.2
            let z ← each ρ.K fun m => (p m).elim (pure none) fun x => share a c.S v X m x.c
            pure (some z, s', [.answer c.ssid ((List.finRange ρ.K).filterMap fun m => (z m).bind fun _ => (p m).map (m, ·.point))])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
end M
/-- With all switches on, the copy is the step. -/
def Same : Prop := ∀ (ρ : Row) (W : World ρ.n) g a, M.stepWith (W := W) g a .all = Masked.step g a

/-- The type of a signer's step. -/
abbrev Step (T : Signer G) := Group G → Share G → Room → (x : T.Req) → T.Link →
  Prog (Ask G T.P) (Ask.Reply T.A) (Option (T.Rep x) × T.Link × List (Note G))
/-- The host of the game after key generation, with the step st in place of the signer's. -/
def answerBy (st : Step T) (C' : PieceSet G) : (x : Dealt.Call T) → Dealt.State T → Prog (Dealt.Ora T) Dealt.Ora.Ans (x.Reply × Dealt.State T)
  | .request i l free x, s => match s.group, s.shares i with
    | some g, some (E, k) =>
      let r := room (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1, r.2.2), { s with links := update s.links (i, l) r.2.1, log := r.2.2.map (i, ·) ++ s.log })) <$>
        (st g ⟨i, s.ks i, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).via (Dealt.serves i k)
    | _, _ => pure ((none, []), s)
  | x, s => Dealt.answer C' x s
/-- With the signer's own step, it is the host of that game. -/
def Hosts : Prop := ∀ (G : Setting) (T : Signer G) C', answerBy T.step C' = Dealt.answer C'
/-- A table of the oracles. -/
abbrev Table (T : Signer G) := (z : Dealt.Ora T) → z.Ans
/-- A list of calls with their replies. -/
abbrev Calls (T : Signer G) := Play (Dealt.Call.Reply (T := T))
/-- The call is a request, and the signer sent an answer (true) or none (false). -/
def Sent (b : Bool) : (x : Dealt.Call T) × x.Reply → Prop | ⟨.request .., r⟩ => r.1.isSome = b | _ => False
/-- The requests that both steps answer first: none, or some with equal replies. -/
inductive Lead | empty | equal
/-- The two lists of first requests are as the case says. -/
def Lead.Holds (l l' : Calls T) : Lead → Prop | .empty => l = [] ∧ l' = [] | .equal => l = l'
/-- The frame of a control, as the header describes it. -/
def Control (T : Signer G) (st : Step T) (lead : Lead) (Break : Table T → Calls T → List (Party G × Note G) → Prop) : Prop :=
  ∃ C' : PieceSet G, G.W.C ⊆ C'.1 ∧ ∃ tb : Table T, (∀ z, tb z ∈ z.law.support) ∧
  ∃ y ∈ (fixed (onGame tb) ((dealtGame T .weak C').first ())).support, ∃ l s l₁ s₁ l₁' s₁' l₂ s₂,
    Goes tb (Dealt.answer C') y.2 l s ∧ Goes tb (Dealt.answer C') s l₁ s₁ ∧ Goes tb (answerBy st C') s l₁' s₁' ∧
    lead.Holds l₁ l₁' ∧ Goes tb (answerBy st C') s₁' l₂ s₂ ∧ l₂ ≠ [] ∧ (∀ x ∈ l₁ ++ l₁' ++ l₂, Sent true x) ∧
    Break tb (l ++ l₁' ++ l₂) s₂.log ∧ ∀ l₃ s₃, Goes tb (Dealt.answer C') s₁ l₃ s₃ → l₃.map (·.1) = l₂.map (·.1) →
      (∀ x ∈ l₃, Sent false x) ∧ ¬ Break tb (l ++ l₁ ++ l₃) s₃.log
/-- The real step meets no control that has no first requests. The case equal is not covered. -/
def Sharp : Prop := ∀ (G : Setting) (T : Signer G) B, ¬ Control T T.step .empty B
/-- The challenge of an input. -/
def challenge (tb : Table T) (x : Bytes) : Challenge := sampleInBall (tb (.f (take 64 (tb (.f x)))))

namespace M
open Rime.Mldsa87.MaskedForm.Masked
variable {ρ : Row} {W : World ρ.n} (tb : Table (signer ρ W)) (l : Calls (signer ρ W)) (log : List (Party (setting ρ W) × Note (setting ρ W)))
/-- The handles that Offer and Commit sent. -/
def handles : List Dig := l.filterMap fun
  | ⟨.request _ _ _ .offer, r⟩ => r.1 | ⟨.request _ _ _ (.commit ..), r⟩ => r.1.map (·.2.2) | _ => none
/-- The type of a break. -/
abbrev Break := ∀ {ρ : Row} {W : World ρ.n}, Table (signer ρ W) → Calls (signer ρ W) →
  List (Party (setting ρ W) × Note (setting ρ W)) → Prop
end M
end Rime.Mldsa87.MaskedForm.Ctl
