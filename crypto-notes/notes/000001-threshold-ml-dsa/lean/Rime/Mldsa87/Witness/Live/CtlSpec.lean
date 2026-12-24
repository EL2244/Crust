import Rime.Mldsa87.Witness.Live.Spec
import Rime.Witness.Live.Base
/-! # The stamped form: the signer's step with switches, and the frame of a control

The signer's step is copied with switches, and Same says that the copy with all switches on is the step. Hosts says that answerBy with the signer's own step is
the host of the game. Control says that on
one fixed table of the oracles, which may collide, a given step reaches a given break on requests that the real step refuses, and Sharp that the real step meets
no control with no first requests. No claim here shows that the copy with a switch off meets a control. No switch stands for the cap on the length of messages,
the caps on
offers and commitments, failed draws, the coin of an abort, the accept test or the filter. -/
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Ctl
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Stamped
open Rime.Live (Play Goes onGame)
open Rime.Mldsa87.Live (Fair)
structure Switch where (offer member listed once handle short seeds work narrow cap spent : Bool)
def Switch.all : Switch := ⟨true, true, true, true, true, true, true, true, true, true, true⟩
section
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
def stepWith (w : Switch) (room : Room) : (x : Req ρ W) → Link ρ W → Z ρ W (Option x.Rep × Link ρ W × List (Note (setting ρ W)))
  | .offer, s => if room.offer then do let u ← offer; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u salt S, s => if s.offer = some u ∧ (w.member → a.i ∈ S.1) ∧ room.offer ∧ room.commit then do
      let tau ← Stamped.H (.token g.gid a.i u salt S)
      let v ← each ρ.slots fun j => Stamped.H (.nonce tau j) >>= fun lab => ρ.draw j <$> own (.nonce lab)
      match Body.of v with
      | some b => do
        let sd ← own (.seed tau); let o ← Stamped.H (.commit g.gid a.i sd); let u' ← offer
        pure (some (o.1, shown g.A b, u'),
          ⟨if w.offer then u' else s.offer, some (⟨u, S, tau, sd, o.1, b⟩, none)⟩, [.offer, .commit])
      | none => pure (none, { s with offer := none }, [.commit])
    else pure (none, s, [])
  | .bind u cms total, s => pure <| match s.other with
    | some (b, c) => if (w.once → c = none) ∧ (w.handle → b.u = u) then
        if w.listed → cms a.i = b.cm then (some b.sd, { s with other := some (b, some ⟨cms, total⟩) }, [])
        else (none, { s with other := none }, [])
      else (none, s, [])
    | none => (none, s, [])
  | .sign u sd ctr ctx M, s => match s.other with
    | some (b, some c) => if (w.handle → b.u = u) ∧ (w.short → ctx.length ≤ 189) ∧ M.length ≤ ρ.most then do
        let s' := { s with other := if w.spent then none else s.other }
        let o ← each ρ.n fun j => if j ∈ b.S.1 then Stamped.H (.commit g.gid j (sd j)) else pure (c.cms j, 0)
        if w.seeds → ∀ j, (o j).1 = c.cms j then do
          let D ← Stamped.H (.stamp g.gid b.S (c.cms ·) c.total fun j => (o j).2)
          let msg := format (D.bytes ++ ctr.bytes ++ ctx) M
          let mu ← muOf fips g.pk msg; let ct ← Stamped.H (.session D mu)
          if w.work → low ρ.wb ct then do
            let d ← each ρ.K fun k => Stamped.H (.digits D mu k)
            if (w.narrow → narrow d) ∧ (w.cap → room.bind ct) then do
              if low ρ.eb (← own (.abort b.tau)) then pure (some fun _ => none, s', []) else do
                let (p, z) ← answers g a b c.total D mu ct d
                pure (some z, s', [.bind b.S ct msg,
                  .answer ct ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (p k).map (k, ·.point))])
            else pure (none, s', [])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
end
def Same : Prop := ∀ (ρ : Row) (W : World ρ.n) g a, stepWith (W := W) g a .all = step g a

variable {G : Setting} {T : Signer G}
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
def Control (T : Signer G) (st : Step T) (alike : Bool) (Break : Table T → Calls T → List (Party G × Note G) → Prop) : Prop :=
  ∃ C' : PieceSet G, G.W.C ⊆ C'.1 ∧ ∃ tb : Table T, (∀ z, tb z ∈ z.law.support) ∧
  ∃ y ∈ (fixed (onGame tb) ((dealtGame T .released C').first ())).support, ∃ l s l₁ s₁ s₁' l₂ s₂,
    Goes tb (Dealt.answer C') y.2 l s ∧ Goes tb (Dealt.answer C') s l₁ s₁ ∧ Goes tb (answerBy st C') s l₁ s₁' ∧
    (alike = false → l₁ = []) ∧ Goes tb (answerBy st C') s₁' l₂ s₂ ∧ l₂ ≠ [] ∧ (∀ x ∈ l₁ ++ l₂, Sent true x) ∧
    Break tb (l ++ l₁ ++ l₂) s₂.log ∧ ∀ l₃ s₃, Goes tb (Dealt.answer C') s₁ l₃ s₃ → l₃.map (·.1) = l₂.map (·.1) →
      (∀ x ∈ l₃, Sent false x) ∧ ¬ Break tb (l ++ l₁ ++ l₃) s₃.log
def Sharp : Prop := ∀ (G : Setting) (T : Signer G) B, ¬ Control T T.step false B

section
variable {ρ : Row} {W : World ρ.n} (tb : Table (signer ρ W)) (l : Calls (signer ρ W))
def handles : List Dig := l.filterMap fun
  | ⟨.request _ _ _ .offer, r⟩ => r.1 | ⟨.request _ _ _ (.commit ..), r⟩ => r.1.map (·.2.2) | _ => none
end
abbrev Break := ∀ {ρ : Row} {W : World ρ.n}, Table (signer ρ W) → Calls (signer ρ W) →
  List (Party (setting ρ W) × Note (setting ρ W)) → Prop
end Rime.Mldsa87.Ctl
