import Shamir.Spec.AdaptiveGame
import Shamir.EndToEnd.KeysLazy
import Rep3.EndToEnd.AdaptiveNet
/-! What the honest members do once all keys are fixed. -/
namespace Faest.Shamir.E2E.Adaptive
open Prog hiding pure bind
open Rep3 (Output withHash)
open Rep3.E2E (Holding readPub)
open Rep3.E2E.Keys (Mean patch)
open Rep3.E2E.Adaptive (mapList_quiet)
variable {α β σ : Type} {S : Sig}

def pin {G : Group} (κ : KeyFn G) : (q : (Keyed G S).Q) → Prog S ((Keyed G S).R q)
  | .inl q => ask q
  | .inr name => .pure (κ name)

theorem mean_drawKeys {G : Group} (h : Handler S Sig.empty σ) (f : α → σ → Rat) (p : Prog (Keyed G S) α) (c s) :
    Mean (fun κ : KeyFn G => ((p.lift (pin (patch c κ))).simulate h s).expect fun r => f r.1 r.2)
      (((p.simulate (drawKeys G S) c).simulate h s).expect fun r => f r.1.1 r.2) := by
  induction p generalizing c s with
  | pure a => exact .const (f a s)
  | unif m k ih => simp only [lift_unif, simulate_unif, expect_unif]; exact .average fun i => ih i c s
  | query q k ih =>
    cases q with
    | inl m =>
      simp only [lift_query, simulate_query, pin, drawKeys, ask, query_bind, pure_eq, pure_bind', expect_bind]
      exact .expected _ fun r => ih r.1 c r.2
    | inr x =>
      simp only [lift_query, simulate_query, pin, drawKeys, pure_bind', simulate_bind, Rep3.E2E.Keys.lazily_simulate, expect_bind, expect_pure]
      exact Mean.lazy (fun v κ => (((k v).lift (pin κ)).simulate h s).expect fun r => f r.1 r.2) x c fun v c => ih v c s

variable (D : Scenario) (κ : KeyFn D.G) (c : List D.G.Party) (owner : Option (Owner D.G))

def coinsAt (pk : PK D.C.P) (ses : Session D.G) (i : D.G.Party) : D.G.Coins :=
  D.prf.coins (κ (D.seedLabel ses.sid, [i])) (withHash D.H (D.C.label pk), ses.sid, i)

def held (mem : Memory D.G) (i : D.G.Party) : Option (Holding D.C) := (D.corrupting c).holding owner mem i
def readyAt (mem : Memory D.G) (ses : Session D.G) (i : D.G.Party) : Option (PK D.C.P × D.C.Ch2) := (D.corrupting c).ready owner mem ses i

/-- The pk and the input with which a member would join. -/
def offer (mem : Memory D.G) (i : D.G.Party) : Job D.G → Option (PK D.C.P × Input)
  | .keyGen => if i ∈ c ∨ owner.isSome then none else some (⟨0, 0⟩, fun _ => [])
  | .presign b nonce => (held D c owner mem i).map fun h =>
    (h.1, signerInput b i h.2 ((if i ∈ b.signers then List.range b.size else []).map fun j => coinsAt D κ h.1 ⟨b, nonce, j⟩ i))

def allowed (l : List (Batch D.G × Bits)) (i : D.G.Party) : Job D.G → Option (List (Batch D.G × Bits))
  | .keyGen => some l
  | .presign b nonce => D.starting l b nonce i

def answer1 (mem : Memory D.G) (ses : Session D.G) (i : D.G.Party) (Q : D.G.Quorum) (msg : Bits) (key : D.G.Party → D.G.Seed) :
    Option (List D.C.K × D.G.Request) :=
  (readyAt D c owner mem ses i).bind fun x => if ¬ Q[i] ∨ ¬ D.G.isQuorum ses.sid Q then none else
    let r : D.G.Request := ⟨ses.sid, Q, withHash D.H (D.C.digest x.1 msg)⟩
    some (wordPart ses.batch (D.G.round1 (coinsAt D κ x.1 ses i) i Q r.mu (((D.G.members Q).filter (· ≠ i)).map fun j =>
      D.prf.mask (if j ∈ c then key j else κ (pairName D ses i j)) (withHash D.H (D.C.label x.1), r, D.G.pair i j))), r)

def answer2 (mem : Memory D.G) (ses : Session D.G) (i : D.G.Party) (msg : Bits) (a : Vector D.C.K 7) (m : D.C.K) : D.G.Reply :=
  (readyAt D c owner mem ses i).elim .refused fun x =>
    if m ≠ D.G.mac (coinsAt D κ x.1 ses i) a (withHash D.H (D.C.digest x.1 msg)) then .badMac else
    (withHash D.H (D.C.challenge x.2 a (withHash D.H (D.C.digest x.1 msg)))).elim .noCounter fun ch =>
      .pads ch (ses.batch.code.release ch.1 (coinsAt D κ x.1 ses i).pad)

def moved {G : Group} (mem : Memory G) (l : List (Batch G × Bits)) (job : Job G) (v : View G.n Output) : Memory G :=
  { mem with started := l, output := update mem.output job (outputs v) }

def closed (box : Move D.G → σ → Prog S (View D.G.n Output × σ)) (mem : Memory D.G) (s : σ) :
    (q : Call D.G) → Prog S (((Api D.G).R q × Memory D.G) × σ)
  | .join job i ident =>
    (offer D κ c owner mem i job).elim (.pure ((none, mem), s)) fun x => (allowed D mem.started i job).elim (.pure ((none, mem), s)) fun l =>
      (box ⟨job, .join i ident x.2, x.1⟩ s).bind fun r => .pure ((some (shown r.1), moved mem l job r.1), r.2)
  | .send job i j m => (box { job, action := .send i j m } s).bind fun r => .pure ((shown r.1, moved mem mem.started job r.1), r.2)
  | .deliver job i j => (box { job, action := .deliver i j } s).bind fun r => .pure ((shown r.1, moved mem mem.started job r.1), r.2)
  | .round1 ses i Q msg key => .pure (((answer1 D κ c owner mem ses i Q msg key).map (·.1),
    { mem with votes := (answer1 D κ c owner mem ses i Q msg key).elim mem.votes fun x => ⟨x.2, i, msg⟩ :: mem.votes }), s)
  | .round2 ses i msg a m => .pure ((answer2 D κ c owner mem ses i msg a m, mem), s)
  | .sign msg rho => .pure ((owner.bind fun o => withHash D.H (D.C.sign' o.k o.pk msg rho),
    { mem with signed := owner.elim mem.signed fun o => (msg, withHash D.H (D.C.sign' o.k o.pk msg rho)) :: mem.signed }), s)

theorem parties_closed' {h : Handler (Needs D.G) S σ} (hk : ∀ name s, h (.key name) s = .pure (κ name, s)) (q mem s) :
    (D.parties owner q mem).simulate h s = closed D κ D.corrupt owner (fun m => h (.box m)) mem s q := by
  have ex (pk ses i) : (D.expand pk ses i).simulate h s = .pure (coinsAt D κ pk ses i, s) := by
    simp only [Scenario.expand, simulate_query, hk]; rfl
  have mk (pk ses Q mu key i j) : (D.mask pk ⟨Session.sid ses, Q, mu⟩ key i j).simulate h s =
      .pure (D.prf.mask (if j ∈ D.corrupt then key j else κ (pairName D ses i j))
        (withHash D.H (D.C.label pk), ⟨ses.sid, Q, mu⟩, D.G.pair i j), s) := by
    unfold Scenario.mask; split
    · rfl
    · simp only [simulate_query, hk]; rfl
  have r : readyAt D D.corrupt = D.ready := rfl
  cases q with
  | send | deliver => rfl
  | sign => cases owner <;> rfl
  | join job i ident =>
    cases job with
    | keyGen => simp only [Scenario.parties, closed, offer]; split <;> rfl
    | presign b nonce =>
      simp only [Scenario.parties, closed, offer, allowed, show held D D.corrupt = D.holding from rfl]
      cases D.holding owner mem i
      · rfl
      cases D.starting mem.started b nonce i
      · rfl
      simp only [bind_eq]
      rw [simulate_bind, mapList_quiet fun _ => ex ..]; rfl
  | round1 ses i Q msg key =>
    simp only [Scenario.parties, closed, answer1, r]
    cases D.ready owner mem ses i
    · rfl
    simp only [Option.bind_some]; split
    · rfl
    simp only [bind_eq, simulate_bind, ex, pure_bind', mapList_quiet (mk _ _ _ _ _ _)]; rfl
  | round2 ses i msg a m =>
    simp only [Scenario.parties, closed, answer2, r]
    cases D.ready owner mem ses i
    · rfl
    simp only [bind_eq, simulate_bind, ex, pure_bind', Option.elim_some]; split <;> rfl

theorem parties_closed {h : Handler (Needs D.G) S σ} (hk : ∀ name s, h (.key name) s = .pure (κ name, s)) (q mem s) :
    ((D.corrupting c).parties owner q mem).simulate h s = closed D κ c owner (fun m => h (.box m)) mem s q :=
  (parties_closed' (D.corrupting c) κ owner hk q mem s).trans (by
    cases q with
    | join job => cases job <;> rfl
    | _ => rfl)

end Faest.Shamir.E2E.Adaptive
