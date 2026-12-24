import MoulinHelped.Proof.Findings.FamilyWalk
open Common
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles} {I : SessionId G} {m : CoordRuns G} {z : St (later G g)}

def SG (g : Oracles) (I : SessionId G) (p : Coordinator G α) (m : CoordRuns G) (z : St (later G g)) (Q : α → CoordRuns G → St (later G g) → Prop) :
    Prop := SafeW g I (p m) z fun r => Q r.1 r.2
def PG (g : Oracles) (I : SessionId G) (p : Coordinator G α) (m : CoordRuns G) (z : St (later G g))
    (Qpre Qpost : α → CoordRuns G → St (later G g) → Prop) : Prop :=
  PreW g I (p m) z (fun r => Qpre r.1 r.2) (fun r => Qpost r.1 r.2)

theorem SG.mono {p : Coordinator G α} {Q Q' : α → CoordRuns G → St (later G g) → Prop} (h : SG g I p m z Q)
    (hQ : ∀ a m' z', Q a m' z' → Q' a m' z') : SG g I p m z Q' := SafeW.mono h fun r z' => hQ r.1 r.2 z'
theorem PG.mono {p : Coordinator G α} {Qpre Qpost Qpre' Qpost' : α → CoordRuns G → St (later G g) → Prop} (h : PG g I p m z Qpre Qpost)
    (h1 : ∀ a m' z', Qpre a m' z' → Qpre' a m' z') (h2 : ∀ a m' z', Qpost a m' z' → Qpost' a m' z') :
    PG g I p m z Qpre' Qpost' := PreW.mono h (fun r z' => h1 r.1 r.2 z') (fun r z' => h2 r.1 r.2 z')
theorem SG.pure {a : α} {Q : α → CoordRuns G → St (later G g) → Prop} (h : Q a m z) : SG g I (Pure.pure a) m z Q := h
theorem SG.bind {p : Coordinator G α} {f : α → Coordinator G β} {Q : β → CoordRuns G → St (later G g) → Prop}
    (h : SG g I p m z fun a m' z' => SG g I (f a) m' z' Q) : SG g I (p >>= f) m z Q := SafeW.bind h
theorem SG.move {x : Move G} {Q : x.Reply → CoordRuns G → St (later G g) → Prop} (hs : SafeMove I z.1 x)
    (h : ∀ r ∈ (step Task.plan (realMode G g) x z).support, Q r.1 m r.2) : SG g I (MoulinHelped.move x) m z Q := ⟨hs, h⟩
theorem SG.hear {v : View G} {Q : CorruptReply G → CoordRuns G → St (later G g) → Prop} (hJ : Jinv I m z.1)
    (h : ∀ a z', Free (realMode G g) m z z' → Q a m z') : SG g I (askCorrupt v) m z Q := ⟨hJ, h⟩
theorem SG.drawn_supp {p : PMF α} {Q : α → CoordRuns G → St (later G g) → Prop} (h : ∀ a ∈ p.support, Q a m z) :
    SG g I (drawn p) m z Q := fun a ha => h a ha
theorem SG.modify {f : CoordRuns G → CoordRuns G} {Q : PUnit → CoordRuns G → St (later G g) → Prop} (h : Q ⟨⟩ (f m) z) :
    SG g I (_root_.modify f) m z Q := h

theorem PG.pure {a : α} {Qpre Qpost : α → CoordRuns G → St (later G g) → Prop} (h : Qpre a m z) :
    PG g I (Pure.pure a) m z Qpre Qpost := h
theorem PG.bind {p : Coordinator G α} {f : α → Coordinator G β} {Qpre Qpost : β → CoordRuns G → St (later G g) → Prop}
    (h : PG g I p m z (fun a m' z' => PG g I (f a) m' z' Qpre Qpost) (fun a m' z' => SG g I (f a) m' z' Qpost)) :
    PG g I (p >>= f) m z Qpre Qpost := PreW.bind h
theorem PG.move_keep {x : Move G} {Qpre Qpost : x.Reply → CoordRuns G → St (later G g) → Prop}
    (h : ∀ r ∈ (step Task.plan (realMode G g) x z).support, r.2.1.tables.lookup I = none ∧ Qpre r.1 m r.2) :
    PG g I (move x) m z Qpre Qpost := .inl h
theorem PG.hear {v : View G} {Qpre Qpost : CorruptReply G → CoordRuns G → St (later G g) → Prop}
    (hJ : z.1.Sane Task.plan ∧ (∀ j n, I.2.1 j = some (.inl n) → n ∈ m.prep) ∧ z.1.tables.lookup I = none)
    (h : ∀ a z', Free (realMode G g) m z z' → Qpre a m z') : PG g I (askCorrupt v) m z Qpre Qpost := ⟨hJ, h⟩
theorem PG.drawn_supp {p : PMF α} {Qpre Qpost : α → CoordRuns G → St (later G g) → Prop} (h : ∀ a ∈ p.support, Qpre a m z) :
    PG g I (drawn p) m z Qpre Qpost := fun a ha => h a ha
theorem PG.modify {f : CoordRuns G → CoordRuns G} {Qpre Qpost : PUnit → CoordRuns G → St (later G g) → Prop} (h : Qpre ⟨⟩ (f m) z) :
    PG g I (_root_.modify f) m z Qpre Qpost := h

theorem PG.move_draw {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    {K : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} {Qpre Qpost : Response G → CoordRuns G → St (later G g) → Prop}
    (hc : z.1.runs[c]? = some a) (h0 : a.transcript.past = [])
    (hh : z.1.hears c r p = some (.inr (.send (dealSent a.transcript.task a.party) K)))
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
    (h : ∀ T, Qpost (saidDraw z.1 a r p I T) m (afterDraw z.1 c a r p I K T, z.2)) :
    PG g I (move (.reply c r p)) m z Qpre Qpost := .inr ⟨c, a, r, p, K, rfl, hc, h0, hh, hrid, fun T => h T⟩

theorem SG.each {Ipost : ℕ → CoordRuns G → St (later G g) → Prop} :
    ∀ (n : ℕ) (f : Fin n → Coordinator G α) (o : ℕ) (m : CoordRuns G) (z : St (later G g)),
      (∀ (j : Fin n) m z, Ipost (o + j) m z → SG g I (f j) m z fun _ m' z' => Ipost (o + j + 1) m' z') →
      Ipost o m z → SG g I (Common.each n f) m z fun _ m' z' => Ipost (o + n) m' z' := by
  intro n
  induction n with
  | zero => intro f o m z _ h; exact h
  | succ n ih =>
    intro f o m z ht h
    refine SG.bind (SG.mono (ht 0 m z (by simpa using h)) fun _ m₁ z₁ h₁ => ?_)
    refine SG.bind (SG.mono (ih (fun i => f i.succ) (o + 1) m₁ z₁ (fun j m z hj => ?_) (by simpa using h₁))
      fun v m₂ z₂ h₂ => SG.pure (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using h₂))
    have := ht j.succ m z (by simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using hj)
    simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using this

theorem PG.each {Ipre Ipost : ℕ → CoordRuns G → St (later G g) → Prop} :
    ∀ (n : ℕ) (f : Fin n → Coordinator G α) (o : ℕ) (m : CoordRuns G) (z : St (later G g)),
      (∀ (j : Fin n) m z, Ipre (o + j) m z →
        PG g I (f j) m z (fun _ m' z' => Ipre (o + j + 1) m' z') (fun _ m' z' => Ipost (o + j + 1) m' z')) →
      (∀ (j : Fin n) m z, Ipost (o + j) m z → SG g I (f j) m z fun _ m' z' => Ipost (o + j + 1) m' z') →
      Ipre o m z → PG g I (Common.each n f) m z (fun _ m' z' => Ipre (o + n) m' z') (fun _ m' z' => Ipost (o + n) m' z') := by
  intro n
  induction n with
  | zero => intro f o m z _ _ h; exact h
  | succ n ih =>
    intro f o m z tp ts h
    have tp' : ∀ (j : Fin n) m z, Ipre (o + 1 + j) m z → PG g I (f j.succ) m z (fun _ m' z' => Ipre (o + 1 + j + 1) m' z')
        (fun _ m' z' => Ipost (o + 1 + j + 1) m' z') := fun j m z hj => by
      have := tp j.succ m z (by simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using hj)
      simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using this
    have ts' : ∀ (j : Fin n) m z, Ipost (o + 1 + j) m z → SG g I (f j.succ) m z fun _ m' z' => Ipost (o + 1 + j + 1) m' z' :=
      fun j m z hj => by
        have := ts j.succ m z (by simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using hj)
        simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using this
    refine PG.bind (PG.mono (tp 0 m z (by simpa using h)) (fun _ m₁ z₁ h₁ => ?_) (fun _ m₁ z₁ h₁ => ?_))
    · refine PG.bind (PG.mono (ih (fun i => f i.succ) (o + 1) m₁ z₁ tp' ts' (by simpa using h₁))
        (fun v m₂ z₂ h₂ => PG.pure (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using h₂))
        (fun v m₂ z₂ h₂ => SG.pure (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using h₂)))
    · refine SG.bind (SG.mono (SG.each n (fun i => f i.succ) (o + 1) m₁ z₁ ts' (by simpa using h₁))
        fun v m₂ z₂ h₂ => SG.pure (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using h₂))

end MoulinHelped.Find
