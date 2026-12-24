import MoulinHelped.Proof.Findings.FamilySafe
import MoulinHelped.Proof.Findings.FamilyShift
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β : Type}

def SafeW (g : Oracles) (I : SessionId G) : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α →
    St (later G g) → (α → St (later G g) → Prop) → Prop
  | .ret a, z, Q => Q a z
  | .draw p k, z, Q => ∀ b ∈ p.support, SafeW g I (k b) z Q
  | .ask (.inl x) k, z, Q => SafeMove I z.1 x ∧ ∀ r ∈ (step Task.plan (realMode G g) x z).support, SafeW g I (k r.1) r.2 Q
  | .ask (.inr x) k, z, Q => Jinv I x.1 z.1 ∧ ∀ a z', Free (realMode G g) x.1 z z' → SafeW g I (k a) z' Q

theorem SafeW.mono {g : Oracles} {I : SessionId G} {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {z : St (later G g)} {Q Q' : α → St (later G g) → Prop} (h : SafeW g I p z Q) (hQ : ∀ a z', Q a z' → Q' a z') :
    SafeW g I p z Q' := by
  induction p generalizing z with
  | ret a => exact hQ a z h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
    · exact ⟨h.1, fun a z' hf => ih _ (h.2 a z' hf)⟩

theorem SafeW.bind {g : Oracles} {I : SessionId G} {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {f : α → Prog _ _ β} {z : St (later G g)} {Q : β → St (later G g) → Prop}
    (h : SafeW g I p z fun a z' => SafeW g I (f a) z' Q) : SafeW g I (p.bind f) z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
    · exact ⟨h.1, fun a z' hf => ih _ (h.2 a z' hf)⟩

theorem allSafe_free (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G} {m : CoordRuns G}
    {γ : Type} (k : β → Prog (Move G) Move.Reply γ) (z₀ : St (later G g))
    (hk : ∀ b (z' : St (later G g)), Free (realMode G g) m z₀ z' → AllSafe g I (k b) z') :
    ∀ (Q : Prog (Move G) Move.Reply β) (z : St (later G g)), Law.Calls (fun x => decide (m.Holds x)) Q 0 →
      Free (realMode G g) m z₀ z → Jinv I m z.1 → AllSafe g I (Q.bind k) z := by
  have hK := keeps G Task.plan hG hρ
  intro Q
  induction Q with
  | ret b => intro z _ hf _; exact hk b z hf
  | draw p f ih => intro z hp hf hz b hb; exact ih b z (hp b hb) hf hz
  | ask x f ih =>
    intro z hp hf hz
    have hx : ¬ m.Holds x := fun e => by simpa [e] using hp.1
    refine ⟨liar_safe hz hx, fun r hr => ih r.1 r.2 (by simpa using hp.2 r.1) (hf.tail ⟨x, hx, r.1, hr⟩) ⟨?_, ?_, hz.2.2⟩⟩
    · exact hK.2.1 x z.1 (r.1, r.2.1) hz.1 (hK.2.2 _ _ x z r hr)
    · obtain ⟨m', hm⟩ := (grows_move hG hρ hz.1 (hK.2.2 _ _ x z r hr)).tables
      rw [← hm]
      exact Stop.lookup_isSome_append hz.2.1

theorem SafeW.sound (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G} (B : Cheaters G)
    {Q : α → St (later G g) → Prop} :
    ∀ (p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α) (z : St (later G g)) (σ : B.σ),
      SafeW g I p z Q →
      AllSafe g I (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) σ) z := by
  intro p
  induction p with
  | ret a => intro z σ _; trivial
  | draw p k ih => intro z σ h b hb; exact ih b z σ (h b hb)
  | ask x k ih =>
    intro z σ h
    rcases x with x | x
    · exact ⟨h.1, fun r hr => ih r.1 r.2 σ (h.2 r hr)⟩
    · exact allSafe_free g hρ keeps hG _ z (fun b z' hf => ih b.1 z' b.2 (h.2 b.1 z' hf)) _ z (B.apart x σ) .refl h.1

def PreW (g : Oracles) (I : SessionId G) : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α →
    St (later G g) → (α → St (later G g) → Prop) → (α → St (later G g) → Prop) → Prop
  | .ret a, z, Qpre, _ => Qpre a z
  | .draw p k, z, Qpre, Qpost => ∀ b ∈ p.support, PreW g I (k b) z Qpre Qpost
  | .ask (.inl x) k, z, Qpre, Qpost =>
      (∀ r ∈ (step Task.plan (realMode G g) x z).support, r.2.1.tables.lookup I = none ∧ PreW g I (k r.1) r.2 Qpre Qpost) ∨
      ∃ (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (K : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G))
        (e : x = .reply c r p), z.1.runs[c]? = some a ∧ a.transcript.past = [] ∧
        z.1.hears c r p = some (.inr (.send (dealSent a.transcript.task a.party) K)) ∧
        (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧
        ∀ T, SafeW g I (k (e ▸ saidDraw z.1 a r p I T)) (afterDraw z.1 c a r p I K T, z.2) Qpost
  | .ask (.inr x) k, z, Qpre, Qpost => (z.1.Sane Task.plan ∧ (∀ j n, I.2.1 j = some (.inl n) → n ∈ x.1.prep) ∧
      z.1.tables.lookup I = none) ∧ ∀ a z', Free (realMode G g) x.1 z z' → PreW g I (k a) z' Qpre Qpost

theorem PreW.bind {g : Oracles} {I : SessionId G} {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {f : α → Prog _ _ β} {z : St (later G g)} {Qpre Qpost : β → St (later G g) → Prop}
    (h : PreW g I p z (fun a z' => PreW g I (f a) z' Qpre Qpost) (fun a z' => SafeW g I (f a) z' Qpost)) :
    PreW g I (p.bind f) z Qpre Qpost := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · rcases h with h | ⟨c, a, r, p, K, e, hc, h0, hh, hrid, hs⟩
      · exact .inl fun r hr => ⟨(h r hr).1, ih _ (h r hr).2⟩
      · subst e
        exact .inr ⟨c, a, r, p, K, rfl, hc, h0, hh, hrid, fun T => SafeW.bind (hs T)⟩
    · exact ⟨h.1, fun a z' hf => ih _ (h.2 a z' hf)⟩

theorem PreW.mono {g : Oracles} {I : SessionId G} {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {z : St (later G g)} {Qpre Qpost Qpre' Qpost' : α → St (later G g) → Prop} (h : PreW g I p z Qpre Qpost)
    (h1 : ∀ a z', Qpre a z' → Qpre' a z') (h2 : ∀ a z', Qpost a z' → Qpost' a z') : PreW g I p z Qpre' Qpost' := by
  induction p generalizing z with
  | ret a => exact h1 a z h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · rcases h with h | ⟨c, a, r, p, K, e, hc, h0, hh, hrid, hs⟩
      · exact .inl fun r hr => ⟨(h r hr).1, ih _ (h r hr).2⟩
      · subst e
        exact .inr ⟨c, a, r, p, K, rfl, hc, h0, hh, hrid, fun T => SafeW.mono (hs T) h2⟩
    · exact ⟨h.1, fun a z' hf => ih _ (h.2 a z' hf)⟩

theorem preSafe_free (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G} {m : CoordRuns G}
    (hJ : ∀ j n, I.2.1 j = some (.inl n) → n ∈ m.prep) {γ : Type} (k : β → Prog (Move G) Move.Reply γ)
    (z₀ : St (later G g)) (hk : ∀ b (z' : St (later G g)), Free (realMode G g) m z₀ z' → PreSafe g I (k b) z') :
    ∀ (Q : Prog (Move G) Move.Reply β) (z : St (later G g)), Law.Calls (fun x => decide (m.Holds x)) Q 0 →
      Free (realMode G g) m z₀ z → z.1.Sane Task.plan → z.1.tables.lookup I = none → PreSafe g I (Q.bind k) z := by
  have hK := keeps G Task.plan hG hρ
  intro Q
  induction Q with
  | ret b => intro z _ hf _ _; exact hk b z hf
  | draw p f ih => intro z hp hf hz hl b hb; exact ih b z (hp b hb) hf hz hl
  | ask x f ih =>
    intro z hp hf hz hl
    have hx : ¬ m.Holds x := fun e => by simpa [e] using hp.1
    refine .inl fun r hr => ⟨liar_absent g hρ keeps hG hz hJ hl hx r hr, ih r.1 r.2 (by simpa using hp.2 r.1)
      (hf.tail ⟨x, hx, r.1, hr⟩) (hK.2.1 x z.1 (r.1, r.2.1) hz (hK.2.2 _ _ x z r hr)) (liar_absent g hρ keeps hG hz hJ hl hx r hr)⟩

theorem PreW.sound (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G} (B : Cheaters G)
    {Qpre Qpost : α → St (later G g) → Prop} :
    ∀ (p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α) (z : St (later G g)) (σ : B.σ),
      PreW g I p z Qpre Qpost →
      PreSafe g I (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) σ) z := by
  intro p
  induction p with
  | ret a => intro z σ _; trivial
  | draw p k ih => intro z σ h b hb; exact ih b z σ (h b hb)
  | ask x k ih =>
    intro z σ h
    rcases x with x | x
    · rcases h with h | ⟨c, a, r, p, K, e, hc, h0, hh, hrid, hs⟩
      · exact .inl fun r hr => ⟨(h r hr).1, ih r.1 r.2 σ (h r hr).2⟩
      · subst e
        exact .inr ⟨c, a, r, p, K, rfl, hc, h0, hh, hrid, fun T => SafeW.sound g hρ keeps hG B _ _ σ (hs T)⟩
    · exact preSafe_free g hρ keeps hG h.1.2.1 _ z (fun b z' hf => ih b.1 z' b.2 (h.2 b.1 z' hf)) _ z (B.apart x σ) .refl
        h.1.1 h.1.2.2

end MoulinHelped.Find
