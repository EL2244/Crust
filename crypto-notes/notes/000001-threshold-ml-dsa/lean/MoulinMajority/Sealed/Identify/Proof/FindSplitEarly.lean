import MoulinMajority.Sealed.Identify.Proof.FindSplitEnd
import MoulinMajority.Proof.Packed.FlowCalm
import MoulinMajority.Proof.Findings.AuditRunWalk
/-! # The rounds before the commit point -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Split
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Find (Good2)
variable {fair : Fair D} {t : Task G} {h : Record G} {c : Party G → ℕ} {dec : Reader G} {m : Held G} {L : Trace G} {i : Party G}
/-- An empty finding comes with an entry whose replay is clean. -/
def Found (fair : Fair D) (t : Task G) (i : Party G) (m : Held G) (f : Finding G) : Prop := Good2 f ∧ (¬ f.Nonempty →
  ∃ d ∈ m.shown, d.t = t ∧ Built t d.h.log ∧ Cause t i d.h.log ∧ ∀ o, Oracular fair o → Replays o d)
theorem Found.solid {f : Finding G} (u : Solid f) : Found fair t i m f := ⟨u.2, fun n => absurd u.1 n⟩
/-- The logs before the salt of this batch, or after it. -/
def Stage (t : Task G) (h : Record G) (m : Held G) (L : Trace G) (N : ℕ) : Prop :=
  h.log.rounds = [(fun _ => {}, {})] ∧ Logs m L L.length ∧ L.length < N ∨
  2 ≤ h.log.rounds.length ∧ Logs m L h.no ∧ L.length = h.no + 1 ∧ L.length ≤ N ∧ ∃ x ∈ L, Follows t h x
theorem Logs.same {m' : Held G} {b b'} (u : Logs m L b) (s : m'.salts = m.salts) (e : m'.shown = m.shown) (l : b ≤ b') : Logs m' L b' :=
  ⟨s.trans u.count, u.nos, e ▸ u.follows, e ▸ u.order, fun d k => (u.below d (e ▸ k)).trans_le l⟩
theorem Stage.same {m' : Held G} {N} (u : Stage t h m L N) (s : m'.salts = m.salts) (e : m'.shown = m.shown) : Stage t h m' L N :=
  u.imp (fun u => ⟨u.1, u.2.1.same s e le_rfl, u.2.2⟩) fun u => ⟨u.1, u.2.1.same s e le_rfl, u.2.2⟩
theorem Stage.logs {N} (u : Stage t h m L N) : Logs m L L.length ∧ L.length ≤ N :=
  u.elim (fun u => ⟨u.2.1, u.2.2.le⟩) fun u => ⟨u.2.1.same rfl rfl (by omega), u.2.2.2.1⟩
/-- What holds when the early rounds end. -/
def Ended (fair : Fair D) (t : Task G) (i : Party G) (m : Held G) (N : ℕ) (y : Finding G ⊕ α) (m' : Held G) (L' : Trace G) : Prop :=
  (Logs m' L' L'.length ∧ L'.length ≤ N) ∧ m.shown ⊆ m'.shown ∧ ∀ f, y = .inl f → Found fair t i m' f
theorem Ended.solid {N} {m' : Held G} {f : Finding G} (s : Stage t h m' L N) (e : m.shown ⊆ m'.shown) (u : Solid f) :
    Ended fair t i m N (.inl f : Finding G ⊕ α) m' L := ⟨s.logs, e, fun _ k => by cases k; exact .solid u⟩
theorem Gives.ite {p q : Coordinator D α} {e : Prop} [Decidable e] {Q} (a : e → Gives fair p m L Q) (b : ¬ e → Gives fair q m L Q) :
    Gives fair (if e then p else q) m L Q := by split_ifs with u; exacts [a u, b u]
theorem ending {N} {m' : Held G} (s : Stage t h m' L N) (e : m.shown ⊆ m'.shown) (b : Built t h.log) (why : Cause t i h.log) :
    Gives fair (Sum.inl <$> h.disclose (D := D) t c : Coordinator D (Finding G ⊕ α)) m' L (Ended fair t i m N) := by
  obtain ⟨one, -⟩ | ⟨-, logs, len, le, x, mx, fx⟩ := s
  · have := why.1; rw [one] at this; simp at this
  refine .map ((disclose_rule m' L).mono ?_)
  rintro f m₁ _ ⟨rfl, s₁, good, ⟨e₁, some⟩ | ⟨d, rfl, rfl, e₁, clean⟩⟩
  · exact ⟨⟨logs.same s₁ e₁ (by omega), le⟩, e₁ ▸ e, fun _ k => by cases k; exact .solid ⟨some, good⟩⟩
  · refine ⟨⟨⟨s₁.trans logs.count, logs.nos, fun z k => ?_, e₁ ▸ .cons (fun z k => logs.below z k) logs.order, fun z k => ?_⟩, le⟩,
      e₁ ▸ List.Subset.trans e (List.subset_cons_self ..), fun _ k => by cases k; exact ⟨good, fun n => ⟨d, e₁ ▸ .head _, rfl, b, why, fun o k => clean o k n⟩⟩⟩
    · rw [e₁] at k; rcases List.mem_cons.1 k with rfl | k; exacts [⟨x, mx, fx⟩, logs.follows z k]
    · rw [e₁] at k; rcases List.mem_cons.1 k with rfl | k; exacts [by omega, (logs.below z k).trans (by omega)]
theorem early_rule (key : KeyInfo) (N : ℕ) (p : PreCommit G (PrepResult G)) : ∀ h x m' L, p = (t.plan.party t i).after h.log.gots → Built t h.log →
    Stage t h m' L N → m.shown ⊆ m'.shown → Gives fair (early (D := D) dec t key c p h x) m' L (Ended fair t i m N) := by
  induction p with
  | done κ => exact fun h x m' L _ _ s e => .pure ⟨s.logs, e, nofun⟩
  | ask z => exact z.elim
  | fail =>
    intro h x m' L at' b s e
    refine ending s e b ⟨not_lt.1 fun k => ?_, .inl at'.symm⟩
    obtain ⟨_, _, u, -⟩ := member_short (t := t) (P := t.plan) (i := i) (γ := h.log.gots) (by simp [RoundLog.gots]; omega)
    cases at'.trans u
  | send s k ih =>
    intro h x m' L at' b st e
    rw [early]
    extract_lets jp
    refine (keeps_give _ _ _).then fun w m₁ _ s₁ e₁ => ?_
    have st₁ := st.same s₁ e₁; have e₁' : m.shown ⊆ m₁.shown := e₁ ▸ e
    have pos : 1 ≤ h.log.rounds.length := List.length_pos_iff.2 fun z => by have := b.head; rw [z] at this; cases this
    have tail (h₁ : Record G) (x : Party G → Inner G × Option Mark) (m₂ : Held G) (L₂ : Trace G) (same : h₁.log = h.log) (logs : Logs m₂ L₂ h₁.no)
        (len : L₂.length = h₁.no + 1) (le : L₂.length ≤ N) (e₂ : m.shown ⊆ m₂.shown) (old : 2 ≤ h.log.rounds.length → ∃ z ∈ L₂, Follows t h₁ z)
        (new : h.log.rounds.length = 1 → ∃ z ∈ L₂, ∀ th (v : View G), (∀ j, (v.priv j).received = if t.slots = 0 then
          ((replyTo t false (fun j => (x j).1.1) {}).priv j).received else fun d _ => h.log.gives t 2 (fun j => (x j).1.1) d j) →
          Follows t { h₁ with th := th, log.rounds := h₁.log.rounds ++ [(fun j => (x j).1.1, v)] } z) :
        Gives fair (jp (.inr (h₁, x))) m₂ L₂ (Ended fair t i m N) := by
      dsimp -zeta only [jp]
      extract_lets bb jr
      have twin : Twin' h₁.log { rounds := h₁.log.rounds } := fun _ => rfl
      have next (r : Broadcast G) (m₃ : Held G) (s₃ : m₃.salts = m₂.salts) (e₃ : m₃.shown = m₂.shown)
          (word : t.slots ≠ 0 → h.log.rounds.length = 10 → r.word = h₁.log.clear t bb)
          (aud : h.log.rounds.length = 2 → t.attempts ≤ 32 → #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) : Gives fair (jr r) m₃ L₂ (Ended fair t i m N) := by
        dsimp -zeta only [jr]
        extract_lets v₀ v jn
        have cast : v.broadcast = (replyTo t false bb r).broadcast := by dsimp only [v]; split_ifs <;> rfl
        have got (j) : (v.priv j).received = if t.slots = 0 then ((replyTo t false bb {}).priv j).received
            else fun d _ => h₁.log.gives t (h.log.rounds.length + 1) bb d j := by dsimp only [v]; split_ifs <;> rfl
        have fin (names : List (Party G)) (m₄ : Held G) (s₄ : m₄.salts = m₂.salts) (e₄ : m₄.shown = m₂.shown) : Gives fair (jn names) m₄ L₂ (Ended fair t i m N) := by
          dsimp only [jn]
          refine Gives.ite (fun some => ?_) fun _ => ?_
          · exact .pure ⟨⟨logs.same s₄ e₄ (by omega), le⟩, e₄ ▸ e₂, fun _ k => by cases k; exact .solid (solid_blamed some)⟩
          refine (keeps_wrap _ _ _).then ?_
          rintro ⟨h', x'⟩ m₅ ⟨th, eh⟩ s₅ e₅
          dsimp only at eh ⊢
          have rounds : h'.log.rounds = h.log.rounds ++ [(bb, v)] := by rw [eh, ← same]
          have built : Built t h'.log := by
            refine ⟨by rw [rounds, List.head?_append, b.head]; rfl, fun n y one u => ?_⟩
            rw [rounds] at u ⊢
            rcases lt_or_ge n h.log.rounds.length with lt | ge
            · rw [List.getElem?_append_left lt] at u; rw [List.take_append_of_le_length lt.le]; exact b.formed n y one u
            obtain rfl : n = h.log.rounds.length := by have := (List.getElem?_eq_some_iff.1 u).1; simp at this; omega
            rw [List.getElem?_concat_length] at u; cases u
            rw [List.take_left' rfl, ← same, ← twin.gives, ← twin.clear, same]
            refine ⟨by rw [cast]; rfl, fun j => by rw [got j, same], fun k u => ?_, fun u => ?_⟩
            · rw [cast, ← same]; exact word k u
            · rw [cast]; exact aud u
          have stage : Stage t h' m₅ L₂ N := by
            refine .inr ⟨by rw [rounds]; simp; omega, by rw [eh]; exact logs.same (s₅.trans s₄) (e₅.trans e₄) le_rfl, by rw [eh]; exact len, le, ?_⟩
            rcases pos.eq_or_lt with one | two
            · obtain ⟨z, mz, fz⟩ := new one.symm
              exact ⟨z, mz, eh ▸ fz th v fun j => by rw [got j, ← one, same]⟩
            · obtain ⟨z, mz, fz⟩ := old two
              obtain ⟨y, ey, u⟩ := fz.deal
              have head := built.head
              have ey' : y ∈ h'.log.rounds[1]? := by rw [Option.mem_def, rounds, List.getElem?_append_left two, ← same]; exact ey
              subst eh
              exact ⟨z, mz, fz.task, fz.no, fz.nonces, fz.rid, fz.seeds, fz.keys, fz.salt, fz.first, head, y, ey', u⟩
          have e₆ : m.shown ⊆ m₅.shown := (e₅.trans e₄) ▸ e₂
          refine Gives.ite (fun bad => ?_) fun _ => ?_
          · refine ending stage e₆ built ⟨by rw [rounds]; simp; omega, .inr (bad.symm.imp (fun z => ⟨_, _, rounds, z.1, ?_⟩) fun z => ⟨_, _, rounds, z.1, ?_⟩)⟩
            · rw [← same, ← twin.squares]; exact z.2
            · have := z.2
              rw [List.getLast?_eq_getElem?, z.1, twin.audit, same] at this
              exact this
          · refine ih _ _ h' x' m₅ L₂ ?_ built stage e₆
            rw [RoundLog.gots, rounds, List.map_append, PartySteps.after_append]
            have nil (q : PreCommit G (PrepResult G)) : q.after [] = q := by cases q <;> rfl
            exact (nil _).symm.trans (congrArg (PartySteps.after · [(v.broadcast, v.broadcast.list)]) at' :)
        split_ifs
        · exact (keeps_unbound _ _).then fun names m₄ _ s₄ e₄ => fin names m₄ (s₄.trans s₃) (e₄.trans e₃)
        · exact .bind (.pure (fin [] m₃ s₃ e₃))
      split_ifs with six more ten
      · exact (Keeps.map (R := fun r => ∃ A, r = ({ word := h₁.log.word t A } : Broadcast G)) ((Keeps.oracles _).mono fun A _ => ⟨A, rfl⟩)).then
          fun r m₃ _ s₃ e₃ => next r m₃ s₃ e₃ (fun _ _ => by omega) fun _ => by omega
      · exact .bind (.pure (next _ m₂ rfl rfl (fun _ _ => rfl) fun _ => by omega))
      · exact .bind (.pure (next _ m₂ rfl rfl (fun _ u => absurd u ten) fun _ => by omega))
      have small (k : t.slots ≠ 0) : h.log.rounds.length ≠ 10 := fun u => more ⟨k, by omega⟩
      split
      · exact .bind (.pure (next _ m₂ rfl rfl (fun k u => absurd u (small k)) fun _ => by omega))
      · refine (Keeps.drawn _).then fun r m₃ mr s₃ e₃ => next r m₃ s₃ e₃ (fun k u => absurd u (small k)) fun _ k => Find.rowDraw_aud t k r mr
      · exact (Keeps.map (R := fun _ => True) (Keeps.oracles _)).then fun r m₃ _ s₃ e₃ => next r m₃ s₃ e₃ (fun k u => absurd u (small k)) fun _ => by omega
      · rename_i no2 _
        exact .bind (.pure (next _ m₂ rfl rfl (fun k u => absurd u (small k)) fun u => absurd u no2))
    split_ifs with one
    · obtain ⟨first, logs, lt⟩ | ⟨two, -⟩ := st₁
      swap; · omega
      unfold Record.dealt; dsimp only
      split_ifs with some
      · have := Ended.solid (fair := fair) (t := t) (i := i) (α := PrepResult G × Record G × (Party G → Input G V)) (h := h) (.inl ⟨first, logs, lt⟩) e₁' ⟨some, sorted_good _ _ _ _⟩
        exact Gives.bind (Gives.pure (Gives.pure this))
      refine .bind (.map fun a => ?_)
      refine tail _ _ _ _ rfl ⟨congrArg (· + 1) logs.count, ?_, fun d k => (logs.follows d k).imp fun z u => ⟨.tail _ u.1, u.2⟩, logs.order,
        fun d k => logs.count ▸ logs.below d k⟩ (congrArg (· + 1) logs.count.symm) lt e₁' (fun _ => by omega) fun _ => ⟨_, .head _, fun th v got => ?_⟩
      · show m₁.salts :: L.map _ = (List.range (L.length + 1)).reverse
        rw [logs.nos, logs.count, List.range_succ, List.reverse_append]; rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, first, by show (h.log.rounds ++ _).head? = _; rw [first]; rfl,
          (_, v), by show (h.log.rounds ++ _)[1]? = _; rw [first]; rfl, rfl, got⟩
    · obtain ⟨first, -⟩ | ⟨two, logs, len, le, z⟩ := st₁
      · rw [first] at one; exact absurd rfl one
      refine (Keeps.map (R := fun y => (∃ f, y = .inl f ∧ Solid f) ∨ ∃ x, y = .inr (h, x)) ((keeps_opened _ _ _).mono fun y u => ?_)).then fun y m₂ u s₂ e₂ => ?_
      · rcases y with f | x
        exacts [.inl ⟨f, rfl, u f rfl⟩, .inr ⟨x, rfl⟩]
      obtain ⟨f, rfl, u⟩ | ⟨x, rfl⟩ := u
      · exact .pure (Ended.solid (h := h) (.inr ⟨two, logs.same s₂ e₂ le_rfl, len, le, z⟩) (e₂ ▸ e₁') u)
      · exact tail h x m₂ L rfl (logs.same s₂ e₂ le_rfl) len le (e₂ ▸ e₁') (fun _ => z) fun u => absurd u one
end MoulinMajority.Sealed.Identify.Split
