import Graupel.Witness.Resharing.Game
/-! # Graupel across resharing: rounds of signing at machines of any committee

The claims on signing have an honest coordinator that gives each signer its input. Here the signers are machines of one
committee, which hold their shares from the dealer or from a move, and which draw the keys of their pairs from their key
stores. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans} {α β : Type}
attribute [local irreducible] rings Model.game

/-! ## Steps of signing at a key store -/
/-- The oracles of signing, inside the oracles of resharing. -/
def inner (g : (z : Oracles) → z.Ans) (z : Oracle) : z.Ans := g (.inl z)
/-- Signing code at a machine gives what it gives with the keys of the store's stored pairs, and leaves the store. -/
theorem acts_signing {ek : Seat L → kem.EK} {i : Party} {ρ : Ring kem} {p : Code E α} {P : α → Prop}
    (h : Sure (answers F.base (inner g) ρ.held) p P) : Acts F g ek i (p.via signing) ρ fun y => P y.1 ∧ y.2 = ρ := by
  show Sure g ((p.via signing).serve (answer F ek i) ρ) _
  rw [Proof.Text.serve_via]
  exact Sure.serve (g := answers F.base (inner g) ρ.held) (fun z => by cases z <;> exact rfl) h

/-! ## Rounds at machines, in any run -/
variable (g) in
/-- The step of the machine in the state m in the run ends in a reply and a state that meet Q. -/
def DoesAt (run : ℕ) (m : (scheme F).State) (x : Given' L kem) (Q : (Output ⊕ Reply kem.CT) × (scheme F).State → Prop) : Prop :=
  Acts F g m.2.2 m.1.seat.2 (m.1.step run x) m.2.1 fun y => Q (y.1.1, y.1.2, y.2, m.2.2)
theorem answer_stepAt {w : Conf F} {i run x Q}
    (ok : ¬ w.log.Corrupt i ∧ (model F).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t))
    (h : DoesAt g run (w.state i) x Q) :
    Sure g ((model F).answer (.step i run x) w) fun r => ∃ o, Q (o, r.2.state i) ∧ r.1.map (·.1) = some o ∧
      r.2.log = w.log.add (.step i run x o (notes (Core.table (w.state i).1).pk o)) ∧ ∀ j, j ≠ i → r.2.state j = w.state j := by
  rw [Model.answer, if_pos ok]
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
    y = ((o, notes (Core.table (w.state i).1).pk o), s)) (by rintro (_ | e); exacts [rfl, e.elim])
    (Sure.via (g := g) (fun _ => sure_call.2 rfl) (sure_map.2 (Sure.mono h fun y u => ⟨_, _, u, rfl⟩)))) ?_
  rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
  exact ⟨o, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl, fun _ ne => dif_neg ne⟩
variable {pub : Table × (Seat L → kem.EK)} {n : ℕ} {cmd : Command (types L kem.EK) → Prop}
/-- One round at the machines of a list with no repeat, none corrupt, in one run. -/
theorem stepAt_all {run : ℕ} {x : Seat L → Given' L kem} (l : List (Seat L)) (nd : l.Nodup) {w : Conf F}
    (h : Shape pub C n cmd w.log) (small : n + l.length ≤ 2 ^ 30) (clean : ∀ s ∈ l, s ∉ C)
    (fresh : ∀ s ∈ l, (x s).isLeft → ∀ c, ¬ w.log.Started s run c) (u : ∀ s ∈ l, ∀ c, x s = .inl c → cmd c)
    (allows : ∀ s ∈ l, ∀ w' : Log (scheme F), (taken w').length < 2 ^ 30 →
      (model F).allows w' s run (x s))
    {Q : Seat L → _ → Prop} (spec : ∀ s ∈ l, DoesAt g run (w.state s) (x s) (Q s)) :
    Plays g (stepAt (F := F) run x l) w fun r => Shape pub C (n + l.length) cmd r.2.log ∧
      (∀ s ∈ l, ∃ o, r.1 s = some o ∧ Q s (o, r.2.state s) ∧
        .step s run (x s) o (notes (Core.table (w.state s).1).pk o) ∈ r.2.log.events) ∧
      (∀ s ∉ l, r.1 s = none ∧ r.2.state s = w.state s) ∧ w.log.events ⊆ r.2.log.events := by
  induction l generalizing w n with
  | nil => exact ⟨h.more le_rfl fun _ => id, nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {i} (m : i ∈ l) : i ≠ j := fun e => out (e ▸ m)
    have short := h.short
    refine Sure.bind (answer_stepAt ⟨(h.corrupt j).not.2 (clean j (.head _)), allows j (.head _) _ (by simp at small; omega),
      fresh j (.head _)⟩ (spec j (.head _))) ?_
    rintro ⟨y, w'⟩ ⟨o, v, said, log, same⟩
    dsimp only at v said log same
    have h' : Shape pub C (n + 1) cmd w'.log := by
      rw [log]
      exact ⟨h.pub, (taken_add (F := F) w.log j run (x j) o _).trans_le (by omega), fun i => corrupt_add.trans (h.corrupt i),
        fun _ _ c s => (started_add s).elim (h.started _ _ _) fun e => u j (.head _) c e.2⟩
    refine Plays.map (Sure.mono (ih nd h' (by simp at small; omega) (fun i m => clean i (.tail _ m))
      (fun i m z c s => (started_add (log ▸ s)).elim (fresh i (.tail _ m) z c) fun e => other m e.1)
      (fun i m => u i (.tail _ m)) (fun i m => allows i (.tail _ m)) fun i m => same _ (other m) ▸ spec i (.tail _ m)) ?_)
    rintro r ⟨sh, a, b, c⟩
    rw [log] at c
    refine ⟨sh.more (by simp; omega) fun _ => id, fun i m => ?_, fun i m => ?_, fun e m => c (.tail _ m)⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, (update_self ..).trans said, (b i out).2 ▸ v, c (.head _)⟩
      · obtain ⟨o, e, z⟩ := a i m
        exact ⟨o, (update_of_ne (other m) ..).trans e, same _ (other m) ▸ z⟩
    · have ne : i ≠ j := fun e => m (e ▸ .head _)
      have z := b i fun z => m (.tail _ z)
      exact ⟨(update_of_ne ne ..).trans z.1, z.2.trans (same _ ne)⟩
end Graupel.Reshare.Control
