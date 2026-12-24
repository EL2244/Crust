import MoulinHelped.Live.Proof.NoFinding.Plan
import MoulinHelped.Proof.Blame.Wp
open MoulinMajority
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s : FaithfulState G}

section
variable {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {Q Q' : α → St (later G g) → FaithfulState G → Prop}
theorem WpF.mono (h : WpF g D p z s Q) (hQ : ∀ a z' s', Q a z' s' → Q' a z' s') : WpF g D p z s Q' := by
  induction p generalizing z s with
  | ret a => exact hQ _ _ _ h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun w s' e => ih _ (h w s' e)]
theorem WpF.bind {f : α → Prog _ _ β} {Q : β → St (later G g) → FaithfulState G → Prop} (h : WpF g D p z s fun a z' s' => WpF g D (f a) z' s' Q) :
    WpF g D (p.bind f) z s Q := by
  induction p generalizing z s with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun w s' e => ih _ (h w s' e)]
theorem WpF.and (h : WpF g D p z s Q) (h' : WpF g D p z s Q') : WpF g D p z s fun a z' s' => Q a z' s' ∧ Q' a z' s' := by
  induction p generalizing z s with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr) (h' r hr), fun w s' e => ih _ (h w s' e) (h' w s' e)]
theorem WpF.of_wp {Q : α → St (later G g) → Prop} (h : Wp (strict G g) p z Q) : WpF g D p z s fun a z' _ => Q a z' := by
  induction p generalizing z s with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun w s' _ => ih _ (h _ z .refl)]
theorem WpF.still (h : Law.Calls Sum.isRight p 0) : WpF g D p z s fun _ _ s' => s' = s := by
  induction p generalizing z with
  | ret a => exact rfl
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r _ => ih _ (h.2 _)
    · exact absurd h.1 (by simp)
end

variable {p : Coordinator G α} {Q Q' : α → CoordRuns G → St (later G g) → FaithfulState G → Prop}
theorem GivesF.mono (h : GivesF g D p m z s Q) (hQ : ∀ a m' z' s', Q a m' z' s' → Q' a m' z' s') : GivesF g D p m z s Q' :=
  WpF.mono h fun _ _ _ => hQ _ _ _ _
theorem GivesF.and (h : GivesF g D p m z s Q) (h' : GivesF g D p m z s Q') :
    GivesF g D p m z s fun a m' z' s' => Q a m' z' s' ∧ Q' a m' z' s' := WpF.and h h'
theorem GivesF.pure {a : α} (h : Q a m z s) : GivesF g D (Pure.pure a) m z s Q := h
theorem GivesF.bind {f : α → Coordinator G β} {Q : β → CoordRuns G → St (later G g) → FaithfulState G → Prop}
    (h : GivesF g D p m z s fun a m' z' s' => GivesF g D (f a) m' z' s' Q) : GivesF g D (p >>= f) m z s Q := WpF.bind h
theorem GivesF.map {f : α → β} {Q : β → CoordRuns G → St (later G g) → FaithfulState G → Prop} (h : GivesF g D p m z s fun a => Q (f a)) :
    GivesF g D (f <$> p) m z s Q := WpF.bind h
theorem GivesF.of {Q : α → CoordRuns G → St (later G g) → Prop} (h : Gives (strict G g) p m z Q) :
    GivesF g D p m z s fun a m' z' _ => Q a m' z' := WpF.of_wp h
theorem GivesF.both {I : St (later G g) → Prop} (hI : Steady (strict G g) I) (hz : I z) (h : GivesF g D p m z s Q)
    (hQ : ∀ a m' z' s', I z' → Q a m' z' s' → Q' a m' z' s') : GivesF g D p m z s Q' :=
  ((GivesF.of (Gives.steady (Q := fun _ _ z' => I z') hI hz fun _ _ _ => id)).and h).mono fun _ _ _ _ h => hQ _ _ _ _ h.1 h.2
theorem GivesF.hear {v : View G} {Q : CorruptReply G → CoordRuns G → St (later G g) → FaithfulState G → Prop}
    (h : ∀ w s', Says g D s v w s' → Q (D.act w s'.T s.key s.pool (s'.sum v w)) m z s') : GivesF g D (askCorrupt v) m z s Q := h
theorem GivesF.modify {f : CoordRuns G → CoordRuns G} {Q : PUnit → CoordRuns G → St (later G g) → FaithfulState G → Prop} (h : Q ⟨⟩ (f m) z s) :
    GivesF g D (_root_.modify f) m z s Q := h
theorem GivesF.ite {c : Prop} [Decidable c] {p p' : Coordinator G α} (h : c → GivesF g D p m z s Q) (h' : ¬ c → GivesF g D p' m z s Q) :
    GivesF g D (if c then p else p') m z s Q := by
  split_ifs with e
  exacts [h e, h' e]

def Alone (p : Coordinator G α) : Prop := ∀ m, Law.Calls Sum.isRight (p m) 0
theorem Alone.pure (a : α) : Alone (Pure.pure a : Coordinator G α) := fun _ => trivial
theorem Alone.bind {f : α → Coordinator G β} (h : Alone p) (hf : ∀ a, Alone (f a)) : Alone (p >>= f) := fun m =>
  Law.calls_bind.2 (Law.spends_of_calls (h m) le_rfl fun a n _ => Law.calls_mono (hf a.1 a.2) (Nat.zero_le n))
theorem Alone.map (f : α → β) (h : Alone p) : Alone (f <$> p) := fun m => Law.calls_map.2 (h m)
theorem Alone.move (x : Move G) : Alone (MoulinHelped.move x) := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem Alone.drawn (p : PMF α) : Alone (MoulinHelped.drawn p : Coordinator G α) := fun _ _ _ => trivial
theorem Alone.oracles (p : X α) : Alone (MoulinHelped.oracles p : Coordinator G α) := fun _ =>
  Law.calls_map.2 (calls_via_zero (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (h := fun z => call (Sum.inl (Move.online (.ora z)))) (fun _ => And.intro le_rfl fun _ => trivial) p)
theorem Alone.each {n : ℕ} {f : Fin n → Coordinator G α} (h : ∀ j, Alone (f j)) : Alone (Common.each n f) := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .pure _
theorem Alone.visit {x : Coordinator G (Response G)} (h : Alone x) : Alone (MoulinHelped.visit x) :=
  (Alone.move _).bind fun _ => (Alone.move _).bind fun _ => h.bind fun _ => (Alone.move _).bind fun _ => (Alone.move _).bind fun _ =>
    Alone.bind (fun _ => trivial) fun _ => .pure _
theorem GivesF.alone {Q : α → CoordRuns G → St (later G g) → Prop} (ha : Alone p) (h : Gives (strict G g) p m z Q) :
    GivesF g D p m z s fun a m' z' s' => Q a m' z' ∧ s' = s := (GivesF.of h).and (WpF.still (ha m))

variable {t : Task G} {v : View G} {opens : Bool} {x : Party G → Coordinator G (Response G)}
def visits (t : Task G) (x : Party G → Coordinator G (Response G)) : Coordinator G (Party G → Response G × ℕ × ℕ) :=
  each G.n fun j => if j ∈ t.parties \ G.corrupt then visit (x j) else Pure.pure (.quiet, 0)
theorem GivesF.gather {R : (Party G → Response G × ℕ × ℕ) → St (later G g) → Prop} (hx : ∀ j, Alone (x j))
    (h : Gives (strict G g) (visits t x) m z fun y _ z' => R y z') :
    GivesF g D (MoulinHelped.gather t v opens x) m z s fun y _ z' s' => Gathered g D t v s y s' ∧
      ∃ y₁, R y₁ z' ∧ ∀ j ∈ t.parties \ G.corrupt, y₁ j = (y.2.1 j, y.2.2 j) := by
  have q : Gives (strict G g) (visits t x) m z fun y _ _ => ∀ j, j ∉ t.parties \ G.corrupt → (y j).1 = .quiet :=
    (Gives.each (fun _ _ => True) (fun _ _ _ => True) (fun j y _ _ => j ∉ t.parties \ G.corrupt → y.1 = .quiet) (fun j m z _ _ => by
      split_ifs with hj
      · exact Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ =>
          ⟨trivial, fun e => absurd hj e, fun _ _ => ⟨id, fun _ => id⟩⟩
      · exact Gives.pure ⟨trivial, fun _ => rfl, fun _ _ => ⟨id, fun _ => id⟩⟩) trivial fun _ => trivial).mono fun _ _ _ h => h.2
  have al : Alone (visits t x) := Alone.each fun j => by split_ifs; exacts [(hx j).visit, .pure _]
  refine GivesF.bind (p := visits t x) ((GivesF.alone al (h.and q)).mono fun y m₁ z₁ s₁ ⟨⟨h₁, h₂⟩, e⟩ => ?_)
  subst e
  refine GivesF.bind (GivesF.hear fun w s' hw => GivesF.bind (GivesF.modify (GivesF.pure ?_)))
  generalize hσ : s'.sum { v with said := fun j => (y j).1 } w = σ
  have on (j) (hj : j ∉ G.corrupt) : (if j ∈ (D.act w s'.T s₁.key s₁.pool σ).mute then Response.quiet else
      if j ∈ G.corrupt then (D.act w s'.T s₁.key s₁.pool σ).said j else (y j).1) = (y j).1 := by simp [Driver.act, hj]
  have e : (fun j => if j ∈ t.parties \ G.corrupt then (if j ∈ (D.act w s'.T s₁.key s₁.pool σ).mute then Response.quiet else
      if j ∈ G.corrupt then (D.act w s'.T s₁.key s₁.pool σ).said j else (y j).1) else .quiet) = fun j => (y j).1 := funext fun j => by
    by_cases hj : j ∈ t.parties \ G.corrupt
    exacts [(if_pos hj).trans (on j (mem_sdiff.1 hj).2), (if_neg hj).trans (h₂ j hj).symm]
  refine ⟨⟨w, ?_, ?_, fun j hj => by simp [Driver.act, hj]⟩, y, h₁, fun j hj => Prod.ext (on j (mem_sdiff.1 hj).2).symm rfl⟩
  · dsimp only; rw [e]; exact hw
  · dsimp only; rw [e, hσ]
theorem GivesF.gathered (hx : ∀ j, Alone (x j)) : GivesF g D (MoulinHelped.gather t v opens x) m z s fun y _ _ s' => Gathered g D t v s y s' :=
  (GivesF.gather (R := fun _ _ => True) hx (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => trivial)).mono
    fun _ _ _ _ h => h.1
theorem Gathered.mute {y s'} (h : Gathered g D t v s y s') : y.1.mute = ∅ ∧ y.1.spoil = fun _ => ∅ := by
  obtain ⟨w, -, e, -⟩ := h; rw [e]; exact ⟨rfl, rfl⟩
theorem Gathered.sum {y s'} (h : Gathered g D t v s y s') (sub : s'.t.afterCommit.signers ⊆ t.parties) :
    y.1.sum = ∑ j ∈ s'.t.afterCommit.signers, (y.2.1 j).body.sum +
      (firstMessage (fun x => if x = .part then s'.deposit else 0 : OutputShares) s'.lead).body.sum ∧ y.1.plus = 0 := by
  obtain ⟨w, -, e, hc⟩ := h
  rw [e]
  refine ⟨congrArg (· + _) (sum_congr rfl fun j hj => ?_), rfl⟩
  by_cases c : j ∈ G.corrupt
  · rw [if_pos c, hc j c]
  · rw [if_neg c]; exact congrArg (fun x : Response G => x.body.sum) (if_pos (mem_sdiff.2 ⟨sub hj, c⟩))
theorem Gathered.said {y s' said m'} (h : Gathered g D t v s y s') (hd : Heard t opens y said m') {j} (hj : j ∉ G.corrupt) : y.2.1 j = said j := by
  rw [hd.1 j, h.mute.1]; simp [hj]

theorem take_blame {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags apart r} {p : Private G} {i}
    (h : a.take tags apart r p = some (.inl (.complaint i))) : i ∈ p.spoiled ∨ i ∉ G.corrupt := by
  unfold Run.take at h
  rcases hk : a.wait with _ | k
  · simp [hk] at h
  rcases hl : a.log.head? with _ | ⟨f, b⟩
  · simp [hk, hl] at h
  simp only [hk, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  split_ifs at h
  all_goals first | cases h | skip
  all_goals
    generalize e : Finset.min (α := Party G) _ = u at h
    rcases u with _ | u
    · cases h
    · cases h
      exact (mem_filter.1 (Finset.mem_of_min e)).2.imp_right (·.1)
end MoulinHelped.Live
