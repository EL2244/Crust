import Quantum.Proof.BaseLaw
import Rime.BoundSessions.Proof.Sessions.ShareBoxRel
import Rime.BoundSessions.Proof.Sessions.ShareEval
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {α β : Type} {C' : PieceSet (Gs ρ W)} {g : Table ρ W} {j : Bytes → Out} {t : BS ρ W}
theorem run_bind (p : U ρ W α) (f : α → U ρ W β) :
    run C' g j (p >>= f) t = (run C' g j p t).bind fun r => run C' g j (f r.1) r.2 := lawWith_bind p f t
theorem run_pure (a : α) : run C' g j (pure a) t = .pure (a, t) := rfl
theorem run_map (f : α → β) (p : U ρ W α) : run C' g j (f <$> p) t = (run C' g j p t).map fun r => (f r.1, r.2) :=
  lawWith_map f p t
theorem run_sample (p : PMF α) : run C' g j (sample p) t = p.map (·, t) := rfl
theorem run_side (z : Low ρ W) : run C' g j (side z) t = .pure (low g j z, t) := PMF.pure_bind ..
theorem run_box (x : Sums.Call ρ W) : run C' g j (box x) t = fixed g.f (Sums.answer C' x t) := PMF.bind_pure _
theorem run_fips (y : Bytes) : run C' g j (fips y) t = .pure (g.f y, t) := (run_box _).trans rfl
def tab (g : Table ρ W) (j : Bytes → Out) : (y : Sums.Call ρ W ⊕ Low ρ W) → Two Sums.Call.Reply Low.Ans y
  | .inr z => low g j z | .inl (.f y) => g.f y | .inl .tries => none | .inl (.deal _) => none | .inl (.load ..) => false
  | .inl (.start ..) => false | .inl (.bind ..) => none | .inl (.sign ..) => none
def Quiet : U ρ W α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask y k => Sum.elim Sums.Call.isOra (fun _ => true) y ∧ ∀ r, Quiet (k r)
theorem run_quiet {p : U ρ W α} (h : Quiet p) : run C' g j p t = .pure (Hop.eval (tab g j) p, t) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih =>
    rcases y with x | z
    · cases x <;> try exact absurd h.1 Bool.false_ne_true
      exact (PMF.pure_bind ..).trans (ih _ (h.2 _))
    · exact (PMF.pure_bind ..).trans (ih _ (h.2 _))
theorem quiet_bind {p : U ρ W α} {f : α → U ρ W β} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (p >>= f) := by
  show Quiet (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem quiet_map {p : U ρ W α} (f : α → β) (h : Quiet p) : Quiet (f <$> p) := quiet_bind h fun _ => trivial
theorem quiet_each {n : ℕ} {f : Fin n → U ρ W α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact quiet_bind (h 0) fun _ => quiet_bind (ih fun i => h i.succ) fun _ => trivial
theorem quiet_side (z : Low ρ W) : Quiet (side z) := ⟨rfl, fun _ => trivial⟩
theorem quiet_fips (y : Bytes) : Quiet (fips y : U ρ W _) := ⟨rfl, fun _ => trivial⟩
theorem quiet_reads (cells) (x : Pt ρ W) : Quiet (reads side true cells x) := by
  cases x <;> try exact quiet_side _
  simp only [reads]
  cases cells _ with
  | some v => trivial
  | none => exact quiet_bind (quiet_side _) fun v => quiet_map _ (quiet_side _)
theorem run_reads (cells) (x : Pt ρ W) : run C' g j (reads side true cells x) t = .pure (readAt g cells x, t) := by
  rw [run_quiet (quiet_reads cells x), eval_reads']; cases x <;> rfl
theorem run_digest (k : PK) (msg : Bytes) : run C' g j (digest fips k msg) t = .pure (take 64 (g.f (muIn g.f k msg)), t) := by
  rw [run_quiet (p := digest fips k msg) (quiet_bind (quiet_fips _) fun _ => quiet_bind (quiet_fips _) fun _ => trivial), eval_digest]; rfl
theorem run_picks (G : Group (Gs ρ W)) (c : Session ρ W) (pad) :
    run C' g j (Masked.picks G fips c pad) t = .pure (picksAt g.f G c pad, t) := by
  rw [run_quiet (p := Masked.picks G fips c pad) (quiet_each fun _ => quiet_bind (quiet_each fun _ => quiet_map _ (quiet_fips _))
    fun _ => quiet_bind (quiet_each fun _ => quiet_map _ (quiet_fips _)) fun _ => trivial), eval_picks]; rfl
theorem run_pads (G : Group (Gs ρ W)) (c : Session ρ W) (sd cells) : run C' g j (each ρ.n fun h =>
    if h ∈ c.S.1 then reads side true cells (.commit G.gid h (sd h)) else pure (c.commits h, 0)) t = .pure (padsAt g G c sd cells, t) :=
  Quantum.lawWith_each fun h => by
    unfold padsAt; split_ifs; exacts [run_reads .., rfl]
theorem run_each {n : ℕ} {f : Fin n → U ρ W α} {law : Fin n → PMF β} {φ : Fin n → β → α}
    (h : ∀ k, run C' g j (f k) t = (law k).map fun b => (φ k b, t)) :
    run C' g j (each n f) t = (each n law).map fun b => (fun k => φ k (b k), t) := by
  induction n with
  | zero =>
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]; exact congrArg (fun u => PMF.pure (u, t)) (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, run_bind, h 0, PMF.bind_map, comp_def, ih fun k => h k.succ, run_pure]
    show _ = PMF.map _ ((law 0).bind fun a => (each n fun i => law i.succ).bind fun v => PMF.pure _)
    simp only [PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg (fun u => PMF.pure (u, t)) (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl

variable {s s' : State ρ W} {a : Above ρ W} {G : Group (Gs ρ W)}
structure More (s s' : State ρ W) : Prop where
  opened : s'.kept.opened = s.kept.opened
  sent : s'.kept.sent = s.kept.sent
  signed : ∀ x ∈ s.kept.signed, x ∈ s'.kept.signed
  log : ∀ x ∈ s.base.log, x ∈ s'.base.log
theorem Signed.more (h : More s s') {i ct} : Signed s.kept i ct → Signed s'.kept i ct :=
  fun ⟨a, c, o, m, e⟩ => ⟨a, c, o, h.signed _ m, e⟩
theorem Both.more {e b} {t' : BS ρ W} (h : More s s') (ht : t'.shares = t.shares) (x : Both g G s t e b) : Both g G s' t' e b where
  opened := by rw [h.opened]; exact x.opened
  bound := by unfold Opened; rw [h.opened]; exact x.bound
  made := by unfold Opened; rw [h.opened]; exact x.made
  picks := by rw [h.opened]; exact x.picks
  waiting := x.waiting
  spoilt f := (x.spoilt f).imp fun _ => Signed.more h
  flags i f := (x.flags i f).more h
  sent := by rw [h.sent]; exact x.sent
  value := by unfold bare; rw [h.sent, ht]; exact x.value
  give i f hf k fk p hp y hy := (x.give i f hf k fk p hp y hy).imp fun _ m => ⟨h.log _ m.1, m.2⟩
theorem Tie.more (x : Tie g s a t) {K : Kept ρ W} (i : Fin ρ.n) (l : ℕ × ℕ) (notes : List (Note (Gs ρ W))) {k k' : Link ρ W}
    (hk : strip k' = strip k) (cells : K.cells = s.kept.cells) (opened : K.opened = s.kept.opened) (sent : K.sent = s.kept.sent)
    (signed : ∀ y ∈ s.kept.signed, y ∈ K.signed) :
    Tie g ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) k, K⟩
      { a with links := update a.links (i, l) k', log := notes.map (i, ·) ++ a.log } t :=
  have m : More s ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) k, K⟩ :=
    ⟨opened, sent, signed, fun _ => List.mem_append_right _⟩
  { x with
    log := congrArg _ x.log
    cells := x.cells.trans cells.symm
    links := fun y => by
      by_cases e : y = (i, l)
      · simp only [e, update_self, hk]
      · simp only [update_of_ne e, x.links]
    cover := fun i ct o => x.cover i ct (by unfold Opened at o ⊢; rwa [← m.opened])
    sent := fun ct k i h => (x.sent ct k i (by rwa [← m.sent])).more m
    both := fun G hG n e b he hb => (x.both G hG n e b he hb).more m rfl }
end Rime.BoundSessions.Share.Box
