import MoulinHelped.Proof.Combined.KemRowCoreFlow
import MoulinHelped.Proof.RealXAboveMarks
import MoulinHelped.Proof.RealYCount
open MoulinMajority
noncomputable section
namespace MoulinHelped.OnBytes.KemSolverCalls
open Classical Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove MoulinHelped.ByteMove.YCount
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def Sparse (s : State G) : Prop := (∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, Few (k r l) 1 fun _ _ => True) ∧
  ∀ w ∈ s.fast.waits, ∀ r l, Few (w.2 r l) 1 fun _ _ => True
theorem sparse_init : Sparse (GameState.init : GameState G).2 := ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩

section
variable {Q β γ : Type} {R : Q → Type}
theorem ends_map {P : γ → Prop} {p : Prog Q R β} {f : β → γ} (h : YCount.Ends (fun r => P (f r)) p) : YCount.Ends P (f <$> p) :=
  ends_bind (f := fun r => pure (f r)) h
theorem ends_of_spends {c : Q → Bool} {P : β → Prop} {p : Prog Q R β} {n : ℕ} (h : Law.Spends c p n fun r _ => P r) : YCount.Ends P p := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h.2 r)
theorem spends_of_ends {P : β → Prop} {p : Prog Q R β} {n : ℕ} (h : YCount.Ends P p) : Law.Spends (fun _ => false) p n fun r _ => P r := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨Nat.zero_le _, fun r => ih r (h r)⟩
end

def Capped (n : ℕ) (s : State G) : Prop := Sparse s ∧ s.reports.length ≤ n
theorem sparse_set {s : State G} (h : Sparse s) (i : ℕ) (y : OnlineRun G) (hy : ∀ k ∈ y.wait, ∀ r l, Few (k r l) 1 fun _ _ => True) :
    ∀ a ∈ s.runs.set i y, ∀ k ∈ a.wait, ∀ r l, Few (k r l) 1 fun _ _ => True := fun a ha =>
  (List.mem_or_eq_of_mem_set ha).elim (h.1 a) fun e => e ▸ hy
theorem sparse_modify {s : State G} (h : Sparse s) (i : ℕ) (f : OnlineRun G → OnlineRun G) (hf : ∀ a, (f a).wait = a.wait) :
    Sparse { s with runs := s.runs.modify i f } := by
  refine ⟨fun a ha => ?_, h.2⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  rw [List.getElem?_modify] at hj
  cases e : s.runs[j]? with
  | none => simp [e] at hj
  | some y =>
    simp only [e] at hj
    have hy := h.1 y (List.mem_iff_getElem?.2 ⟨j, e⟩)
    split_ifs at hj <;> cases hj
    · rw [hf]; exact hy
    · exact hy
theorem sparse_append {s : List (OnlineRun G)} (h : ∀ a ∈ s, ∀ k ∈ a.wait, ∀ r l, Few (k r l) 1 fun _ _ => True) (y : OnlineRun G)
    (hy : y.wait = none) : ∀ a ∈ s ++ [y], ∀ k ∈ a.wait, ∀ r l, Few (k r l) 1 fun _ _ => True := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · rw [List.mem_singleton.1 ha, hy]; intro k hk; cases hk
theorem ends_serve (s : State G) (a : OnlineRun G) (x : Ask) :
    YCount.Ends (fun y : x.Ans × State G => y.2.runs = s.runs ∧ y.2.reports.length = s.reports.length + added x ∧ y.2.fast = s.fast)
      (s.serve a x) := by
  cases x <;> first | exact ends_map (ends_all (fun _ => ⟨rfl, rfl, rfl⟩) _) | exact ⟨rfl, rfl, rfl⟩
theorem sparse_serve {s s' : State G} (h : Sparse s) (e : s'.runs = s.runs) (e' : s'.fast = s.fast) : Sparse s' := by
  unfold Sparse; rw [e, e']; exact h

def Keeps (η : Hooks G X) : Prop := (∀ {β : Type} (p : X β), η.lift p = p) ∧ ∀ a f x (s : State G),
  YCount.Ends (fun y : Vals × State G => y.2.runs = s.runs ∧ y.2.reports = s.reports ∧ y.2.fast.waits = s.fast.waits) (η.pad a f x s)
theorem keeps_real (v : Bool → X Vals) : Keeps ({ realHooks with wideMask := v } : Hooks G X) := by
  refine ⟨fun _ => rfl, fun a f x s => ?_⟩
  show YCount.Ends _ (State.padded a f x s)
  unfold State.padded
  split_ifs
  · exact ends_bind (ends_all (fun _ => ⟨rfl, rfl, rfl⟩) _)
  · exact ⟨rfl, rfl, rfl⟩
theorem keeps_bared : Keeps (bared : Hooks G X) := by
  refine ⟨fun _ => rfl, fun a f x s => ?_⟩
  show YCount.Ends _ (State.bare a f x s)
  unfold State.bare
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩
variable {η : Hooks G X} (hη : Keeps η)
include hη
theorem ends_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) : ∀ (s : State G) (n B : ℕ), Capped B s → Few p n (fun _ _ => True) →
    YCount.Ends (fun y => Capped (B + n) y.2) (State.fastSettle η c x p s) := by
  induction p with
  | done _ => intro s n B hs _; exact ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
  | fail => intro s n B hs _; exact ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
  | send f k ih =>
    intro s n B hs hp
    simp only [State.fastSettle]
    cases hr : s.runs[c]? with
    | none => exact ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
    | some a =>
      refine ends_map ((hη.2 a f x s).mono fun ⟨u, s'⟩ h => ?_)
      obtain ⟨e₁, e₂, e₃⟩ := h
      refine ⟨⟨fun b hb => ?_, fun w hw => ?_⟩, ?_⟩
      · rw [e₁] at hb
        exact sparse_set hs.1 c { a with log := (f, { sum := u }) :: a.log } (hs.1.1 a (List.mem_iff_getElem?.2 ⟨c, hr⟩)) b hb
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact hp
        · rw [e₃] at hw; exact hs.1.2 w hw
      · show s'.reports.length ≤ _; rw [e₂]; exact hs.2.trans (Nat.le_add_right ..)
  | ask z k ih =>
    intro s n B hs hp
    simp only [State.fastSettle]
    cases hr : s.runs[c]? with
    | none => exact ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
    | some a =>
      simp only [Option.elim]
      rw [hη.1]
      refine ends_bind ((ends_serve s a z).mono fun ⟨y, s'⟩ hy => ?_)
      have hs' : Capped (B + added z) s' := ⟨sparse_serve hs.1 hy.1 hy.2.2, hy.2.1.trans_le (Nat.add_le_add_right hs.2 _)⟩
      exact (ih y s' _ _ hs' (hp.2 y)).mono fun _ h => ⟨h.1, h.2.trans (by have := hp.1; omega)⟩
theorem ends_short {B : ℕ} (x : OnlineMove G) (hx : (x matches .fastSign ..) ∨ x matches .fastNext ..) (s : State G) (hs : Capped B s) :
    YCount.Ends (fun y => Capped (B + 1) y.2) (State.answer η x s) := by
  have up : Capped (B + 1) s := ⟨hs.1, hs.2.trans (Nat.le_succ _)⟩
  cases x with
  | fastSign i ts msg x =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact up
    | some run =>
      dsimp only
      cases hk : run.result with
      | none => exact up
      | some o =>
        cases o with
        | none => exact up
        | some pool =>
          dsimp only
          split_ifs
          all_goals first
            | exact up
            | exact ends_brief hη _ _ _ _ 0 (B + 1) ⟨⟨sparse_append (sparse_set hs.1 i
                { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) }
                  (hs.1.1 run (List.mem_iff_getElem?.2 ⟨i, hr⟩)))
                ⟨run.party, ⟨run.transcript.task, { request := (ts, msg), fast := true } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl, hs.1.2⟩, up.2⟩
                (few_short ..)
  | fastNext i r x =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact up
    | some run =>
      cases hw : s.fast.waits.lookup i with
      | none => exact up
      | some k =>
        dsimp only
        have m : (i, k) ∈ s.fast.waits := by obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hw; simp [e]
        exact ends_brief hη _ _ _ _ 1 B ⟨⟨sparse_set hs.1 i _ (hs.1.1 run (List.mem_iff_getElem?.2 ⟨i, hr⟩)),
          fun w hw' => hs.1.2 w (List.mem_filter.1 hw').1⟩, hs.2⟩ (hs.1.2 _ m r 0)
  | _ => simp at hx
omit hη

abbrev hooks (v : Bool → X Vals) : Hooks G X := { realHooks with wideMask := v }
variable (v : Bool → X Vals) {B : ℕ}
theorem ends_settle (i : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ (s : State G) (n B : ℕ), Capped B s → Few p n (fun _ _ => True) →
    YCount.Ends (fun y => Capped (B + n) y.2) (State.settle (hooks v) i p s) := by
  induction p with
  | done x => intro s n B hs _; exact ⟨sparse_modify hs.1 i _ fun _ => rfl, hs.2.trans (Nat.le_add_right ..)⟩
  | fail => intro s n B hs _; exact ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
  | send f k ih =>
    intro s n B hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
    | some r => exact ⟨⟨sparse_set hs.1 i _ fun k' hk' r l => by cases hk'; exact hp r l, hs.1.2⟩, hs.2.trans (Nat.le_add_right ..)⟩
  | ask x k ih =>
    intro s n B hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact ⟨hs.1, hs.2.trans (Nat.le_add_right ..)⟩
    | some r =>
      refine ends_bind ((ends_serve s r x).mono fun ⟨y, s'⟩ hy => ?_)
      have hs' : Capped (B + added x) s' :=
        ⟨sparse_serve hs.1 hy.1 hy.2.2, hy.2.1.trans_le (Nat.add_le_add_right hs.2 _)⟩
      exact (ih y s' _ _ hs' (hp.2 y)).mono fun _ h => ⟨h.1, h.2.trans (by have := hp.1; omega)⟩
theorem ends_enter (e : Entry G) (s : State G) (hs : Capped B s) : YCount.Ends (fun y => Capped B y.2) (State.enter (hooks v) e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  have go (p : PostCommit G (Option ReadyBatch)) (own : OutputShares) (hp : Few p 0 fun _ _ => True) : YCount.Ends (fun y => Capped B y.2)
      (State.settle (hooks v) s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (no, own), [], none, none⟩] }) :=
    ends_settle v _ p _ 0 B ⟨⟨sparse_append hs.1.1 _ rfl, hs.1.2⟩, hs.2⟩ hp
  cases t with
  | keygen ρ =>
    simp only [State.enter]
    exact ends_bind (ends_map (ends_all (fun w => go _ _ (few_map (few_keying (.keygen ρ) j _ no of))) _))
  | batch S key K =>
    simp only [State.enter]
    exact go _ _ (few_map (few_loading (.batch S key K) j key _ told))
  | reshare S key ρ =>
    simp only [State.enter]
    exact go _ _ (few_map (few_handing (.reshare S key ρ) j key ρ no))
theorem ends_answer (x : OnlineMove G) (s : State G) (hs : Capped B s) :
    YCount.Ends (fun y => Capped (B + 1) y.2) (State.answer (hooks v) x s) := by
  have up : Capped (B + 1) s := ⟨hs.1, hs.2.trans (Nat.le_succ _)⟩
  cases x with
  | ora z => exact ends_map (ends_all (fun _ => up) _)
  | look => exact up
  | next i r p =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact up
    | some run =>
      dsimp only
      have hrun := hs.1.1 run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases ht : run.take s.tags (fun _ => False) r p with
      | none => exact up
      | some y =>
        dsimp only
        cases y with
        | inl w => exact ⟨⟨sparse_set hs.1 i _ fun k hk => (by cases hk), hs.1.2⟩, up.2⟩
        | inr q =>
          obtain ⟨k, hk, l, rfl⟩ := take_gives_inr ht
          exact ends_settle v i _ _ 1 B ⟨⟨sparse_set hs.1 i _ fun k hk => (by cases hk), hs.1.2⟩, hs.2⟩ (hrun k hk r l)
  | sign i ts msg =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact up
    | some run =>
      dsimp only
      have hrun := hs.1.1 run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases hk : run.result with
      | none => exact up
      | some o =>
        cases o with
        | none => exact up
        | some pool =>
          dsimp only
          split_ifs
          all_goals first
            | exact up
            | exact ends_settle v _ _ _ 0 (B + 1) ⟨⟨sparse_append (sparse_set hs.1 i
                { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
                ⟨run.party, ⟨run.transcript.task, { request := (ts, msg) } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl, hs.1.2⟩, up.2⟩
                (few_map (few_signing ..))
  | fastSign c ts msg x => exact ends_short (keeps_real v) _ (.inl rfl) s hs
  | fastNext c r x => exact ends_short (keeps_real v) _ (.inr rfl) s hs
  | peek c r =>
    simp only [State.answer]
    cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> first | exact up | exact ends_map (ends_all (fun _ => up) _)

abbrev loud : Mode G (StateT (State G) X) := mode (hooks v) fun _ _ _ => pure 0
def still : Mode G (StateT (State G) X) :=
  { loud v with online := fun x s => (fun y => (y.1, s)) <$> State.answer (hooks v) x s }
theorem still_counts : (still v).Counts (fun _ => false) (Capped (G := G) B) 0 0 where
  table _ _ hs := spends_of_ends (ends_map (ends_all (fun _ => hs) _))
  dith _ _ _ hs := spends_of_ends (ends_map (ends_all (fun _ => hs) _))
  takes _ _ _ hs := hs
  first _ _ _ _ _ hs := hs
  enter e s hs := spends_of_ends (ends_enter v e s hs)
  after _ _ hs := spends_of_ends (ends_map (ends_all (fun _ => hs) _))
theorem settle_still (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    World.settle w (loud v) c a p = World.settle w (still v) c a p := by
  cases p <;> rfl
theorem ends_move (x : Move G) (z : GameState G) (hz : z.1.Oks) (hs : Capped B z.2) :
    YCount.Ends (fun y => Capped (B + 1) y.2.2) (host (loud v) x z) := by
  have early (e : answer Task.plan (loud v) x z.1 = answer Task.plan (still v) x z.1) :
      YCount.Ends (fun y => Capped (B + 1) y.2.2) (host (loud v) x z) := by
    unfold host
    rw [e]
    exact ends_map ((ends_of_spends (spends_answerW (still_counts v) Task.plan x z.1 z.2 hz hs le_rfl)).mono
      fun _ h => ⟨h.2.1, h.2.2.trans (Nat.le_succ _)⟩)
  cases x with
  | online x => exact ends_map (ends_map (ends_answer v x z.2 hs))
  | look => exact early rfl
  | abort c => exact early rfl
  | start j t => exact early (by simp only [answer, settle_still]; rfl)
  | reply c r p => exact early (by simp only [answer, settle_still]; rfl)

theorem core_reports {α : Type} (last : α → State G → X Bool) (y : StepCall G ⊕ SecretCall G) (t : GameState G) (hc : Calm t)
    (hs : Sparse t.2) : YCount.Ends (fun r => Sparse r.2.2 ∧ r.2.2.reports.length ≤ t.2.reports.length + 1)
      ((core last).host y t) := by
  obtain ⟨w, s⟩ := t
  have at' : Capped s.reports.length s := ⟨hs, le_rfl⟩
  have up : Capped (s.reports.length + 1) s := ⟨hs, Nat.le_succ _⟩
  rcases y with b | x
  · refine ends_via _ ?_
    rcases b with (x | ⟨c, r, p, d, u⟩ | ⟨c, r, p⟩ | ⟨c, ts, m, x⟩ | ⟨c, r, x⟩)
    · exact ends_move (fun _ => drawWideMask) x (w, s) hc.1 at'
    · dsimp only [StepCall.answer]
      split
      · rename_i a hr
        have ha : a.transcript.task.Ok := hc.1 a (List.mem_iff_getElem?.2 ⟨c, hr⟩)
        split
        · rename_i y hy
          refine ends_map ?_
          rw [settle_still fun _ => pure u]
          refine (ends_of_spends (spends_wsettle (still_counts fun _ => pure u) w c _ y s hc.1 ?_ at')).mono fun _ h => ?_
          exacts [ha, ⟨h.2.1, h.2.2.trans (Nat.le_succ _)⟩]
        · exact up
      · exact up
    · dsimp only [StepCall.answer]
      split
      · rename_i a hr
        have hrun := hs.1 a (List.mem_iff_getElem?.2 ⟨c, hr⟩)
        split
        · rename_i y hy
          have hs' : Sparse { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } :=
            ⟨sparse_set hs c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } (fun k hk => by cases hk), hs.2⟩
          cases y with
          | inl x => exact ⟨hs', up.2⟩
          | inr q =>
            obtain ⟨kk, hk, l, rfl⟩ := take_gives_inr hy
            exact ends_map (ends_settle (fun _ => drawWideMask) c _
              { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } 1 _ ⟨hs', le_rfl⟩
              (hrun kk hk r l))
        · exact up
      · exact up
    · exact ends_map (ends_short keeps_bared (.fastSign c ts m x) (.inl rfl) s at')
    · exact ends_map (ends_short keeps_bared (.fastNext c r x) (.inr rfl) s at')
  · exact fun _ => up
end MoulinHelped.OnBytes.KemSolverCalls
