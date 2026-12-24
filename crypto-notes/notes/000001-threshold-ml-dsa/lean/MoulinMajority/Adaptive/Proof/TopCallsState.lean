import MoulinMajority.Adaptive.Model.Game
import MoulinMajority.Adaptive.Proof.TopCallsFlow
import MoulinMajority.Adaptive.Static.Proof.TopCallsAnswer
/-! # The calls after the commit point, for hooks that keep notes -/
noncomputable section
namespace MoulinMajority.Adaptive.Calls
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one)
open Common.Hop.Pass (spends_up)
variable {G : Setup} {Q ν α β : Type} {R : Q → Type} {c : Q → Bool}

/-- From all notes the program makes at most n calls, and its result meets P. -/
def Pays (c : Q → Bool) (p : StateT ν (Prog Q R) α) (n : ℕ) (P : α → Prop) : Prop := ∀ N, Law.Spends c (p.run N) n fun y _ => P y.1
theorem pays_pure {a : α} {n : ℕ} {P : α → Prop} (h : P a) : Pays c (pure a : StateT ν (Prog Q R) α) n P := fun _ => h
theorem Pays.up {p : StateT ν (Prog Q R) α} {n n' : ℕ} {P P' : α → Prop} (h : Pays c p n P) (l : n ≤ n') (i : ∀ a, P a → P' a) :
    Pays c p n' P' := fun N => spends_up (h N) l fun y _ _ e _ => i y.1 e
theorem Pays.bind {p : StateT ν (Prog Q R) α} {f : α → StateT ν (Prog Q R) β} {k m n : ℕ} {P : α → Prop} {P' : β → Prop}
    (h : Pays c p k P) (h' : ∀ a, P a → Pays c (f a) m P') (l : k + m ≤ n) : Pays c (p >>= f) n P' := fun N =>
  Law.spends_bind.2 (spends_up (h N) (by omega) fun y _ _ e u => spends_up (h' y.1 e y.2) (by omega) fun _ _ _ h _ => h)
theorem Pays.map {p : StateT ν (Prog Q R) α} {f : α → β} {n : ℕ} {P : β → Prop} (h : Pays c p n fun a => P (f a)) :
    Pays c (f <$> p) n P := fun N => Law.spends_bind.2 (h N)

def Calm (s : State G) : Prop := ∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, Tame (k r l)
structure Counts (η : Hooks G (StateT ν (Prog Q R))) (c : Q → Bool) (a b : ℕ) : Prop where
  lift : ∀ {β : Type} (p : X β) n (P : β → Prop), Law.Calls (fun _ => true) p n → Leaves P p → Pays c (η.lift p) (a * n) P
  wide : ∀ h, Pays c (η.wideMask h) 0 fun _ => True
  before : ∀ r x s, Calm s → Pays c (η.before r x s) (a * extra x + if x.costly then b else 0) Calm
theorem calm_set {s : State G} (h : Calm s) (i : ℕ) (y : OnlineRun G) (hy : ∀ k ∈ y.wait, ∀ r l, Tame (k r l)) :
    ∀ a ∈ s.runs.set i y, ∀ k ∈ a.wait, ∀ r l, Tame (k r l) := fun a ha =>
  (List.mem_or_eq_of_mem_set ha).elim (h a) fun e => e ▸ hy
theorem calm_modify {s : State G} (h : Calm s) (i : ℕ) (x : Option ReadyBatch) :
    Calm { s with runs := s.runs.modify i ({ · with result := x }) } := by
  intro a ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  rw [List.getElem?_modify] at hj
  cases e : s.runs[j]? with
  | none => simp [e] at hj
  | some y =>
    simp only [e] at hj
    have hy := h y (List.mem_iff_getElem?.2 ⟨j, e⟩)
    split_ifs at hj <;> (cases hj; exact hy)
theorem calm_append {s : List (OnlineRun G)} (h : ∀ a ∈ s, ∀ k ∈ a.wait, ∀ r l, Tame (k r l)) (y : OnlineRun G)
    (hy : y.wait = none) : ∀ a ∈ s ++ [y], ∀ k ∈ a.wait, ∀ r l, Tame (k r l) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · rw [List.mem_singleton.1 ha, hy]; intro k hk; cases hk
/-- A map of the runs that keeps or drops what they wait for. -/
theorem calm_runs {s s' : State G} (h : Calm s) (f : OnlineRun G → OnlineRun G) (e : s'.runs = s.runs.map f)
    (hf : ∀ b, (f b).wait = b.wait ∨ (f b).wait = none) : Calm s' := by
  intro a ha k hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (e ▸ ha)
  rcases hf b with u | u <;> rw [u] at hk
  exacts [h b hb k hk, nomatch hk]

variable [Bad] {η : Hooks G (StateT ν (Prog Q R))} {a b : ℕ} (hη : Counts η c a b)
include hη
theorem pays_settle (i : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ (s : State G) (n : ℕ), Calm s → Fine p n (fun _ _ => True) →
    Pays c (State.settle η i p s) (a * n + b) fun y => Calm y.2 := by
  induction p with
  | done x => intro s n hs _; exact pays_pure (calm_modify hs i x)
  | fail => intro s n hs _; exact pays_pure hs
  | send f k ih =>
    intro s n hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact pays_pure hs
    | some r =>
      refine (hη.before r f.step s hs).bind (m := 0) (fun s' h' => pays_pure ?_) ?_
      · exact calm_set h' i _ fun k' hk' r l => by cases hk'; exact hp.2 r l
      · have := Nat.mul_le_mul_left a hp.1
        split <;> omega
  | ask x k ih =>
    intro s n hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact pays_pure hs
    | some r =>
      have e : a * (n - x.cost) + a * x.cost = a * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hp.1]
      refine (hη.lift _ _ _ (calls_serve s r x) (leaves_serve s r x)).bind (fun y hy => ih y.1 y.2 (n - x.cost) ?_ (hp.2 y.1)) (by omega)
      unfold Calm; rw [show y.2.runs = s.runs from hy]; exact hs
theorem pays_settle_plain (i : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) (hs : Calm s) (hp : p.Plain)
    (hc : Tame p) : Pays c (State.settle η i p s) 0 fun y => Calm y.2 := by
  cases p with
  | send f k =>
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact pays_pure hs
    | some r =>
      have e : f.step.costly = false := hp
      have e' : extra f.step = 0 := by revert e; cases f.step <;> simp [Step.costly, extra]
      exact (hη.before r f.step s hs).bind (m := 0) (fun s' h' => pays_pure
        (calm_set h' i _ fun k' hk' r l => by cases hk'; exact hc.2 r l)) (by simp [e, e'])
  | _ => exact hp.elim
theorem pays_enter (e : Entry G) (s : State G) (hs : Calm s) : Pays c (State.enter η e s) 0 fun y => Calm y.2 := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  have go (p : PostCommit G (Option ReadyBatch)) (own : OutputShares) (hp : p.Plain) (hc : Tame p) :
      Pays c (State.settle η s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (no, own), [], none, none⟩] }) 0 fun y => Calm y.2 :=
    pays_settle_plain hη _ _ _ (calm_append hs _ rfl) hp hc
  cases t with
  | keygen ρ =>
    simp only [State.enter]
    exact Pays.bind (m := 0) (P := fun y => y.2.Plain ∧ Tame y.2) (Pays.map ((hη.wide _).up le_rfl fun w _ =>
      ⟨(plain_keying ..).map _, calm_map (calm_keying (.keygen ρ) j _ no of) _⟩)) (fun y hy => go _ _ hy.1 hy.2) le_rfl
  | batch S key K =>
    simp only [State.enter]
    exact go _ _ ((plain_loading ..).map _) (calm_map (calm_loading (.batch S key K) j key _ told) _)
  | reshare S key ρ =>
    simp only [State.enter]
    exact go _ _ ((plain_handing ..).map _) (calm_map (calm_handing (.reshare S key ρ) j key ρ no) _)
theorem pays_answer (x : OnlineMove G) (s : State G) (hs : Calm s) : Pays c (State.answer η x s) (a * 1024 + b) fun y => Calm y.2 := by
  cases x with
  | ora z =>
    simp only [State.answer]
    exact Pays.map ((hη.lift _ 1 (fun _ => True) (calls_one _) fun _ => trivial).up (by omega) fun _ _ => hs)
  | look => exact pays_pure hs
  | next i r p =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact pays_pure hs
    | some run =>
      dsimp only
      have hrun := hs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases ht : run.take s.tags (fun _ => False) r p with
      | none => exact pays_pure hs
      | some y =>
        dsimp only
        cases y with
        | inl w => exact pays_pure (calm_set hs i _ fun k hk => by cases hk)
        | inr q =>
          obtain ⟨k, hk, l, rfl⟩ := take_gives_inr ht
          refine pays_settle hη i _ _ 1024 ?_ (hrun k hk r l)
          exact calm_set hs i _ fun k hk => by cases hk
  | sign i ts msg =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact pays_pure hs
    | some run =>
      dsimp only
      have hrun := hs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases hk : run.result with
      | none => exact pays_pure hs
      | some o =>
        cases o with
        | none => exact pays_pure hs
        | some pool =>
          dsimp only
          split_ifs
          all_goals first
            | exact pays_pure hs
            | exact pays_settle hη _ _ _ 1024 (calm_append (calm_set hs i
                { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
                ⟨run.party, ⟨run.transcript.task, { request := (ts, msg) } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl)
                (calm_map (calm_signing ..) _)
theorem pays_open (i : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) (hs : Calm s) :
    Pays c (State.open η i ts msg s) (a * 1024 + b) fun y => Calm y.2 := by
  simp only [State.open]
  cases hr : s.runs[i]? with
  | none => exact pays_pure hs
  | some run =>
    dsimp only
    have hrun := hs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
    cases hk : run.result with
    | none => exact pays_pure hs
    | some o =>
      cases o with
      | none => exact pays_pure hs
      | some pool =>
        dsimp only
        split_ifs
        · exact Pays.map (pays_settle hη _ _ _ 1024 (calm_append (calm_set hs i
            { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
            ⟨run.party, ⟨run.transcript.task, { request := (ts, msg) } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl)
            (calm_map (calm_signing ..) _))
        · exact pays_pure hs
end MoulinMajority.Adaptive.Calls
