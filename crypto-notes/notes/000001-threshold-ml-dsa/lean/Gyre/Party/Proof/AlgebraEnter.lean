import Gyre.Party.Proof.AlgebraProgram
import Gyre.Engine.Proof.Guard
/-! # A member enters the nodes that the engine's program reaches -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Circuit (Circ)
open Gyre.Engine (Setup Ext Plan Suite View Event programIn bySums byShows folds check spend)
variable {p : Setup} {S α : Type}

/-- No lock follows a lock, and a message is asked for, or the program stops, after shares go to the coordinator. -/
def Tame : Plan S → Prop
  | .sum _ k | .show _ _ k => ∀ o, Tame (k o)
  | .coin k => ∀ r, Tame (k r)
  | .echo k => Tame k
  | .tell _ k => (k.front.1 = 6 ∨ k.front.1 = 8) ∧ Tame k
  | .lock k => k.front.1 ≠ 5 ∧ Tame k
  | .ask k => ∀ m, Tame (k m)
  | _ => True
theorem Tame.pre {c : Plan S} (h : Tame c) (e : Event p) : Tame (c.pre e) := by
  cases c <;> cases e <;> first | trivial | exact h _ | exact h.2
theorem Tame.settle {c : Plan S} (h : Tame c) : Tame c.settle.1 := by cases c <;> first | exact h | exact h.2
theorem Tame.marks {c : Plan S} (h : Tame c) (V : View p) : Tame (marks c V).1 := by
  induction V using List.reverseRecOn with
  | nil => exact h
  | append_singleton V e ih => rw [marks_append]; exact (ih.pre e).settle

theorem tame_ite {c : Prop} {_ : Decidable c} {a b : Plan S} (ha : Tame a) (hb : Tame b) : Tame (if c then a else b) := by
  split_ifs <;> assumption
theorem tame_stop : Tame (.stop : Plan S) := trivial
theorem tame_ends {v : List S} {note k} (h : ∀ o, Tame (k o)) : Tame (.echo (.show v note k)) := h

section Programs
variable [CommRing S] [Algebra Fq S]
theorem tame_bySums {k : α → List (Engine.Claim S) → Plan S} (hk : ∀ a cs, Tame (k a cs)) (c : Circ S α) (cs) :
    Tame (bySums k c cs) := by
  induction c generalizing cs with
  | ret a => exact hk a cs
  | ask r c ih => exact fun o => ih o _
omit [CommRing S] [Algebra Fq S] in
theorem tame_byShows {k : α → Plan S} (hk : ∀ a, Tame (k a)) (c : Circ S α) (note) : Tame (byShows k c note) := by
  induction c generalizing note with
  | ret a => exact hk a
  | ask r c ih => exact fun o => ih o _
theorem tame_fold {n m w} {l X Y : ℕ → Ext S} {Z k} (h : ∀ r X Y Z, Tame (k r X Y Z)) : Tame (Engine.fold n m w l X Y Z k) :=
  fun _ _ => h ..
theorem tame_folds (τ : ℕ → S) {k : Plan S} (hk : Tame (.lock k)) (i m w X Y Z) : Tame (folds τ k i m w X Y Z) := by
  have last : ∀ (X Y : ℕ → Ext S) (Z : Ext S), Tame (Engine.fold 2 1 0 (fun u => Ext.read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop) := by
    intro X Y Z
    refine tame_fold fun r F G E => ?_
    with_reducible refine tame_ite tame_stop (tame_ends fun o => ?_)
    with_reducible exact tame_ite hk tame_stop
  induction i generalizing m w X Y Z with
  | zero => rw [folds]; exact last X Y Z; intro _ _ h; cases h
  | succ i ih =>
    match m with
    | m + 2 => rw [folds]; exact tame_fold fun r X Y Z => ih _ _ _ _ _
    | 0 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
    | 1 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
theorem tame_check (τ : ℕ → S) (cs) {k : Plan S} (hk : Tame (.lock k)) : Tame (check τ cs k) := by
  unfold check; split_ifs
  · trivial
  · exact fun _ => tame_folds τ hk ..
theorem spend_none (Γ : Suite) (H pk t) (s1 : Vec 5 S) (w n rs) :
    (spend Γ H pk t s1 w n none rs).front.1 = 6 ∨ (spend Γ H pk t s1 w n none rs).front.1 = 8 := by
  cases n <;> cases rs <;> simp [spend, Plan.front]
theorem tame_spend (Γ : Suite) (H pk t) (s1 : Vec 5 S) (w n m rs) : Tame (spend Γ H pk t s1 w n m rs) := by
  induction n generalizing m rs with
  | zero => simp [spend, Tame]
  | succ n ih =>
    rcases rs with _ | ⟨r, rs⟩
    · simp [spend, Tame]
    cases m
    · rw [spend]; exact fun _ => ih ..
    · rw [spend]
      refine tame_byShows (fun left => ?_) ..
      split
      · exact ⟨spend_none .., ih ..⟩
      · exact ih ..
theorem tame_programIn (Γ : Suite) (H E n) (s1 : Vec 5 S) (τ : ℕ → S) (task : Engine.Task p) : Tame (programIn Γ H E n s1 τ task) := by
  cases task <;> simp only [programIn] <;> split_ifs
  · refine tame_bySums (fun k cs => tame_check τ cs ?_) ..
    cases k
    · exact ⟨by simp [Plan.front], trivial⟩
    · exact ⟨by simp [Plan.front], tame_byShows (fun _ => by trivial) ..⟩
  · trivial
  · exact tame_bySums (fun left cs => tame_check τ cs
      ⟨(spend_none ..).elim (fun e => e.trans_ne (by decide)) fun e => e.trans_ne (by decide), tame_spend ..⟩) ..
  · trivial
end Programs

variable (O : Oracles) (E : Rho → Mat) (Ends : Rho → Prop)
/-- The events that a member takes by itself when it enters a node with the view V. -/
def taken (p : Setup) : Bytes → Plan Fq → View p
  | V, .coin k => .coin (O.challenge V) :: taken p (O.view V 14 (pack (List.ofFn (O.challenge V)))) (k (O.challenge V))
  | V, .lock k => taken p V k
  | _, .tell .. => [.told]
  | _, _ => []
/-- Outside resharing, a member ends at the node, the lock and the number of the opening that the events give. It has left the
program once it has stored its share. -/
theorem enter_marks {x : Member} (kind : x.task.kind ≠ .reshare) (me req) {c : Plan Fq} (h : Tame c) (r : Run) :
    ∃ r', (x.enter O E Ends me req r c).2.phase = .running r' ∧
      let y := (taken O p r.view c).foldl advance (arrive c r.locked r.shown)
      r'.plan = (if y.1.front.1 = 7 then .stop else y.1) ∧ (r'.locked, r'.shown) = y.2 ∧
        r'.members = r.members ∧ r'.got = r.got ∧ r'.vote = r.vote := by
  induction c generalizing r with
  | coin k ih =>
    have : arrive (.coin k) r.locked r.shown = (.coin k, r.locked, r.shown) := by simp [arrive, Plan.settle, shownAt, Plan.front]
    rw [this]
    exact ih _ (h _) { r with view := O.view r.view 14 (pack (List.ofFn (O.challenge r.view))) }
  | lock k ih =>
    have : arrive (.lock k) r.locked r.shown = arrive k true r.shown := by
      have := h.1
      cases k <;> simp_all [arrive, Plan.settle, Plan.front]
    rw [this]
    exact ih h.2 { r with locked := true }
  | tell v k =>
    refine ⟨_, by rw [Member.enter, if_neg kind]; rfl, ?_⟩
    have := h.1
    cases k <;> simp_all [taken, advance, arrive, Plan.settle, Plan.pre, shownAt, Plan.front]
  | store rho t s1 =>
    refine ⟨{ r with plan := .stop }, rfl, ?_⟩
    simp [taken, arrive, Plan.settle, shownAt, Plan.front]
  | «show» => exact ⟨_, rfl, by simp [taken, arrive, Plan.settle, shownAt, Plan.front]; congr⟩
  | _ => exact ⟨_, rfl, by simp [taken, arrive, Plan.settle, shownAt, Plan.front]⟩
/-- A program begins at its first node, with no lock and no opening. -/
theorem arrive_programIn (Γ : Suite) (H n) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (task : Engine.Task p) :
    arrive (programIn Γ H E n s1 τ task) false 0 = (programIn Γ H E n s1 τ task, false, 0) := by
  have := Engine.pre_programIn Γ H E n s1 τ task
  generalize programIn Γ H E n s1 τ task = c at this
  cases c <;> simp_all [arrive, Plan.settle, shownAt, Plan.front, Engine.Pre]
end Gyre.Party
