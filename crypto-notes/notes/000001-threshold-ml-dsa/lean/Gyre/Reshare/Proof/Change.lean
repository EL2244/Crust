import Gyre.Engine.Proof.Change
import Gyre.Reshare.Proof.Inv
import Gyre.Reshare.Proof.Pick
/-! # The changes of state that one move of the real game can make -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup}

def State.next (s : State p) (n : ℕ) (x : Proc p) (e : Event p) : State p :=
  { s with procs := s.procs.set n { x with view := x.view ++ [e] } }
def State.halt (s : State p) (n : ℕ) (x : Proc p) : State p := { s with procs := s.procs.set n { x with halted := true } }
def State.say (s : State p) (j : Party p) (sid : Sid p) (y : Statement p) : State p := { s with said := (j, sid, y) :: s.said }
/-- The list of first releases after a release at `V` with a note of `k` attempts. -/
def State.mark (s : State p) (sid : Sid p) (V : View p) (k : ℕ) : State p :=
  { s with first := if ∃ k, (sid, V, k) ∈ s.first then s.first else (sid, V, k) :: s.first }
def State.keep (s : State p) (j : Party p) (name : Name p) (v : Vec 5 Fq) : State p := { s with disk := s.disk ++ [(j, name, v)] }
/-- Process `n` is `x`, and it has joined the batch with the members `M`. -/
structure Acts (s : State p) (n : ℕ) (x : Proc p) (M : Members p) : Prop where
  proc : s.procs[n]? = some x
  joined : x.members = some M
/-- Member `j` accepts the header `k` of dealer `i`. -/
def Fine (ω : Coins p) (s : State p) (sid : Sid p) (h : Party p → Option (Header p)) (j i : Party p) (k : Header p) : Prop :=
  (if i ∈ p.C then k.points.isSome = true ∧ sid.1.com.cut k.sigma = k.sigma else
    ∃ m ∈ sid.2 i, ∃ y ∈ s.procs[m]?, y.members = some sid.2 ∧ y.own = some k) ∧
  ∑ e, sid.1.com.point j ^ e.val • k.sigma e = total k.gamma (pointsOf ω sid h i j)
/-- The rule of a robust opening at member `j`. -/
structure Takes (s : State p) (sid : Sid p) (j : Party p) (V : View p) (v : List Fq) (P : List (Poly p)) : Prop where
  length : P.length = v.length
  cut : ∀ c ∈ P, sid.1.com.cut c = c
  own : s.valid sid (.shares V (P.map (sid.1.com.at · j))) j
  many : 2 * sid.1.com.f + 1 ≤ #{i | s.valid sid (.shares V (P.map (sid.1.com.at · i))) i}
/-- The task is no resharing. -/
def Task.Plain (x : Task p) : Prop := ∀ old new, x.kind ≠ .reshare old new

variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)
/-- The polynomials that fit what newcomer `j` got from the old members `J`. -/
def Fitting (s : State p) (sid : Sid p) (old : Name p) (j : Party p) (V : View p) (J : Finset (Party p)) (v : Party p → List Fq)
    (P : Fin (5 * 256) → Poly p) : Prop := ∀ k, old.com.cut (P k) = P k ∧ ∀ i ∈ J, old.com.at (P k) i =
  (if i ∈ p.C then v i else slice (node Γ H E ω s sid i V).1.sent j).getD k 0
/-- The rule for a newcomer, at the set `J` of givers that it takes. -/
structure Receives (s : State p) (sid : Sid p) (old : Name p) (new : Committee p) (j : Party p) (V : View p) (J : Finset (Party p))
    (v : Party p → List Fq) : Prop where
  kind : sid.1.kind = .reshare old new
  honest : j ∉ p.C
  member : j ∈ new.members
  ok : sid.1.Ok
  sub : J ⊆ old.com.members
  card : 2 * old.com.f + 1 ≤ #J
  valid : ∀ i ∈ J, i ∈ p.C ∨ (i, sid, .shares V []) ∈ s.said
  fit : ∃ P, Fitting Γ H E ω s sid old j V J v P
inductive Change (s : State p) : State p → Prop
  | same : Change s s
  | start (i task) : i ∉ p.C → s.procs.length < p.procs → task.Ok → i ∈ task.com.members →
      (∀ n ∈ task.name, (s.stored i n).isSome) →
      Change s { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] }
  | deal (n : ℕ) (x : Proc p) (M γ) : s.procs[n]? = some x → x.members = none → M x.party = some n →
      (∀ i, (M i).isSome → i ∈ x.task.com.members) → x.task.com.T ≤ #{i | (M i).isSome} →
      #{i | (M i).isSome} ≤ x.task.com.T + x.task.com.f →
      (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) →
      Change s { s with procs := s.procs.set n { x with members := some M, own := some (header (rowsOf (x.task, M)) (dealt ω x.task.com n) γ) } }
  | vote (n x M) : Acts s n x M → (node Γ H E ω s (x.task, M) x.party x.view).2 = false →
      Change s ((s.halt n x).say x.party (x.task, M) .vote)
  | disclose (n x M) : Acts s n x M → (x.party, (x.task, M), .vote) ∈ s.said → x.task.com.T ≤ s.count (x.task, M) .vote →
      Change s { s with disclosed := (x.party, (x.task, M)) :: s.disclosed }
  | refuse (n x M) : Acts s n x M → x.halted = false → x.view = [] → Change s (s.halt n x)
  | test (n x M D h) : Acts s n x M → x.halted = false → x.view = [] → x.party ∈ D → x.task.com.T ≤ #D →
      (∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, Fine ω s (x.task, M) h x.party i k else h i = none) →
      Change s (s.next n x (.dealt D h))
  | sums (n x M o v k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .sum v k →
      o.length = v.length → Change s (s.next n x (.sums o))
  | coin (n x M r k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .coin k →
      Change s (s.next n x (.coin r))
  | vouch (n x M k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .echo k →
      Change s (s.say x.party (x.task, M) (.vouch x.view))
  | pass (n x M k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .echo k →
      (x.party, (x.task, M), .vouch x.view) ∈ s.said → x.task.com.T ≤ s.count (x.task, M) (.vouch x.view) →
      Change s (s.next n x .echoed)
  | message (n x M m k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .ask k →
      Change s (s.next n x (.message m))
  | showOpen (n x M v note k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, false) →
      Change s (s.say x.party (x.task, M) (.shares x.view v))
  | showLocked (n x M v note k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, true) →
      Change s ((s.mark (x.task, M) x.view note.length).say x.party (x.task, M) (.shares x.view v))
  | give (n x M v k old new) : Acts s n x M → x.halted = false → x.task.kind = .reshare old new →
      (node Γ H E ω s (x.task, M) x.party x.view).1 = .tell v k →
      Change s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view []))
  | receive (j sid V J v old new) : Receives Γ H E ω s sid old new j V J v →
      Change s (s.keep j (.moved old new sid.1.rows sid.2 V) fun k => epsilon (Fitting Γ H E ω s sid old j V J v) k 0)
  | tellOpen (n x M v k) : Acts s n x M → x.halted = false → x.task.Plain →
      node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, false) →
      Change s ((s.next n x .told).say x.party (x.task, M) (.shares x.view v))
  | tellLocked (n x M v k) : Acts s n x M → x.halted = false → x.task.Plain →
      node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true) →
      Change s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view v))
  | take (n x M P v note k) : Acts s n x M → x.halted = false →
      (node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k → Takes s (x.task, M) x.party x.view v P →
      (∀ rho t s1, k (P.map (· 0)) ≠ .store rho t s1) → Change s (s.next n x (.shown (P.map (· 0))))
  | store (n x M P v note k rho t s1) : Acts s n x M → x.halted = false →
      (node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k → Takes s (x.task, M) x.party x.view v P →
      k (P.map (· 0)) = .store rho t s1 →
      Change s ((s.next n x (.shown (P.map (· 0)))).keep x.party
        (.born x.task.com x.task.rows M (x.view ++ [.shown (P.map (· 0))]) rho t) s1)

theorem state_of_pure {r r' : List Fq} {a b : State p} {Z : Type} {V : Z → Type}
    (h : Returns (pure (r, a, ()) : Prog Z V _) (r', b, ())) : b = a := by
  have := returns_pure.1 h; simp only [Prod.mk.injEq] at this; exact this.2.1.symm
theorem state_of_map {β : Type} {r' : List Fq} {b : State p} {Z : Type} {V : Z → Type} {c : Prog Z V β}
    {f : β → List Fq × State p × Unit} (h : Returns (f <$> c) (r', b, ())) : ∃ a, b = (f a).2.1 := by
  obtain ⟨a, ha⟩ := returns_map h; exact ⟨a, by rw [ha]⟩
theorem step_change {s s' : State p} {n x M mv r} (hA : Acts s n x M)
    (h : Returns (step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω n x (x.task, M) mv s ()) (r, s', ())) :
    Change Γ H E ω s s' := by
  unfold step at h
  rcases hn : node Γ H E ω s (x.task, M) x.party x.view with ⟨c, locked⟩
  simp only [hn] at h
  split at h
  · obtain rfl := state_of_pure h
    split
    · exact .same
    · exact .vote n x M hA (by simp_all)
  · have := returns_pure.1 h
    split at this
    · rename_i hc; simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl, -⟩ := this; exact .disclose n x M hA hc.1 hc.2
    · simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl, -⟩ := this; exact .same
  · split at h
    · obtain rfl := state_of_pure h; exact .same
    · rename_i D hd hc
      obtain ⟨γ, h⟩ := returns_bind h
      obtain rfl := state_of_pure h
      have h1 : x.halted = false := by simpa using fun hx => hc (Or.inl hx)
      have h2 : x.view = [] := by by_contra hv; exact hc (Or.inr hv)
      split
      · rename_i hk
        refine .test n x M D hd hA h1 h2 hk.1 hk.2.1 fun i => ?_
        have := hk.2.2 i
        split
        · rename_i hi
          rw [if_pos hi] at this
          obtain ⟨a, k, hk1, b, c⟩ := this
          refine ⟨a, k, hk1, ?_, c⟩
          by_cases hC : i ∈ p.C
          · rw [if_pos hC] at b ⊢; exact ⟨b.1, b.2.2⟩
          · rw [if_neg hC] at b ⊢; exact b
        · rename_i hi; rwa [if_neg hi] at this
      · exact .refuse n x M hA h1 h2
  split at h
  · obtain rfl := state_of_pure h; exact .same
  rename_i hh
  have h1 : x.halted = false := by simpa using hh
  split at h
  · split at h
    · obtain ⟨a, rfl⟩ := state_of_map h; exact .same
    · obtain rfl := state_of_pure h; exact .same
  · obtain rfl := state_of_pure h
    split
    · rename_i ho; exact .sums n x M _ _ _ hA h1 (by rw [hn]) ho
    · exact .same
  · obtain ⟨a, rfl⟩ := state_of_map h; exact .coin n x M _ _ hA h1 (by rw [hn])
  · obtain rfl := state_of_pure h; exact .vouch n x M _ hA h1 (by rw [hn])
  · obtain rfl := state_of_pure h
    split
    · rename_i ho; exact .pass n x M _ hA h1 (by rw [hn]) ho.1 ho.2
    · exact .same
  · obtain rfl := state_of_pure h; exact .message n x M _ _ hA h1 (by rw [hn])
  · cases locked
    · obtain rfl := state_of_pure h; exact .showOpen n x M _ _ _ hA h1 hn
    · obtain rfl := state_of_pure h; exact .showLocked n x M _ _ _ hA h1 hn
  · split at h
    · rename_i hk; obtain rfl := state_of_pure h; exact .give n x M _ _ _ _ hA h1 hk (by rw [hn])
    · rename_i hk
      cases locked
      · obtain rfl := state_of_pure h; exact .tellOpen n x M _ _ hA h1 (fun a b e => hk a b e) hn
      · obtain rfl := state_of_pure h; exact .tellLocked n x M _ _ hA h1 (fun a b e => hk a b e) hn
  · obtain rfl := state_of_pure h
    split
    · rename_i ho
      split
      · rename_i hs; exact .store n x M _ _ _ _ _ _ _ hA h1 (by rw [hn]) ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2⟩ hs
      · rename_i hs; exact .take n x M _ _ _ _ hA h1 (by rw [hn]) ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2⟩ hs
    · exact .same
  · obtain rfl := state_of_pure h; exact .same

theorem change_of_next {s s' : State p} (h : Next Γ H E ω s s') : Change Γ H E ω s s' := by
  obtain ⟨mv, r, h⟩ := h
  change Returns _ _ at h
  unfold hostPlain answer at h
  split at h
  · rename_i he; cases he; obtain ⟨a, rfl⟩ := state_of_map h; exact .same
  · rename_i he; cases he
    dsimp only at h
    split at h
    · obtain ⟨a, rfl⟩ := state_of_map h; exact .same
    · obtain rfl := state_of_pure h; exact .same
  · rename_i he; cases he
    obtain rfl := state_of_pure h
    exact ite_ind (P := Change Γ H E ω s) (fun hc => .start _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2) fun _ => .same
  · rename_i he; cases he
    have h := returns_pure.1 h
    split at h
    · rename_i hk
      dsimp only at h
      split at h
      · rename_i hc
        generalize hx : pick _ _ _ = o at h
        cases o
        · cases h; exact .same
        · cases h
          obtain ⟨G, hG, card, -, fit, rfl⟩ := pick_some hx
          exact .receive _ _ _ G _ _ _ ⟨hk, hc.1, hc.2.1, hc.2.2.1, hG.trans hc.2.2.2.1, card, fun i hi => hc.2.2.2.2 i (hG hi), fit⟩
      · cases h; exact .same
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact .same
  · rename_i he; cases he
    split at h
    · obtain rfl := state_of_pure h; exact .same
    · split at h
      · rename_i hc
        obtain ⟨γ, h⟩ := returns_bind h
        obtain rfl := state_of_pure h
        exact .deal _ _ _ γ (by assumption) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
      · obtain rfl := state_of_pure h; exact .same
    · obtain ⟨hm, h⟩ | ⟨M, hm, h⟩ := elim_cases h
      · obtain rfl := state_of_pure h; exact .same
      · exact step_change Γ H E ω ⟨by assumption, hm⟩ h
end Gyre.Reshare
