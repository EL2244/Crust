import Common.Hops.Proof.LawVia
import Moulin.Proof.Majority.Roster.Half
import Moulin.Proof.Majority.String.AfterSeats
open Common.Hop MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.CheckLayer (Inner ran held more Waits Pend)
open MoulinUnaided.Whole.CheckKeys (Busy Seated)
open Common.Hop (val)
open Common.Hop (eval avg_le_avg)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_ask)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {γ δ τ υ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

def Lands (ok : (x : Q) → R x → Prop) (P : γ → Prop) : Prog Q R γ → Prop
  | .ret a => P a
  | .draw q k => ∀ b ∈ q.support, Lands ok P (k b)
  | .ask x k => ∀ b, ok x b → Lands ok P (k b)
variable {ok : (x : Q) → R x → Prop} {P P' : γ → Prop} {p : Prog Q R γ}
theorem lands_of (h : Yields P p) : Lands ok P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun b _ => ih b (h b)
theorem Lands.bind {P' : δ → Prop} {f : γ → Prog Q R δ} (h : Lands ok P p) (hf : ∀ a, P a → Lands ok P' (f a)) :
    Lands ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact fun b m => ih b (h b m)
theorem Lands.map {P' : δ → Prop} {f : γ → δ} (h : Lands ok (fun a => P' (f a)) p) : Lands ok P' (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ y => y
theorem Lands.mono (h : Lands ok P p) (m : ∀ a, P a → P' a) : Lands ok P' p := by
  rw [← bind_pure p]; exact h.bind m
theorem Lands.both (h : Lands ok P p) (h' : Lands ok P' p) : Lands ok (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih => exact fun b m => ih b (h b m) (h' b m)
theorem Lands.via {ok' : (x : Q') → R' x → Prop} (h : Lands ok P p) {f : (x : Q) → Prog Q' R' (R x)}
    (hf : ∀ x, Lands ok' (ok x) (f x)) : Lands ok' P (p.via f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact (hf x).bind fun b m => ih b (h b m)
theorem Lands.le {g : (x : Q) → υ → PMF (R x × υ)} (hg : ∀ x t, ∀ r ∈ (g x t).support, ok x r.1) (hp : Lands ok P p)
    {F F' : γ → υ → ℝ≥0∞} (h : ∀ a t, P a → F a t ≤ F' a t) (t : υ) : Hop.val g F p t ≤ Hop.val g F' p t := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]; exact h a t hp
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b m => ih b (hp b m) t
  | ask x k ih => rw [val_ask, val_ask]; exact avg_le_avg fun r m => ih r.1 (hp r.1 (hg x t r m)) r.2
theorem Lands.same {g : (x : Q) → υ → PMF (R x × υ)} (hg : ∀ x t, ∀ r ∈ (g x t).support, ok x r.1) (hp : Lands ok P p)
    {F F' : γ → υ → ℝ≥0∞} (h : ∀ a t, P a → F a t = F' a t) (t : υ) : Hop.val g F p t = Hop.val g F' p t :=
  le_antisymm (hp.le hg (fun a t e => (h a t e).le) t) (hp.le hg (fun a t e => (h a t e).ge) t)

def Then.plain : Then G → Then G | .serve d dw _ => .serve d dw ⟨0, 0, fun _ => none⟩ | k => k
def plain : Stage G → Stage G
  | .entered key _ => .entered key ⟨0, 0, fun _ => none⟩ | .sums ls σ k => .sums ls σ (Then.plain k)
  | .coms y σ k => .coms y σ (Then.plain k) | .opens y c k => .opens y c (Then.plain k) | a => a
theorem held_plain (a : Stage G) : held (plain a) = held a := by cases a <;> rfl
def Other (s : State G) (r : ℕ) (j : Party G) : Prop := ∀ v ∈ s.runs[r]?, lead v.parties ≠ some j
def Rests (but : ℕ × Party G → Prop) (s s' : State G) : Prop := s'.runs = s.runs ∧
  ∀ r j, ¬ but (r, j) → Other s r j → Busy (s'.place r j).stage → (s'.place r j).stage = (s.place r j).stage
variable (O : Table)
def Took (r : ℕ) (j : Party G) (y : Item G) (s s' : State G) : Prop := Rests (· = (r, j)) s s' ∧
  ∀ v ∈ s.runs[r]?, lead v.parties ≠ some j → Busy (s'.place r j).stage → Busy (s.place r j).stage ∧
    plain (s'.place r j).stage = Hop.eval O (next v.sid y (plain (s.place r j).stage))
def Began (P : Finset (Party G)) (tied : Prop) (rid : Dig) (st : Party G → Stage G) (s s' : State G) : Prop :=
  ∃ v, s'.runs = s.runs ++ [v] ∧ (tied → v.sid = rid) ∧ (∀ r ≠ s.runs.length, s'.place r = s.place r) ∧
    ∀ j, lead P ≠ some j → Busy (s'.place s.runs.length j).stage → plain (s'.place s.runs.length j).stage = st j
def Went : (x : Ask G) → MoulinUnaided.Whole.PadLayer.Reply x → State G → State G → Prop
  | .gate rid a u out, some _ => Began a.t.old a.t.to.isSome rid (first a u out)
  | .up ⟨.net r j y, _⟩, (some _, _) => Took O r j y
  | _, _ => Rests fun _ => False
structure Tracks (h : MoulinUnaided.Whole.CheckLayer.Inner G τ R) (ok : (x : Q) → R x → Prop) : Prop where
  went : ∀ x w, Lands ok (fun o => Went O x o.1 (h.get w) (h.get o.2)) (h.answer x w)
  quiet : ∀ w r j, Other (h.get w) r j → h.noise w r j = pure 0

def Ties : Stage G → Prop
  | .made .. | .resharing .. => True | .sums _ _ k | .coms _ _ k | .opens _ _ k => Then.again k = 1 | _ => False
theorem ties_next (rid y) (a : Stage G) (h : Ties (Hop.eval O (next rid y a))) : Ties a := by
  unfold next at h
  split at h <;> first | exact h | trivial | exact (again_took ..).symm.trans h
theorem next_rid {rid rid' : Dig} (y) {a : Stage G} (h : Ties a → rid = rid') : next rid y a = next rid' y a := by
  unfold next
  split <;> first | rfl | rw [h rfl]
theorem ties_first {a u out} {j : Party G} (h : Ties (first a u out j)) : a.t.to.isSome := by
  unfold first at h
  unfold Engine.Task.to
  generalize a.t.kind = c at h
  cases c <;> try rfl
  dsimp only at h
  cases e : Script.out _ _ <;> rw [e] at h <;> exact h.elim
structure Shadows (n : Notes G) (s : State G) : Prop where
  seated : Seated n.sets s
  stage : ∀ r j, ¬ n.Leads r j → Busy (s.place r j).stage → plain (s.place r j).stage = n.stage r j
  rid : ∀ r j, Ties (n.stage r j) → ∀ v ∈ s.runs[r]?, v.sid = n.rid r
variable {O} {n : Notes G} {s s' : State G}
theorem other_iff {S} (e : Seated S s) (r j) : Other s r j ↔ lead (S.getD r ∅) ≠ some j := by
  rw [Other, ← e.1, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.runs[r]? <;> simp [lead]
theorem follow_sets (n : Notes G) (x m) : (Hop.eval O (n.follow x m)).sets = ran x m n.sets ∧ (Hop.eval O (n.follow x m)).made = n.made := by
  unfold Notes.follow
  split
  · exact ⟨rfl, rfl⟩
  · rw [eval_map]; exact ⟨rfl, rfl⟩
  · next h _ =>
    refine ⟨?_, rfl⟩
    unfold ran
    split
    exacts [(h _ _ _ _ _ rfl HEq.rfl).elim, rfl]
theorem Shadows.rests (h : Shadows n s) (e : Rests (fun _ => False) s s') (i : Seated n.sets s') : Shadows n s' :=
  ⟨i, fun r j l b => by
    have := e.2 r j id ((other_iff h.seated r j).2 l) b
    rw [this] at b ⊢; exact h.stage r j l b, fun r j t v hv => h.rid r j t v (e.1 ▸ hv)⟩
theorem Shadows.went (h : Shadows n s) {x m} (e : Went O x m s s') (i : Seated (ran x m n.sets) s') :
    Shadows (Hop.eval O (n.follow x m)) s' := by
  have len : n.sets.length = s.runs.length := by rw [← h.seated.1, List.length_map]
  unfold Went at e
  split at e
  · next rid a u out _ =>
    obtain ⟨v, e1, e2, e3, e4⟩ := e
    refine ⟨i, fun r j l b => ?_, fun r j t v' hv => ?_⟩ <;> by_cases c : r = s.runs.length
    · subst c
      refine (e4 j (fun x => l ?_) b).trans (by
        show _ = update n.stage n.sets.length (first a u out) s.runs.length j
        rw [← len, update_self])
      show lead ((n.sets ++ [a.t.old]).getD _ ∅) = _
      rw [← len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; exact x
    · rw [e3 r c] at b ⊢
      refine (h.stage r j (fun x => l ?_) b).trans (congrFun (update_of_ne (len ▸ c) ..).symm j)
      have lt : r < n.sets.length := by
        by_contra z
        rw [Notes.Leads, List.getD_eq_default _ _ (not_lt.1 z)] at x
        simp [lead] at x
      show lead ((n.sets ++ [a.t.old]).getD _ ∅) = _
      rw [List.getD_append _ _ _ _ lt]; exact x
    · subst c
      rw [e1, List.getElem?_concat_length] at hv
      cases hv
      replace t : Ties (update n.stage n.sets.length (first a u out) s.runs.length j) := t
      rw [← len, update_self] at t
      refine (e2 (ties_first t)).trans ?_
      show _ = update n.rid n.sets.length rid s.runs.length
      rw [← len, update_self]
    · replace t : Ties (update n.stage n.sets.length (first a u out) r j) := t
      rw [update_of_ne (len ▸ c)] at t
      refine (h.rid r j t v' ?_).trans (update_of_ne (len ▸ c) ..).symm
      rw [e1] at hv
      by_cases lt : r < s.runs.length
      · rwa [List.getElem?_append_left lt] at hv
      · rw [List.getElem?_eq_none (by simp; omega)] at hv; cases hv
  · next r j y _ _ _ =>
    rw [Notes.follow, eval_map]
    refine ⟨i, fun r' j' l b => ?_, fun r' j' t v hv => ?_⟩ <;> by_cases c : (r', j') = (r, j)
    · cases c
      simp only [update_self]
      cases hv : s.runs[r]? with
      | none =>
        have := i.2 r j b
        rw [show ran _ _ n.sets = n.sets from rfl, List.getD_eq_default _ _ (len ▸ List.getElem?_eq_none_iff.1 hv)] at this
        cases this
      | some v =>
        obtain ⟨b', q⟩ := e.2 v hv ((other_iff h.seated r j).2 l v hv) b
        rw [q, h.stage r j l b', next_rid y fun t => h.rid r j t v hv]
    · have := e.1.2 r' j' c ((other_iff h.seated r' j').2 l) b
      rw [this] at b ⊢
      refine (h.stage r' j' l b).trans ?_
      simp only [update_apply, ite_apply]
      split_ifs <;> first | rfl | (subst_vars; exact absurd rfl c) | (subst_vars; rfl)
    · cases c
      simp only [update_self] at t
      exact h.rid r j (ties_next O _ _ _ t) v (e.1.1 ▸ hv)
    · refine h.rid r' j' ?_ v (e.1.1 ▸ hv)
      simp only [update_apply, ite_apply] at t
      split_ifs at t <;> first | exact t | (subst_vars; exact absurd rfl c) | (subst_vars; exact t)
  · next h1 h2 =>
    have q : n.follow x m = pure n := by
      unfold Notes.follow
      split
      exacts [(h1 _ _ _ _ _ rfl HEq.rfl).elim, (h2 _ _ _ _ _ _ rfl HEq.rfl).elim, rfl]
    have := (follow_sets (O := O) n x m).1
    rw [q] at this ⊢
    rw [show ran x m n.sets = n.sets from this.symm] at i
    exact h.rests e i
end Moulin.Proof.Half
