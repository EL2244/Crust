import Graupel.Proof.Resharing.OutBase
import Graupel.Proof.Resharing.OutHid
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: what the calls of a party's code may change, on all paths -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type}

/-- A value of a hidden key that is read by its name or at its place. -/
abbrev Read (L : Line) (CT : Type) := PrfIn CT × Name L CT × Option (Site L)
structure Now (E : Evaluator) (L : Line) (CT : Type) where (trace : Trace E L) (vault : Vault L CT) (reads : List (Read L CT))
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (s : Seat L)
/-- The keys that a store keeps from the run r. -/
def Stores (g : Named L kem.CT) (r : ℕ) (rid handle : Digest) (held : Party → Hidden L kem.CT) : Prop :=
  held s.2 = .inr (.coin s handle) ∧ ∀ j ≠ s.2, (∀ n, g.made r (newNo j) = .inr n →
    held j = .inr (.stored n rid (min s.2 j) (max s.2 j))) ∧ ((g.made r (newNo j)).isLeft → (held j).isLeft)
/-- What a call of the honest machine s does to the stores, when all keys are hidden and tags must have been sent. -/
def Acts (v : Vault L kem.CT) : (x : KeyCall L kem.CT) → x.Ans → Vault L kem.CT → Prop
  | .sign .., _, v' | .draw .., _, v' | .point .., _, v' => v' = v
  | .send r _ _ k _ dest, c, v' => v'.sent = v.sent ∧ ∃ key : Hidden L kem.CT, (key.isRight ↔ dest ∉ C) ∧
      v'.ring = update v.ring s { v.ring s with sent := put (v.ring s).sent r k (some (c, key, dest)) }
  | .link r me k _ _, _, v' => v'.sent = v.sent ∧ ((v.ring s).sent r k = none ∧ v'.ring = v.ring ∨
      ∃ y ∈ (v.ring s).sent r k, ∃ key : Hidden L kem.CT, (me ≠ k → (key.isRight ↔ y.2.1.isRight)) ∧ v'.ring =
        update v.ring s { v.ring s with sent := put (v.ring s).sent r k none, made := put (v.ring s).made r k key })
  | .tag ref x, _, v' => v'.ring = v.ring ∧ v.sent ⊆ v'.sent ∧ ∀ e ∈ v'.sent, e ∈ v.sent ∨ (v.ring s).key ref = .inr e.1 ∧ e.2 = x
  | .test ref x _, y, v' => v' = v ∧ (y = true → ∀ n, (v.ring s).key ref = .inr n → (n, x) ∈ v.sent)
  | .keep r rid handle _ _, _, v' => v'.sent = v.sent ∧ ∃ held, Stores s (v.ring s) r rid handle held ∧
      v'.ring = update v.ring s { v.ring s with rid := rid, held := held }
/-- The values that a call may read by name or by place. -/
def Reading (g : Named L kem.CT) : KeyCall L kem.CT → Read L kem.CT → Prop
  | .sign j x, e => e.1 = .base x ∧ g.held j = .inr e.2.1 ∧ e.2.2 = some (s.1, g.rid, min s.2 j, max s.2 j)
  | .point r me k rid pad, e => e.1 = .point rid (min me k) (max me k) pad ∧ g.made r k = .inr e.2.1 ∧ e.2.2 = none
  | _, _ => False
def Eff : (x : Ask E L kem.CT) → Now E L kem.CT → x.Ans → Now E L kem.CT → Prop
  | .oracle _, a, _, b => b = a
  | .hash x, a, y, b => y = F.hash x ∧ b = { a with trace := hashed a.trace x }
  | .key x, a, y, b => b.trace = drawn a.trace x y ∧ Acts C s a.vault x y b.vault ∧
      ∀ e ∈ b.reads, e ∈ a.reads ∨ Reading s (a.vault.ring s) x e
/-- On each path from a, the code ends in a value and a state that meet P. -/
def Paths : Steps E L kem.CT α → Now E L kem.CT → (α → Now E L kem.CT → Prop) → Prop
  | .ret y, a, P => P y a
  | .draw q k, a, P => ∀ y ∈ q.support, Paths (k y) a P
  | .ask x k, a, P => ∀ y b, Eff F C s x a y b → Paths (k y) b P
variable {F C s} {a : Now E L kem.CT} {p : Steps E L kem.CT α} {P P' : α → Now E L kem.CT → Prop}
  {Q : β → Now E L kem.CT → Prop}
theorem Paths.bind {k : α → Steps E L kem.CT β} (h : Paths F C s p a P) (h' : ∀ y b, P y b → Paths F C s (k y) b Q) :
    Paths F C s (p >>= k) a Q := by
  induction p generalizing a with
  | ret y => exact h' y a h
  | draw _ _ ih => exact fun y m => ih y (h y m)
  | ask _ _ ih => exact fun y b e => ih y (h y b e)
theorem Paths.map {f : α → β} (h : Paths F C s p a P) (h' : ∀ y b, P y b → Q (f y) b) : Paths F C s (f <$> p) a Q :=
  h.bind h'
theorem Paths.mono (h : Paths F C s p a P) (h' : ∀ y b, P y b → P' y b) : Paths F C s p a P' := by
  induction p generalizing a with
  | ret y => exact h' y a h
  | draw _ _ ih => exact fun y m => ih y (h y m)
  | ask _ _ ih => exact fun y b e => ih y (h y b e)
theorem paths_hash (x : RunInput L) : Paths F C s (digestOf x) a fun y b =>
    y = F.hash (.inr x) ∧ b = { a with trace := { a.trace with runs := .inl x :: a.trace.runs } } := fun _ _ e => e
theorem paths_keys (x : KeyCall L kem.CT) : Paths F C s (keys x) a fun y b => Eff F C s (.key x) a y b := fun _ _ e => e
theorem paths_each {n : ℕ} {f : Fin n → Steps E L kem.CT α} (I : ℕ → Now E L kem.CT → Prop) (R : Fin n → α → Prop)
    (h : ∀ (k : Fin n) a, I k a → Paths F C s (f k) a fun y b => I (k + 1) b ∧ R k y) (start : I 0 a) :
    Paths F C s (each n f) a fun y b => I n b ∧ ∀ k, R k (y k) := by
  induction n generalizing I a with
  | zero => exact ⟨start, fun k => k.elim0⟩
  | succ n ih =>
    refine (h 0 a start).bind fun y b e => (ih (fun k => I (k + 1)) (fun k => R k.succ) (fun k a i => h k.succ a i) e.1).bind
      fun z c u => ⟨u.1, fun k => ?_⟩
    exact Fin.cases e.2 u.2 k

/-! ## The stores act as stated -/
section
variable {Z : Type} {V : Z → Type} {v : Vault L kem.CT}
theorem leaves_any {γ : Type} {f : α → γ} {q : Prog Z V α} {R : γ → Prop} (h : ∀ y, R (f y)) : Leaves R (f <$> q) :=
  leaves_map _ h
theorem leaves_each {n : ℕ} {f : Fin n → Prog Z V α} {R : Fin n → α → Prop} (h : ∀ k, Leaves (R k) (f k)) :
    Leaves (fun y => ∀ k, R k (y k)) (each n f) := by
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih =>
    exact leaves_bind (h 0) fun y e => leaves_bind (ih fun k => h k.succ) fun z u k => Fin.cases e u k
theorem acts_vault (m : Means L kem V) (hs : s ∉ C) (hid : Hid C v) (x : KeyCall L kem.CT) :
    Leaves (fun y => Acts C s v x y.1 y.2) (vault F C 6 true m (s, x) v) := by
  cases x <;> simp only [vault]
  case send r me fresh k tid dest =>
    refine leaves_any fun y => ⟨rfl, _, ?_, rfl⟩
    by_cases d : dest ∈ C <;> simp [d, hs]
  case link r me k tid got =>
    rcases e : (v.ring s).sent r k with _ | ⟨c, mine, dest⟩
    · exact ⟨rfl, .inl ⟨e, rfl⟩⟩
    · simp only [Option.filter, hs, not_false_eq_true, decide_true, if_true, Option.elim]
      refine Text.leaves_then (P := fun key => me ≠ k → (key.isRight ↔ mine.isRight)) ?_ fun key l =>
        ⟨rfl, .inr ⟨_, e, key, l, rfl⟩⟩
      by_cases u : 5 ≤ 6 ∧ mine.isRight ∧ me ≠ k
      · rw [if_pos u]; exact fun _ => by simp [u.2.1]
      · rw [if_neg u]
        by_cases b : 4 ≤ 6 ∧ (s, got) ∈ v.caps <;> [rw [if_pos b]; rw [if_neg b]] <;>
        · iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
          exact fun ne => ⟨nofun, fun m => (u ⟨by decide, m, ne⟩).elim⟩
  case tag ref x =>
    refine leaves_any fun y => ⟨rfl, List.subset_append_right .., fun e m => (List.mem_append.1 m).symm.imp id fun m => ?_⟩
    cases k : (v.ring s).key ref <;> simp_all
  case test ref x t =>
    split_ifs with u
    · exact ⟨rfl, nofun⟩
    · refine leaves_any fun y => ⟨rfl, fun _ n e => by_contra fun m => u ⟨trivial, n, by simp [e], m⟩⟩
  case keep r rid handle _ _ =>
    refine Text.leaves_then (leaves_each (R := fun j key => (j = s.2 → key = .inr (.coin s handle)) ∧ (j ≠ s.2 →
      (∀ n, (v.ring s).made r (newNo j) = .inr n → key = .inr (.stored n rid (min s.2 j) (max s.2 j))) ∧
        (((v.ring s).made r (newNo j)).isLeft → key.isLeft))) fun j => ?_) fun held h =>
      ⟨rfl, held, ⟨(h _).1 rfl, fun j ne => (h j).2 ne⟩, rfl⟩
    split_ifs with c u
    · exact ⟨fun _ => rfl, fun ne => (ne c).elim⟩
    · exact (u ⟨by decide, hs⟩).elim
    · cases (v.ring s).made r (newNo j)
      · exact leaves_any fun y => ⟨fun e => (c e).elim, fun _ => ⟨nofun, fun _ => rfl⟩⟩
      · exact ⟨fun e => (c e).elim, fun _ => ⟨fun n e => by cases e; rfl, nofun⟩⟩
  all_goals exact leaves_any fun _ => rfl
end
end Graupel.Reshare.Runs
