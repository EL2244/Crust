import Coordinator.CopyStmt
import Coordinator.JWalkA
/-! Scripts of moves, stages that differ in the side only, and the store that a chain fixes. -/
namespace Threshold.Moulin.Out.Y
open Skel hiding upd
open E2E Classical Lang Orc
variable {τ τ' : Type} {O : Oracle} {R : Coordinator} {n : Nat} {hon : Nat → Prop} {sv : τ → Nat → Bytes → Orc (Bytes × τ × Bool)}
  {sv' : τ' → Nat → Bytes → Orc (Bytes × τ' × Bool)} {s : Stage τ}

def script (v : List Nat) : List Move → Player τ
  | [] => .ret v
  | x :: l => .ask x fun _ => script v l
theorem script_snoc {mv : Stage τ → Move → Orc ((Option Y × Stage τ) × Stage τ)} {t : Stage τ} {x r v} (g : Gives O (mv t x) r) :
    ∀ (l : List Move) s, Gives O ((script v l).via mv s) (v, t) → Gives O ((script v (l ++ [x])).via mv s) (v, r.2)
  | [], _, h => by cases h; exact g.bind rfl
  | _ :: l, _, h => let ⟨_, a, b⟩ := Gives.bind_iff.1 h; a.bind (script_snoc g l _ b)
theorem always_at {X A α β : Type} {O : X → A} {p : β → Prop} {T : Prog X A α} {f : α → Prog X A β} {a : α} (g : Gives O T a)
    (h : Always O p (T.bind f)) : Always O p (f a) := by
  induction T with
  | ret b => cases g; exact h
  | ask x k ih => exact ih _ g h
  | coin d k ih => exact g.elim
def swap (s : Stage τ) (x : τ') : Stage τ' := { s with side := x }
theorem run_swap {p a b c d r} (g : Gives O (s.run p a b c d) r) (x : τ') :
    r.2.side = s.side ∧ r.2.queue = s.queue ∧ Gives O ((swap s x).run p a b c d) (r.1, swap r.2 x) := by
  rw [g.unique ((events_gives O p _).map _)]
  exact ⟨rfl, rfl, (events_gives O p _).map _⟩
theorem hand_swap {a b r} (g : Gives O ((s.run R.take a b).map (·.2)) r) (x : τ') :
    r.side = s.side ∧ Gives O (((swap s x).run R.take a b).map (·.2)) (swap r x) := by
  obtain ⟨y, u, v⟩ := Gives.bind_iff.1 g
  cases v
  exact ⟨(run_swap u x).1, (run_swap u x).2.2.map _⟩
theorem rings_swap (h : Octets) (x : τ') : ∀ (l : List Nat) (s r : Stage τ), Gives O (l.foldlM (ringS R h) s) r →
    r.side = s.side ∧ Gives O (l.foldlM (ringS R h) (swap s x)) (swap r x)
  | [], _, _, g => by cases g; exact ⟨rfl, rfl⟩
  | k :: l, s, r, g => by
    obtain ⟨y, u, v⟩ := Gives.bind_iff.1 g
    obtain ⟨z, a, b⟩ := Gives.bind_iff.1 u
    cases b
    obtain ⟨e, g'⟩ := rings_swap h x l _ r v
    exact ⟨e.trans (run_swap a x).1, Gives.bind (T := ringS R h (swap s x) k) ((run_swap a x).2.2.map _) g'⟩
/-- Moves other than take neither read nor change the side. -/
theorem move_swap {m : Move} {r} (hm : ∀ k, m ≠ .take k) (g : Gives O (move R sv n hon s m) r) (x : τ') :
    r.2.side = s.side ∧ ∃ a, Gives O (move R sv' n hon (swap s x) m) (a, swap r.2 x) := by
  cases m with
  | xof p => cases g; exact ⟨rfl, _, rfl⟩
  | drop k => cases g; exact ⟨rfl, _, rfl⟩
  | take k => exact absurd rfl (hm k)
  | hand k a =>
    simp only [move] at g ⊢
    obtain ⟨y, u, v⟩ := Gives.bind_iff.1 g
    cases v
    split at u
    · next e => rw [if_pos e]; exact ⟨(hand_swap u x).1, _, (hand_swap u x).2.map _⟩
    · next e => rw [if_neg e]; cases u; exact ⟨rfl, _, rfl⟩
  | skip k =>
    simp only [move] at g ⊢
    obtain ⟨y, u, v⟩ := Gives.bind_iff.1 g
    cases v
    split at u
    · next e => rw [if_pos (show (swap s x).queue k ≠ [] from e)]; exact ⟨(hand_swap u x).1, _, (hand_swap u x).2.map _⟩
    · next e => rw [if_neg (show ¬ (swap s x).queue k ≠ [] from e)]; cases u; exact ⟨rfl, _, rfl⟩
  | next h =>
    obtain ⟨y, u, v⟩ := Gives.bind_iff.1 g
    cases v
    obtain ⟨z, a, b⟩ := Gives.bind_iff.1 u
    obtain ⟨e, g'⟩ := rings_swap h x _ _ _ b
    exact ⟨e.trans (run_swap a x).1, _, Gives.map ((run_swap a x).2.2.bind g') _⟩
theorem take_swap {k u a y r} (e : (s.queue k).head? = some u) (h : hon k) (v : Gives O (sv s.side k u) (a, y, false))
    (g : Gives O (move R sv n hon s (.take k)) r) (x : τ') :
    r.2.side = y ∧ ∃ b, Gives O (move R (fun y _ _ => .ret (a, y, false)) n hon (swap s x) (.take k)) (b, swap r.2 x) := by
  simp only [move, show ((swap s x).queue k).head? = some u from e, e, if_pos h] at g ⊢
  obtain ⟨z, g1, g2⟩ := Gives.bind_iff.1 g
  cases g2
  obtain ⟨t, g3, g4⟩ := Gives.bind_iff.1 g1
  cases g3.unique v
  exact ⟨(hand_swap g4 x).1, _, (hand_swap g4 x).2.map _⟩

variable (O) (sv : PartySlots → Nat → Bytes → Orc (Bytes × PartySlots × Bool)) (k : Nat)
def Step (z : Option Store) (v : Bytes × Option Bytes) (y : Option Store) : Prop := match v.2 with
  | none => y = z
  | some a => ∀ x : PartySlots, x k = z → Gives O (sv x k v.1) (a, upd x k y, false)
/-- The store after the chain, which stands last request first. -/
def Line (z₀ : Option Store) : Chain → Option Store → Prop
  | [], y => y = z₀
  | v :: l, y => ∃ z, Line z₀ l z ∧ Step O sv k z v y
variable {O sv k}
theorem Line.one {z₀} : ∀ {l y y'}, Line O sv k z₀ l y → Line O sv k z₀ l y' → y = y'
  | [], _, _, a, b => a.trans b.symm
  | (_, none) :: _, _, _, ⟨_, a, c⟩, ⟨_, b, d⟩ => c.trans ((a.one b).trans d.symm)
  | (_, some _) :: _, y, y', ⟨z, a, c⟩, ⟨_, b, d⟩ => by
    cases a.one b
    have e := congrArg (·.2.1 k) ((c (fun _ => z) rfl).unique (d (fun _ => z) rfl))
    simpa [upd] using e
theorem Line.snoc {z₀ v y} {l : Chain} : Line O sv k z₀ (l ++ [v]).reverse y ↔ ∃ z, Line O sv k z₀ l.reverse z ∧ Step O sv k z v y := by
  rw [List.reverse_append]; exact Iff.rfl
end Threshold.Moulin.Out.Y
