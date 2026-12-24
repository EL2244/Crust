import GyreHelped.Links.Witness.PlayTable
import GyreHelped.Links.Proof.Follow.FactsLocal
import GyreHelped.Engine.Witness.RunMoves
import GyreHelped.Engine.Witness.RunTape
/-! # The steps of one process on the table of the honest path -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Witness (offNode zip_fst_snd)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {z : Seeds p L κ S} {ω : Table p L} {r₀ : Run p} {d₀ : Dealing p}
  {B : Wires p L κ} {k : ℕ} {α : Type}

/-- The process after one more input. -/
def Proc.more (x : Proc p L k) (i : Input k) : Proc p L k :=
  { x with core := { x.core with view := x.core.view ++ [i] }, dg := if i matches .coin _ then x.dg else 0 }
/-- The process after it has read for a dealing or a take. -/
def Proc.read (ω : Table p L) (d : Dealing p) (x : Proc p L k) (dealing : Bool) : Proc p L k :=
  let y := x.core
  if dealing then { x with
    core := { y with dealNamed := y.dealNamed ++ [streamsOf ω y.run d (x.rid = none) y.dealNamed.length y.party true] }
    key := if x.rid = none ∧ y.dealNamed = [] then (holderOf y.party).elim 0 (ω.key y.run) else x.key
    blind := if x.rid = none ∧ y.dealNamed = [] then y.party.helper.elim 0 (ω.blind y.run) else x.blind }
  else { x with core := { y with takeNamed := y.takeNamed ++ [streamsOf ω y.run d (x.rid = none) y.takeNamed.length y.party false] } }
/-- The process is linked, and reads the dealing `d`. -/
structure Ready (B : Wires p L κ) (r₀ : Run p) (d₀ d : Dealing p) (x : Proc p L k) : Prop where
  up : Up B x.core.run x.core.party
  role : x.core.party.isLeft ∨ p.settingA = false
  deal : x.rid = none ∧ d = .inr () ∨ x.rid ≠ none ∧ x.core.run = r₀ ∧ d = d₀
variable {d : Dealing p} {x : Proc p L k}
theorem op_prepare (h : Ready B r₀ d₀ d x) (dealing) :
    exec (op (flat z ω r₀ d₀)) (prepare (fun _ => True) x dealing) B = (Proc.read ω d x dealing, B) := by
  unfold prepare Proc.read
  cases dealing
  · simp only [Bool.false_eq_true, if_false, exec_bind, op_streams h.up h.role h.deal, exec_pure]
  · simp only [if_true, exec_bind, op_streams h.up h.role h.deal, and_true]
    by_cases c : x.rid = none ∧ x.core.dealNamed = []
    · have u := fun y => op_use (z := z) (ω := ω) (r₀ := r₀) (d₀ := d₀) h.up x.core.party true y
      simp only [if_true, role_party h.role, valueAt] at u
      simp only [if_pos c]
      cases e : holderOf x.core.party <;> rcases e' : x.core.party with a | a <;>
        simp only [e, e', Option.isSome, Sum.isLeft, if_true, Bool.false_eq_true, if_false, exec_bind, exec_pure] <;>
        simp only [← e', u, valueAt, role_party h.role, e] <;> simp only [e', Role.helper, Option.elim]
    · simp only [if_neg c, exec_pure]
theorem read_true (hx : TrueStreams ω x d) (dealing) : TrueStreams ω (Proc.read ω d x dealing) d := by
  have key {l : List (Role p → ℕ → Fq)} {f i} (hi : i < (l ++ [f]).length) :
      i < l.length ∧ (l ++ [f]).getD i 0 = l.getD i 0 ∨ i = l.length ∧ (l ++ [f]).getD i 0 = f := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi) with h | rfl
    · exact .inl ⟨h, List.getD_append _ _ _ _ h⟩
    · exact .inr ⟨rfl, by simp⟩
  cases dealing
  · refine ⟨hx.out, fun i hi a ha hs => ?_⟩
    rcases key hi with ⟨h, e⟩ | ⟨h, e⟩
    · exact (congrFun e a).trans (hx.inn i h a ha hs)
    · subst h; exact (congrFun e a).trans (if_pos hs)
  · refine ⟨fun i hi a ha hs => ?_, hx.inn⟩
    rcases key hi with ⟨h, e⟩ | ⟨h, e⟩
    · exact (congrFun e a).trans (hx.out i h a ha hs)
    · subst h; exact (congrFun e a).trans (if_pos hs)

section Steps
variable {n : PId} {j : Fin p.M} {node : Digest → Input k → Node p} {echo : Text p} {sent : Proc p L k → Deal.Count → List (List Fq)}
  {lst : List (List Fq)} (h : Ready B r₀ d₀ d x) (hj : x.core.party = .inl j) (hh : x.core.halted = false)
/-- The step ends in the process `y` and leaves the links alone. -/
def Gives (z : Seeds p L κ S) (ω : Table p L) (r₀ : Run p) (d₀ : Dealing p) (B : Wires p L κ) (c : Code p L κ (Sent p × Proc p L k))
    (y : Proc p L k) : Prop := ∃ o, exec (op (flat z ω r₀ d₀)) c B = ((o, y), B)
theorem op_tags (r) (t : Text p) : exec (op (flat z ω r₀ d₀))
    (eachOf fun b : Role p => if b.isLeft ∧ b ≠ .inl j then tag r (.inl j) b t else pure 0) B = (0, B) :=
  exec_eachOf fun _ => by split; exacts [op_tag .., rfl]
theorem op_values (st nm own) : exec (op (flat z ω r₀ d₀)) (signal (.values n st nm own)) B = (own, B) := rfl
theorem op_values' (st nm own) : exec (α := List (List Fq)) (op (flat z ω r₀ d₀)) (signal (.values n st nm own)) B = (own, B) := rfl
theorem op_moved (st nm) : exec (op (flat z ω r₀ d₀)) (signal (.moved n st nm)) B = ((), B) := rfl
theorem op_moved' (st nm) : exec (α := Unit) (op (flat z ω r₀ d₀)) (signal (.moved n st nm)) B = ((), B) := rfl
theorem op_coin' (t u) : exec (α := Ext Fq) (op (flat z ω r₀ d₀)) (ask (.coin t u)) B = (offNode, B) := rfl
include h hj hh
theorem gives_deal {a b f} : Gives z ω r₀ d₀ B (stepProc (fun _ => True) n j node echo sent lst (.deal a b f : Plan k Fq α) .deal x)
    (Proc.more { Proc.read ω d x true with core := { (Proc.read ω d x true).core with counts := x.core.counts ++ [⟨a, b⟩] } } .dealt) :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [Bool.false_eq_true, if_false, exec_bind, op_prepare h, op_values, op_values', op_moved, op_moved', op_hash, exec_pure]
    rfl⟩
theorem gives_take {f} (got) : Gives z ω r₀ d₀ B (stepProc (fun _ => True) n j node echo sent lst (.take f : Plan k Fq α) (.take got) x)
    (Proc.more { Proc.read ω d x false with core := { (Proc.read ω d x false).core with got := x.core.got ++ [got] } } .taken) :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [Bool.false_eq_true, if_false, exec_bind, exec_map, op_prepare h, op_values, op_values', op_moved, op_moved', op_hash, exec_pure]
    rfl⟩
theorem gives_shown {v f o} (e : o.length = v.length) : Gives z ω r₀ d₀ B
    (stepProc (fun _ => True) n j node echo sent lst (.show v f : Plan k Fq α) (.shown o) x) (Proc.more x (.shown (o.map lanesOf))) :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [e, Bool.false_eq_true, if_false, if_true, exec_bind, exec_map, op_values, op_values', op_moved, op_moved', op_hash, exec_pure]
    rfl⟩
theorem gives_echo {f} : Gives z ω r₀ d₀ B (stepProc (fun _ => True) n j node echo sent lst (.echo f : Plan k Fq α) .echo x)
    { x with made := x.core.view.length :: x.made } :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [Bool.false_eq_true, if_false, exec_bind, op_values, op_values', op_moved, op_moved', op_tags, exec_pure]
    rfl⟩
theorem gives_pass {f} (e : x.core.view.length ∈ x.made) : Gives z ω r₀ d₀ B
    (stepProc (fun _ => True) n j node echo sent lst (.echo f : Plan k Fq α) (.pass 0) x) (Proc.more x .echoed) :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [e, Bool.false_eq_true, if_false, if_true, exec_bind, exec_map, op_tested (hj ▸ h.up), op_values, op_values', op_moved, op_moved',
      op_hash, exec_pure]
    rfl⟩
theorem gives_lists {v f Ls} (e : Opens j v Ls) : Gives z ω r₀ d₀ B
    (stepProc (fun _ => True) n j node echo sent lst (.list v f : Plan k Fq α) (.lists Ls) x) (Proc.more x (.listed (polysOf p.M v.length Ls))) :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [Bool.false_eq_true, if_false, exec_bind, op_values, op_values', op_moved, op_moved', List.headD_cons, zip_fst_snd, e,
      if_true, exec_map, op_hash, exec_pure]
    rfl⟩
theorem gives_toss {t f} : Gives z ω r₀ d₀ B (stepProc (fun _ => True) n j node echo sent lst (.coin t f : Plan k Fq α) .toss x)
    (Proc.more x (.coin offNode)) :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [Bool.false_eq_true, if_false, if_true, exec_bind, exec_map, op_coin, op_coin', op_values, op_values', op_moved, op_moved', exec_pure]
    rfl⟩
theorem gives_send {v f} (e : x.rid = none) : Gives z ω r₀ d₀ B
    (stepProc (fun _ => True) n j node echo sent lst (.sealed v f : Plan k Fq α) .send x) { x with made := x.core.view.length :: x.made } :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    simp only [e, Bool.false_eq_true, if_false, if_true, exec_bind, op_values, op_values', op_moved, op_moved', op_tags, exec_pure]
    rfl⟩
theorem gives_sealed {v f Ls} (e₀ : x.rid = none) (e₁ : x.core.view.length ∈ x.made) (e : Opens j v Ls) : Gives z ω r₀ d₀ B
    (stepProc (fun _ => True) n j node echo sent lst (.sealed v f : Plan k Fq α) (.sealed Ls 0) x)
    (Proc.more x (.sealed (polysOf p.M v.length Ls))) :=
  ⟨_, by
    unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
    rw [if_pos ⟨e₀, e₁⟩]
    simp only [Bool.false_eq_true, if_false, exec_bind, op_tested (hj ▸ h.up), op_values, op_values', op_moved, op_moved',
      List.headD_cons, zip_fst_snd, e, if_true, exec_map, op_hash, exec_pure]
    rfl⟩
end Steps
end GyreHelped.Links.Witness
