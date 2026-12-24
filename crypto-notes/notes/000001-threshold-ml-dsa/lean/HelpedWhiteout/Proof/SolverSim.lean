import HelpedWhiteout.Proof.SolverCode
/-! # The simulator as a layer: its calls, the data that it reads and the growth of its tables -/
noncomputable section
namespace HelpedWhiteout.Solver
open Common Common.Hop Classical Finset Function Sessions
variable {G : Setting} {w : ℕ} {Q α β : Type} {R : Q → Type}

/-! ## Calls -/
/-- Calls of `H` weigh 1, and calls for nonces nothing. -/
abbrev left {X : Type} : Bytes ⊕ X → ℕ := Sum.elim (fun _ => 1) fun _ => 0
abbrev low (G : Setting) : (Bytes ⊕ Nonces.Call Place) ⊕ Own G → ℕ := Sum.elim left fun _ => 1
theorem pays_padOf (x : Label G) (d) : Pays (low G) (padOf x d) 1 := pays_call _ le_rfl
theorem pays_readH (y) (K : Kept G) : Pays (low G) (readH y K) 1 := pays_elim (pays_call _ le_rfl) fun _ => trivial
theorem pays_readCom (x : Label G) (sd K) : Pays (low G) (readCom x sd K) 2 :=
  pays_elim (.bind (a := 1) (pays_call _ le_rfl) (fun _ => .done (pays_padOf ..) fun _ => trivial) le_rfl) fun _ => trivial
theorem pays_sim (i₀ : Given G) (x : Call G) (s) :
    Pays (low G) (Sessions.step (sim i₀) x s) (calls 2 1 (G.N * 1 + 1) (G.N * 2 + 2 * 1) x) := by
  have non (y) : Pays (low G) (nonces (G := G) y) 0 := pays_call _ le_rfl
  obtain ⟨L, K⟩ := s
  cases x with
  | h y => exact (pays_readH ..).map
  | com x sd => exact (pays_readCom ..).map
  | lend j β k => exact pays_ite (.map (.done (non _) fun _ _ => trivial)) trivial
  | commit i β k => exact pays_ite (.map fun _ => trivial) trivial
  | bind i β rq =>
    refine pays_elim trivial fun t => pays_ite (.map fun sd => pays_ite ?_ ?_) trivial
    · exact .bind (pays_row _ fun _ => pays_ite (pays_padOf ..) trivial)
        (fun _ _ => And.intro le_rfl fun _ => And.intro (Nat.zero_le _) fun _ => trivial) le_rfl
    · exact .bind (b := 0) (non _) (fun _ => trivial) (Nat.zero_le _)
  | answer i β k sd =>
    refine pays_elim trivial fun t => pays_elim trivial fun rq => pays_ite (.map (.done
      (pays_challenged (fun _ => pays_readH ..) (fun _ _ => pays_readCom ..) ..) fun o => ?_)) trivial
    rcases o with _ | ⟨ct, c⟩
    exacts [trivial, pays_ite trivial (pays_ite trivial fun _ => trivial)]
variable (E : (f : Output w) → Prop → (Fin f.n → Read) → Kept G → α)
theorem priced_sim : Priced (simulator E) (calls 2 1 (G.N * 1 + 1) (G.N * 2 + 2 * 1)) left 1 0 (7 * w * 1) :=
  ⟨fun _ _ _ => trivial, fun x _ => (pays_sim _ x _).map, fun _ _ => (pays_verified (fun _ => pays_readH ..) ..).map⟩

/-! ## Data -/
abbrev Written (G : Setting) := (Label G × Seed → Option (Dig × Pad G.b)) × (Bytes → Option Out)
def tabled (t : Written G) : Kept G := { Kept.empty with cells := t.1, set := t.2 }
def simAns (t : Written G) : (x : Call G) → Low G x.Reply
  | .h y => readH y (tabled t) | .com x sd => readCom x sd (tabled t)
  | .lend .. | .commit .. | .bind .. | .answer .. => pure none
theorem reads_sim : (simulator E).Reads Call.isAsk Sum.isLeft (fun s => (s.2.2.cells, s.2.2.set)) simAns (max · 2) := by
  refine ⟨fun s x hx => ?_, fun t x k hx => ?_⟩ <;> cases x <;> cases hx
  · exact Functor.map_map ..
  · exact Functor.map_map ..
  · rw [simAns, readH]; cases (tabled t).set _
    exacts [weigh_below rfl (le_max_left ..), trivial]
  · rw [simAns, readCom]; cases (tabled t).cells _
    exacts [weigh_mono (weigh_bind (weigh_side _ le_rfl) fun _ => weigh_bind (m := 0) (weigh_side _ le_rfl) fun _ => trivial)
      (le_max_right ..), trivial]
theorem uniform_own : Uniform (Own.law (G := G)) (kinds G) := by
  constructor <;> rintro (_ | _) <;> first | exact ⟨inferInstance, inferInstance, rfl⟩ | simp [kinds]

/-! ## Growth -/
def held (K : Kept G) : ℕ∞ := max {x | K.cells x ≠ none}.encard {x | K.set x ≠ none}.encard
theorem encard_update {X Y : Type} {_ : DecidableEq X} (t : X → Option Y) (x : X) (v : Option Y) :
    {y | update t x v y ≠ none}.encard ≤ {y | t y ≠ none}.encard + 1 :=
  (Set.encard_le_encard (t := insert x {y | t y ≠ none}) fun y hy => by
    by_cases e : y = x
    · exact .inl e
    · exact .inr (by simpa [update_of_ne e] using hy)).trans (Set.encard_insert_le _ _)
section
variable {P : β → Prop} {p p' : Prog Q R β}
theorem leaves_any (q : Prog Q R α) {f : α → Prog Q R β} (h : ∀ x, Leaves P (f x)) : Leaves P (q >>= f) :=
  leaves_bind (leaves_true q) fun x _ => h x
theorem leaves_ite {c : Prop} [Decidable c] (h : Leaves P p) (h' : Leaves P p') : Leaves P (if c then p else p') := by
  split_ifs <;> assumption
theorem leaves_elim {x : Option α} {f : α → Prog Q R β} (h : Leaves P p) (h' : ∀ b, Leaves P (f b)) : Leaves P (x.elim p f) := by
  cases x; exacts [h, h' _]
end
theorem leaves_sim (i₀ : Given G) (x : Call G) (s) :
    Leaves (fun r => held r.2.2 ≤ held s.2 + (calls 0 0 1 0 x : ℕ)) (Sessions.step (sim i₀) x s) := by
  obtain ⟨L, K⟩ := s
  have cell (x v) : {y | update K.cells x v y ≠ none}.encard ≤ held K + 1 := (encard_update ..).trans (add_le_add (le_max_left ..) le_rfl)
  cases x with
  | h y => exact leaves_any _ fun _ => le_self_add
  | com x sd => exact leaves_any _ fun _ => le_self_add
  | lend j β k => exact leaves_ite (leaves_map' fun _ _ => le_self_add) le_self_add
  | commit i β k => exact leaves_ite (leaves_map' fun _ => le_self_add) le_self_add
  | bind i β rq =>
    refine leaves_elim le_self_add fun t => leaves_ite (leaves_map' fun sd => leaves_ite ?_ ?_) le_self_add
    · exact leaves_any _ fun _ _ _ _ => max_le (cell ..) ((encard_update ..).trans (add_le_add (le_max_right ..) le_rfl))
    · exact fun _ => max_le (cell ..) ((le_max_right ..).trans le_self_add)
  | answer i β k sd =>
    refine leaves_elim le_self_add fun t => leaves_elim le_self_add fun rq => leaves_ite (leaves_map' (leaves_any _ fun o => ?_)) le_self_add
    rcases o with _ | ⟨ct, c⟩
    exacts [le_self_add, leaves_ite le_self_add (leaves_ite le_self_add fun _ => le_self_add)]
theorem fills_sim : Fills (simulator E) (fun s => held s.2.2) (calls 0 0 1 0) :=
  ⟨fun _ _ _ => show held (G := G) .empty = 0 by simp [held, Kept.empty], fun x s => leaves_map' (leaves_sim _ x s.2)⟩
end HelpedWhiteout.Solver
