import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Plan
/-! # What an order is -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {pk : Party G → Bytes} {K : MoulinMajority.Kem}
theorem start_calls (i p parts s key joins ρ ρ' about) : Law.Calls (fun _ => true) (startOn (G := G) pk K i p parts s key joins ρ ρ' about) 5 := by
  refine ⟨(by decide : 1 ≤ 5), fun u => ⟨(by decide : 1 ≤ 4), fun v => ?_⟩⟩
  show Law.Calls _ (if _ then _ else _) 3
  split
  · split
    · trivial
    · exact ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨(by decide : 1 ≤ 1), fun _ => trivial⟩⟩⟩
    · exact ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨(by decide : 1 ≤ 1), fun _ => trivial⟩⟩⟩
    · trivial
  · trivial
theorem order_calls (i l) (b : Bid) : Law.Calls (fun _ => true) (order (G := G) pk K i l b) 5 := by
  cases b with
  | «open» p task period seed joins old new => exact start_calls ..
  | feed p y => cases y <;> trivial
  | file => exact ⟨(by decide : 1 ≤ 5), fun _ => trivial⟩
  | _ => trivial
/-- A task of a key run has the kind 1 or 3. -/
theorem shape_kind {parts : List Bytes} {ρ ρ' t name} (h : shape (G := G) parts ρ ρ' = some (t, name)) (n : ¬ t matches .batch ..) : parts.getD 1 [] ∈ [[1], [3]] := by
  match parts, h with
  | version :: [kind] :: [K] :: _ :: listed :: name' :: more, h =>
    replace h := (Option.ite_none_right_eq_some.1 h).2
    split at h
    · exact List.mem_cons.2 (.inl (congrArg (fun k : Fin 256 => [k]) (Fin.ext ‹kind.val = 1›)))
    · split at h <;> cases h; exact (n rfl).elim
    · exact List.mem_cons.2 (.inr (List.mem_cons.2 (.inl (congrArg (fun k : Fin 256 => [k]) (Fin.ext ‹kind.val = 3›)))))
    · split at h <;> cases h; exact (n rfl).elim
    · cases h
/-- A refusal, or a start on short parts, whose kind is 1 or 3 in a key run. -/
def Begun (parts : List Bytes) (o : Order G) : Prop := (∃ p p', o = .copy p p') ∨ ∃ p t s about, o = .start p t s parts about ∧ Brief parts ∧ Brief [encode parts] ∧
  (¬ t matches .batch .. → parts.getD 1 [] ∈ [[1], [3]])
theorem start_leaves (i p parts s key joins ρ ρ' about) : Leaves (Begun parts) (startOn (G := G) pk K i p parts s key joins ρ ρ' about) := by
  intro u v
  show Leaves _ (if _ then _ else _)
  split
  · rename_i c
    have go (t : Task G) (b : Prop) (k : ¬ t matches .batch .. → parts.getD 1 [] ∈ [[1], [3]]) :
        Begun parts (if b ∧ Takes pk K i t about then .start p t s parts about else .copy p p : Order G) := by
      split
      exacts [.inr ⟨_, _, _, _, rfl, c.2.2.1, c.2.2.2, k⟩, .inl ⟨_, _, rfl⟩]
    split
    · rename_i e; exact go _ _ (shape_kind e)
    · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => go _ _ fun n => (n rfl).elim
    · rename_i e; exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => go _ _ fun _ => shape_kind e nofun
    · exact .inl ⟨_, _, rfl⟩
  · exact .inl ⟨_, _, rfl⟩
/-- A copy, a feed, or a start on the parts of the task. -/
def Ordered (b : Bid) (o : Order G) : Prop := (∃ p p', o = .copy p p') ∨ (∃ p y, o = .feed p y) ∨ ∃ p t s about p' task period seed joins old new, b = .open p' task period seed joins old new ∧
  let parts := (decodeParts task).getD []; o = .start p t s parts about ∧ Brief parts ∧ Brief [encode parts] ∧ (¬ t matches .batch .. → parts.getD 1 [] ∈ [[1], [3]])
theorem order_leaves (i l) (b : Bid) : Leaves (Ordered b) (order (G := G) pk K i l b) := by
  cases b with
  | copy => exact .inl ⟨_, _, rfl⟩
  | feed p y =>
    cases y with
    | sign => show Ordered _ (if _ then _ else _); split_ifs; exacts [.inl ⟨_, _, rfl⟩, .inr (.inl ⟨_, _, rfl⟩)]
    | _ => exact .inr (.inl ⟨_, _, rfl⟩)
  | file => intro u; show Ordered _ (if _ then _ else _); split_ifs; exacts [.inr (.inl ⟨_, _, rfl⟩), .inl ⟨_, _, rfl⟩]
  | «open» p task period seed joins old new =>
    exact Hop.leaves_imp (start_leaves _ _ _ _ _ _ _ _ _) fun o (h : Begun _ o) => h.elim .inl fun ⟨_, _, _, _, u⟩ => .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, u⟩)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
