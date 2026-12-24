import Block.Late.Proof.Steps
import Block.Sets.Late.Statement
import Block.Sets.Proof.Second.Match
/-! # What a party's step sends, and what it does to the runs of attempts -/
noncomputable section
namespace Block.Sets.Late
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical Function Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open Block.Late (Along Still keying_still Old join_still Fourth)
open Block.Middle (Table)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {α β : Type} {ok : rounds.At → Prop} {i n : ℕ} {m m₀ : Machine}

attribute [local irreducible] pick in
theorem picked {sid : ℕ} {P : β → Prop} {key : Key} {msg w} {k : Option Pick → Party β} (hk : Along g ok P (k (pickAt g sid key msg w))) :
    Along g ok P (pick sid (ora <| .hash ·) (g (.expandA key.1))
      (take 64 (g (.hash (take 64 (g (.hash (PK.encode ⟨key.1, g (.expandA key.1), key.2⟩))) ++ msg)))) w >>= k) := by
  rw [OnCore.pick_via]; exact Along.via (OnCore.noDraw_pick ..) hk

variable (none_ok : ∀ a : rounds.At, a.1.attempt = none → ok a) (h : Old m₀ m)
include none_ok h
theorem batch_still (sid t old x L) : Still g ok m₀ (Sets.batch i n m sid t old x L) := by
  have next {L'} : Old m₀ (m.set n (Run.batch sid t old x L')) := h.set nofun
  unfold Sets.batch
  dsimp only
  split
  · exact .oracle (.send (none_ok _ rfl) next)
  · exact ⟨nofun, fun _ => next⟩
  · exact h.given (.inl ⟨_, rfl⟩) rfl next
  · exact h.given (.inr ⟨_, rfl⟩) rfl (h.set (r := none) nofun)
  · exact h
omit none_ok
attribute [local irreducible] pick pickAt assemble digest Along Hop.eval in
theorem gather_still (key msg pub W Z) : Still g ok m₀ (Sets.gather n m key msg pub W Z) := by
  unfold Sets.gather
  refine .oracle (.mu (picked (key := key) ?_))
  generalize pickAt g n key msg _ = r
  cases r with
  | none => unfold Machine.quiet Along; exact h
  | some p =>
    dsimp only
    rw [OnCore.assemble_via]
    refine .via (OnCore.noDraw_assemble ..) ?_
    unfold Along
    exact h.set (r := none) nofun
omit h

variable (g n m) (x : Command τ ⊕ In)
/-- A run of an attempt is old, starts on a request that the party takes, or goes on by one reply. -/
def Next (m' : Machine) : Prop := ∀ n' sid a msg c L, m'.runs n' = some (.online sid a msg c L) →
  m.runs n' = some (.online sid a msg c L) ∨ n' = n ∧
  ((c = none ∧ ∃ h S, x = .inl (.sign ⟨h, S, msg, .attempt sid a⟩) ∧ ∃ b ∈ m.loaded sid, b.hold = h ∧ b.task.S = S) ∨
    ∃ c₀ L₀ y, m.runs n = some (.online sid a msg c₀ L₀) ∧ L = y :: L₀ ∧ ((c = c₀ ∧ ∀ W, y ≠ .W W) ∨ ∃ W b, y = .W W ∧ L₀ = [] ∧
      m.loaded sid = some b ∧ c = pickAt g sid b.hold.key msg (unpack W + pubDigits sid (g (.expandA b.hold.key.1)) ((m.got sid false).pub a))))
variable {g n m x}
theorem old_next {m'} (h : Old m m') : Next g n m x m' := fun _ _ _ _ _ _ e => .inl (h _ _ _ _ _ _ e)
theorem next_set {m' : Machine} (e : m'.runs = m.runs) {sid a msg c L} (h : (c = none ∧ ∃ h S, x = .inl (.sign ⟨h, S, msg, .attempt sid a⟩) ∧
      ∃ b ∈ m.loaded sid, b.hold = h ∧ b.task.S = S) ∨ ∃ c₀ L₀ y, m.runs n = some (.online sid a msg c₀ L₀) ∧ L = y :: L₀ ∧
      ((c = c₀ ∧ ∀ W, y ≠ .W W) ∨ ∃ W b, y = .W W ∧ L₀ = [] ∧ m.loaded sid = some b ∧
        c = pickAt g sid b.hold.key msg (unpack W + pubDigits sid (g (.expandA b.hold.key.1)) ((m.got sid false).pub a)))) :
    Next g n m x (m'.set n (Run.online sid a msg c L)) := fun n' _ _ _ _ _ q => by
  by_cases c : n' = n
  · subst c; cases (update_self ..).symm.trans q; exact .inr ⟨rfl, h⟩
  · exact .inl (e ▸ (update_of_ne c ..).symm.trans q)
attribute [local irreducible] pick pickAt digest Attempt.openW Attempt.openCheck Attempt.respond pubDigits vCoef vConst unpack in
theorem online_next {sid a msg c y L} (run : m.runs n = some (.online sid a msg c L)) :
    Along g (Fourth n m (.inr y)) (fun r => Next g n m (.inr y) r.2) (Sets.online i n m sid a msg c (y :: L)) := by
  have same : Old m m := fun _ _ _ _ _ _ => id
  unfold Sets.online
  cases ld : m.loaded sid with
  | none => exact old_next same
  | some b =>
    refine .oracle ?_
    dsimp only
    split
    · contradiction
    · rename_i W e; cases e
      refine .mu ?_
      rw [openV, LawfulMonad.bind_assoc]
      refine picked (key := b.hold.key) ?_
      cases pk : pickAt g sid b.hold.key msg _ with
      | none => exact old_next (same.set (r := none) nofun)
      | some p => exact .send (fun _ _ _ _ _ e => nomatch e) (next_set rfl (.inr ⟨_, _, _, run, rfl, .inr ⟨W, b, rfl, rfl, ld, pk.symm⟩⟩))
    · rename_i e; cases e
      exact .send (fun _ _ _ _ _ e => nomatch e) (next_set rfl (.inr ⟨_, _, _, run, rfl, .inl ⟨rfl, nofun⟩⟩))
    · rename_i e; cases e
      refine .send (fun _ _ _ _ q e => ?_) (old_next (same.set (r := none) nofun))
      cases q; cases e
      exact ⟨_, _, _, b, run, rfl, ld, by simp⟩
    · exact old_next same
attribute [local irreducible] Sets.gather Machine.keying Machine.join Sets.batch pick in
theorem step_next (x : Command τ ⊕ In) : Along g (Fourth n m x) (fun r => Next g n m x r.2) (Sets.step i n m x) := by
  have same : Old m m := fun _ _ _ _ _ _ => id
  have no (a : rounds.At) (e : a.1.attempt = none) : Fourth n m x a := fun _ _ _ _ q => nomatch e.symm.trans q
  have up {p} (h : Still g (Fourth n m x) m p) : Along g (Fourth n m x) (fun r => Next g n m x r.2) p := h.mono fun _ => old_next
  rcases x with c | y
  · show Along _ _ _ (Sets.start i n m c)
    unfold Sets.start
    split
    · exact same.fetch (old_next same) fun _ e => up (keying_still no e ..)
    · exact old_next (same.set (by nofun))
    · split_ifs
      swap; · exact old_next same
      exact same.fetch (old_next same) fun _ e => up (keying_still no e ..)
    · split_ifs
      exacts [fun _ => old_next same, old_next same]
    · rename_i old _ _
      cases m.stored old with
      | none => exact old_next same
      | some z => exact same.fetch (old_next same) fun _ e => up (batch_still no e ..)
    · split_ifs with v
      swap; · exact old_next same
      obtain ⟨b, ld, e⟩ := v.1
      unfold Sets.online
      rw [show Machine.loaded _ _ = _ from ld]
      exact .oracle ⟨nofun, fun _ => .send (fun _ _ _ _ _ e => nomatch e) (next_set rfl (.inl ⟨rfl, _, _, rfl, b, ld, e⟩))⟩
    · exact old_next (same.set (by nofun))
    · exact old_next same
  · unfold Sets.step
    dsimp only
    split
    · exact up (keying_still no same ..)
    · exact up (join_still same ..)
    · exact up (batch_still no same ..)
    · rename_i v; exact online_next v
    · exact up (gather_still same ..)
    · exact old_next same
end Block.Sets.Late
