import Gyre.Async.Quantum.Proof.Attackers.LazyRealMove
open Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)
def Draws (a : Act ℕ (V L)) : Prop := (∃ pid s b k N, a = .loc pid (.deal (.deal s b k N))) ∨ ∃ pid s st z, a = .loc pid (.arith (.mulSend s st z))
theorem named_other (τ ς σ) {a : Act ℕ (V L)} (h : ¬ Draws a) : named p τ ς σ a = named p 0 0 σ a := by
  rcases a with _ | _ | ⟨_, y⟩ | ⟨_, b⟩ | _ | ⟨_, _, m⟩ | _
  · rfl
  · rfl
  · cases y <;> rfl
  · rcases b with d | d | _ | _ | _ | _ | _ | _
    · cases d <;> first | exact absurd (.inl ⟨_, _, _, _, _, rfl⟩) h | rfl
    · cases d <;> first | exact absurd (.inr ⟨_, _, _, _, rfl⟩) h | rfl
    all_goals rfl
  · rfl
  · cases m <;> rfl
  · rfl
theorem named_short {σ} {a a' : Act ℕ (V L)} {ℓ} (h : ¬ Draws a) (e : named p 0 0 σ a = some a') (hl : short ℓ a) : short ℓ a' := by
  rcases a with _ | _ | ⟨_, y⟩ | ⟨pid, b⟩ | _ | ⟨_, _, m⟩ | _
  · cases e; rfl
  · cases e; rfl
  · cases y
    case committee r =>
      change (if _ then _ else _) = _ at e
      split at e <;> cases e
      rfl
    all_goals cases e; rfl
  · rcases b with d | d | _ | _ | _ | _ | _ | ⟨s, l, y⟩
    · cases d <;> first | exact absurd (.inl ⟨_, _, _, _, _, rfl⟩) h | (cases e; rfl)
    · cases d <;> first | exact absurd (.inr ⟨_, _, _, _, rfl⟩) h | (cases e; rfl)
    · cases e; rfl
    · cases e; rfl
    · cases e; exact hl
    · cases e; rfl
    · cases e; rfl
    · obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 (show (σ.procs[pid]?).bind _ = _ from e)
      obtain ⟨z, -, e⟩ := List.exists_of_findSome?_eq_some e
      split at e
      · split at e <;> cases e
        rfl
      · cases e
  · cases e; rfl
  · cases m <;> (cases e; rfl)
  · cases e; rfl
theorem play_dead (h h' τ τ' π m way) {σ : State ℕ (V L)} (hσ : ∀ x ∈ σ.procs, Held (Ranged p) x) {s : Sd L} (hs : ¬ s.n ≤ 128) (pid)
    {b} (hb : (∃ n k N, b = .deal (.deal s n k N)) ∨ ∃ st z, b = .arith (.mulSend s st z)) :
    play p u H h h' τ τ' π m way (.loc pid b) σ = none := by
  rw [play_act]
  refine Option.bind_eq_none_iff.2 fun x hx => ?_
  generalize Hashed.own p u h τ τ' π σ _ = c
  have e : c.live x s = none := Option.eq_none_iff_forall_ne_some.2 fun y hy =>
    hs ((hσ x (mem_of_running hx)).joined s y (joined_of_live hy)).2
  rcases hb with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact congrArg (fun z => Option.map _ (Option.bind z _)) e
  · exact congrArg (fun z => Option.map _ (Option.bind z _)) e
variable (hB : Dealing L) (hF : Fields L) (hp : p.Ok) {h h' : ((i : ι) → X i) → In (V L) → Ans L} {τ τ' : ((i : ι) → X i) → Place (V L) → V L}
  {π : ((i : ι) → X i) → PadName L → V L} {ς : ((i : ι) → X i) → SaltName (V L) → ℕ}
  (hh : Flat h) (hh' : Flat h') (hτ : Flat τ) (hτ' : Flat τ') (hπ : Flat π) (hς : Flat ς)
include hB hF hp hh hh' hτ hτ' hπ hς
theorem rd_move (m : Rec L) (way) {σ : State ℕ (V L)} (hσ : ∀ x ∈ σ.procs, Held (Ranged p) x) (a ℓ) (hl : short ℓ a) :
    Rd (128 + (2 ^ 45 + 2 ^ 43 + 2 * ℓ)) fun t =>
      move p (τ t) (p.open (ς t)) (play p u H (h t) (h' t) (τ t) (τ' t) (π t) m way) a σ := by
  refine Rd.comp (Option.filter fun σ' => p.Capped σ') ?_
  have pl := rd_play p u H hB hF hp hh hh' hτ hτ' hπ m way hσ
  have two {β : Type} (pid) {s : Sd L} (g : ((i : ι) → X i) → ℕ → ℕ → β)
      (F : List β → Local ℕ (V L)) (hg : ∀ j k, Rd 1 fun t => g t j k) (hs : ∀ z, short ℓ (.loc pid (F z)))
      (hF : ∀ z, (∃ n k N, F z = .deal (.deal s n k N)) ∨ ∃ st y, F z = .arith (.mulSend s st y)) :
      Rd (128 + (2 ^ 45 + 2 ^ 43 + 2 * ℓ)) fun t => ((σ.running pid).map fun x => Act.loc pid (F (s.positions.map (g t (positionOf x s))))).bind
        (play p u H (h t) (h' t) (τ t) (τ' t) (π t) m way · σ) := by
    cases σ.running pid
    · exact Rd.const _
    rename_i x
    by_cases e : s.n ≤ 128
    · exact appAll (fun t z => play p u H (h t) (h' t) (τ t) (τ' t) (π t) m way (.loc pid (F z)) σ)
        (Rd.map (k := 128) (fun k _ => hg _ k) (by simpa [Sid.positions] using e)) fun z => pl _ ℓ (hs z)
    · exact Rd.of_all fun t t' => (play_dead p u H _ _ _ _ _ m way hσ e pid (hF _)).trans
        (play_dead p u H _ _ _ _ _ m way hσ e pid (hF _)).symm
  by_cases d : Draws a
  · rcases d with ⟨pid, s, b, k, N, rfl⟩ | ⟨pid, s, st, z, rfl⟩
    · exact two pid (fun t j l => (List.range (s.f + 1)).map fun x => diag (nth (τ t (.key s b j l)) x))
        (fun z => .deal (.deal s b z N)) (fun j l => (hτ (.key s b j l)).comp fun v => (List.range (s.f + 1)).map fun x => diag (nth v x)) (fun _ => rfl) fun _ => .inl ⟨_, _, _, rfl⟩
    · exact two pid (fun t j k => p.open (ς t) (s, st, j, k)) (fun z => .arith (.mulSend s st z))
        (fun j k => Rd.ite (fun _ => Rd.const _) fun _ => hς _) (fun _ => rfl) fun _ => .inr ⟨_, _, rfl⟩
  · simp only [named_other p _ _ σ d]
    exact (Rd.bind₀ fun a' e => pl a' ℓ (named_short p d e hl)).mono (Nat.le_add_left _ _)
end Gyre.Async.Quantum.Lazy.RealD
