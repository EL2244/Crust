import AllLive.Proof.KeyOnly.Wary
/-! # The box of nonces and the simulator list their sessions -/
noncomputable section
namespace AllLive.Proof.KeyOnly
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look noted blank)
variable {r : Row} (C : Finset r.Party) (qs : ℕ)

theorem map_set_same {δ ε : Type} (f : δ → ε) {l : List δ} {m : ℕ} {c c' : δ} (h : l[m]? = some c) (e : f c' = f c) :
    (l.set m c').map f = l.map f := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, ← List.map_set, List.set_getElem_self]
theorem noDraw_base (g : Option Table) (y : Bytes) : NoDraw (base g y) := by
  unfold base; split
  · split_ifs; exacts [noDraw_pure _, noDraw_call y]
  · exact noDraw_call y
theorem noDraw_read {hash : Bytes → P Out} (h : ∀ y, NoDraw (hash y)) (set : Inner.Cover) (y : Bytes) : NoDraw (look hash set y) := by
  unfold look; cases set y; exacts [h y, noDraw_pure _]
/-- The verifier refuses the blank output. -/
theorem refuses {hash : Bytes → P Out} (h : ∀ y, NoDraw (hash y)) (k : PK) (g : Bytes → Out) (E : Prop → Bytes → Bool)
    (hE : ∀ ok mu, E ok mu → ok) :
    fixed g (accepts hash 55 k blank.1 blank.2 >>= fun ok => digest hash k blank.1 >>= fun mu => pure (E ok mu)) true = 0 := by
  have d (m) : NoDraw (digest hash k m) := noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _
  have a : NoDraw (accepts hash 55 k blank.1 blank.2) :=
    noDraw_bind (noDraw_bind (noDraw_bind (d _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _) fun _ =>
      noDraw_bind (h _) fun _ => noDraw_pure _) fun _ => noDraw_pure _
  rw [fixed_eval g (noDraw_bind a fun _ => noDraw_bind (d _) fun _ => noDraw_pure _)]
  refine PMF.pure_apply_of_ne _ _ fun e => ?_
  rw [eval_bind, eval_bind, eval_pure] at e
  have := hE _ _ e.symm
  simp only [accepts, verify, eval_bind, eval_pure] at this
  have := congrArg List.length this.1.2
  rw [length_take48] at this
  exact absurd this (by decide)

def heldMus (s : Held.State r) : List Bytes := s.contents.map fun c => List.ofFn c.mu
theorem held_notes : Notes (Held.answer C qs false) Held.ending (fun s => look (base s.g) s.set) (·.k.pk) (heldMus (r := r)) where
  reads _ _ := rfl
  still s := noDraw_read (noDraw_base s.g) s.set
  refuses g s := refuses (noDraw_read (noDraw_base s.g) s.set) s.k.pk g _ fun _ _ h => (of_decide_eq_true h).2.1
  keeps x s := by
    have same {m c c'} (h : s.contents[m]? = some c) (e : c'.mu = c.mu) (y : Bytes) :
        y ∈ (s.contents.set m c').map (fun c => List.ofFn c.mu) ↔ y ∈ heldMus s := by
      rw [map_set_same (fun c : Held.Content r => List.ofFn c.mu) h (congrArg _ e)]; rfl
    cases x with
    | f y => exact leaves_map _ fun _ => ⟨rfl, fun _ => .rfl⟩
    | start mu => exact ⟨rfl, fun y => by simp [heldMus, noted, or_comm]⟩
    | bind m i off =>
      simp only [Held.answer, Bool.false_eq_true, if_false]
      rcases hc : s.contents[m]? with _ | c
      · exact ⟨rfl, fun _ => .rfl⟩
      · dsimp only; split_ifs
        · refine leaves_bind (leaves_true _) fun y _ => ?_
          split_ifs
          · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, same hc rfl⟩
          · exact ⟨rfl, same hc rfl⟩
        · exact ⟨rfl, fun _ => .rfl⟩
    | flag m i streams =>
      simp only [Held.answer]
      rcases hc : s.contents[m]? with _ | c
      · exact ⟨rfl, fun _ => .rfl⟩
      · dsimp only; split
        · exact leaves_bind (leaves_true _) fun _ _ => ⟨rfl, same hc rfl⟩
        · exact ⟨rfl, fun _ => .rfl⟩
    | respond m i want =>
      simp only [Held.answer]
      rcases hc : s.contents[m]? with _ | c
      · exact ⟨rfl, fun _ => .rfl⟩
      · dsimp only; split_ifs
        · exact ⟨rfl, same hc rfl⟩
        · exact ⟨rfl, fun _ => .rfl⟩
def innerMus (s : Inner.State r) : List Bytes := s.contents.map fun c => List.ofFn c.mu
theorem inner_notes : Notes (Inner.answer C qs call) (Inner.ending call) (fun s => look call s.set) (·.pk) (innerMus (r := r)) where
  reads _ _ := rfl
  still s := noDraw_read noDraw_call s.set
  refuses g s := refuses (noDraw_read noDraw_call s.set) s.pk g _ fun _ _ h => (of_decide_eq_true h).2.1
  keeps x s := by
    have same {m c c'} (h : s.contents[m]? = some c) (e : c'.mu = c.mu) (y : Bytes) :
        y ∈ (s.contents.set m c').map (fun c => List.ofFn c.mu) ↔ y ∈ innerMus s := by
      rw [map_set_same (fun c : Inner.Content r => List.ofFn c.mu) h (congrArg _ e)]; rfl
    cases x with
    | f y => exact leaves_map _ fun _ => ⟨rfl, fun _ => .rfl⟩
    | start mu => exact ⟨rfl, fun y => by simp [innerMus, noted, or_comm]⟩
    | bind m i off =>
      simp only [Inner.answer]
      rcases hc : s.contents[m]? with _ | c
      · exact ⟨rfl, fun _ => .rfl⟩
      · dsimp only; split_ifs
        · refine leaves_bind (leaves_true _) fun b _ => leaves_bind (leaves_true _) fun x _ => ?_
          split_ifs
          · exact ⟨rfl, same hc rfl⟩
          · exact ⟨rfl, fun _ => .rfl⟩
        · exact leaves_map _ fun _ => ⟨rfl, same hc rfl⟩
        · exact ⟨rfl, fun _ => .rfl⟩
    | flag m i streams =>
      simp only [Inner.answer]
      rcases hc : s.contents[m]? with _ | c
      · exact ⟨rfl, fun _ => .rfl⟩
      · dsimp only; split_ifs
        · exact leaves_map _ fun _ => ⟨rfl, same hc rfl⟩
        · exact ⟨rfl, fun _ => .rfl⟩
    | respond m i want =>
      simp only [Inner.answer]
      rcases hc : s.contents[m]? with _ | c
      · exact ⟨rfl, fun _ => .rfl⟩
      · dsimp only; split_ifs
        · exact ⟨rfl, same hc rfl⟩
        · exact ⟨rfl, fun _ => .rfl⟩
end AllLive.Proof.KeyOnly
