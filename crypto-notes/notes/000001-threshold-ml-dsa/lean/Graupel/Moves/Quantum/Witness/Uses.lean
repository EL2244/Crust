import Graupel.Moves.Quantum.Proof.EdgeFront
import Graupel.Moves.Quantum.Proof.SolveHash
import Graupel.Moves.Quantum.Witness.Programs
/-! # The game and the layers at a call of an oracle, and the key of the call in superposition -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control
open Graupel.Control (Sure sure_all sure_bind)
open Graupel.Adaptive.After.Control (passes)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type}

theorem still : Still := fun E L kem F S => by
  have kept {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {P : Layer I R α I' R' α'} {o o' c} (h : P.Profile o o' c) (x s) (u : o x) :
      Leaves (·.2 = s) (P.host x s) := let ⟨_, e, _⟩ := h x s u; e ▸ Leaves.map _ (.of_forall (fun _ => rfl) _)
  let k := kem.keygen.support_nonempty.some
  let t : Table := .above (Classical.arbitrary _)
  let v : Vault L kem := .first (fun _ => k.1) fun _ => ⟨k.2, 0, 0, fun _ _ => none, 0⟩
  let c := AfterKeygen.machines F (fun _ => k.1) t 0 0
  let w : Log (scheme F) := ⟨(t, fun _ => k.1), []⟩
  let x : Call F S := .inl (.inl (.oracle (.inr (0, .coinKey 0 0))))
  refine ⟨fun test y => ?_, fun o n h => ?_, fun o n h => ?_, ⟨_, Edge.profile_front F S⟩,
    Hop.Pass.profile_comp (Solve.profile_players F S _ _ _ _) (Solve.profile_real F _)⟩
  · rintro ((x | _) | _) ⟨a, b, κ, h, g, l, f⟩ u <;> try cases u
    rcases x with z | _ | _ | _ <;> cases u
    exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, by cases b <;> rfl⟩
  · have := kept h x (.inr (true, ⟨w, (fun _ => k.1, ∅), c, c, fun _ => [], .start, ⟨fun _ _ => none, [], []⟩, v⟩)) rfl (0 : Key)
    cases congrArg (·.2.vault.log) (Sum.inr.inj this)
  · have := kept h x (.inr (true, ⟨keyGenDist.support_nonempty.some, none, w, (fun _ => k.1, ∅), c, c, fun _ => [], .start, [], ⟨[], []⟩⟩), v) rfl (0 : Key)
    cases congrArg (·.2.log) this

/-! ## The noted key -/
variable (S) in
/-- The run that notes the last fall, on moves. -/
abbrev spied (j : Party) (p : Player F α) (k : Party × Key) : Player F (α × Party × Key) :=
  p.serve (fun x k => (fun r => (r, seen (S := S) F j (.inl (.inl x)) r k)) <$> call x) k
theorem spy_around {j c d} {p : Moves.Control.Given L kem → Player F α} : (fun y => spy F j (around F S ∅ c d p y) (0, 0)) =
    around F S ∅ c d fun y => spied S j (p y) (0, 0) := by
  have one (p : Player F α) (k) : spy F j (moves F S p) k = moves F S (spied S j p k) := by
    induction p generalizing k with
    | ret a => rfl
    | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b k)
    | ask x f ih => exact congrArg (Prog.ask _) (funext fun r => ih r _)
  unfold around
  rw [toList_empty]
  exact funext fun y => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => one ..))
variable {g : (z : Query kem.CT) → z.Ans} {j : Party} {w : Conf F} {k : Party × Key}
theorem spied_plays {p : Player F α} {P} (h : Plays g p w P) : Plays g (spied S j p k) w fun u => P (u.1.1, u.2) := by
  induction p generalizing w k with
  | ret a => exact h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact sure_bind.2 ((sure_bind.1 h).mono fun r u => ih r.1 u)
theorem spied_bind {p : Player F α} {f : α → Player F β} {P P'} (h : Plays g (spied S j p k) w P)
    (h' : ∀ r, P r → Plays g (spied S j (f r.1.1) r.1.2) r.2 P') : Plays g (spied S j (p >>= f) k) w P' :=
  (congrArg (Plays g · w P') (serve_seq ..)).mpr (h.bind h')
theorem spied_wary {y} {p : Player F (Bytes × Sig)} {P : Party × Key → Conf F → Prop} (h : Plays g (spied S j p k) w fun u => P u.1.2 u.2) :
    Plays g (spied S j (wary F y p) k) w fun u => P u.1.2 u.2 := by
  have copy (p : Player F (Bytes × Sig)) (w : Conf F) (k l) (h : Plays g (spied S j p k) w fun u => P u.1.2 u.2) :
      Plays g (spied S j (p.serve (fun x w => (fun r => (r, Moves.Control.noted w x r)) <$> call x) l) k) w fun u => P u.1.2 u.2 := by
    induction p generalizing w k l with
    | ret a => exact h
    | draw q f ih => exact fun b m => ih b w k l (h b m)
    | ask x f ih => exact sure_bind.2 ((sure_bind.1 h).mono fun r u => ih r.1 r.2 _ _ u)
  exact spied_bind (copy p w k _ h) fun _ u => u
theorem spied_asks {p : Prog (Query kem.CT) Query.Ans α} : Plays g (spied S j (asks F p) k) w fun u => u.1.2 = k ∧ u.2 = w := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ih _
theorem spied_takes {I : Party × Key → Prop} {s₀ : Seat L} (l : List (Seat L)) {z} (fresh : ∀ s ∈ l, s ≠ s₀ ∧ I (s.2, (w.state s).1.2.held j))
    (i : I k ∨ ∃ s ∈ l, ¬ w.log.Corrupt s) (good : ¬ w.log.Corrupt s₀) :
    Plays g (spied S j (takes F l z) k) w fun u => I u.1.2 ∧ u.2.state = w.state ∧ ¬ u.2.log.Corrupt s₀ := by
  induction l generalizing w k z with
  | nil => exact ⟨i.resolve_right nofun, rfl, good⟩
  | cons s l ih =>
    refine sure_bind.2 ((congrArg (Sure g · _) (answer_fall w s)).mpr ?_)
    split_ifs with c
    · exact ih (fun s m => fresh s (.tail _ m)) (i.imp_right fun ⟨_, m, n⟩ => ⟨_, (List.mem_cons.1 m).resolve_left fun e => n (e ▸ c), n⟩) good
    · exact ih (w := { w with log := w.log.add (.corrupt s) }) (fun s m => fresh s (.tail _ m)) (.inl (fresh s (.head _)).2) fun u =>
        (corrupt_fall.1 u).elim (fresh s (.head _)).1.symm good
attribute [local irreducible] rings Tamper.Short ends passes wary toured takes asks in
theorem uses : Uses := fun _ L _ F S _ c d _ l sized opened aligned path len few none' P msg j any out good => by
  subst none'
  unfold raider
  rw [spy_around]
  refine ends_sure ∅ c d _ (fun _ => Reshare.Control.sure_rings opened) _ fun g k κ a w m _ short at' => Sure.mono (spied_wary (P := fun k w =>
    ¬ w.log.Corrupt (stop l, j) ∧ ∃ i ∈ P, k = (i, (w.state (stop l, j)).1.2.held i)) ?_) fun _ u _ _ => u
  rw [LawfulMonad.bind_assoc]
  refine spied_bind (spied_plays (plays_toured at' sized m aligned short path len few)) fun x ⟨_, u⟩ => ?_
  have mine := good j (mem_insert_self ..)
  refine spied_bind (spied_takes (s₀ := (stop l, j)) (I := fun k => ∃ i ∈ P, k = (i, (x.2.state (stop l, j)).1.2.held i)) _ ?_ ?_
    ((u.stand.corrupt _).not.2 mine.2)) fun z v => spied_bind spied_asks fun _ e => ⟨e.2 ▸ v.2.2, e.1 ▸ e.2 ▸ v.2.1 ▸ v.1⟩
  · simp only [List.mem_map, mem_toList]
    rintro _ ⟨i, m, rfl⟩
    have ne : i ≠ j := fun e => out (e ▸ m)
    have other := good i (mem_insert_of_mem m)
    have := u.holder.pairs i j other.1 mine.1 (notMem_empty _) (notMem_empty _) ne
    rw [u.stand.now (notMem_empty _) other.2, u.stand.now (notMem_empty _) mine.2] at this
    exact ⟨fun e => ne (Prod.mk.inj e).2, i, m, congrArg _ this⟩
  · obtain ⟨i, m⟩ := any
    exact .inr ⟨_, List.mem_map_of_mem (mem_toList.2 m), (u.stand.corrupt _).not.2 (good i (mem_insert_of_mem m)).2⟩
end Graupel.Reshare.Moves.Steady.Control
