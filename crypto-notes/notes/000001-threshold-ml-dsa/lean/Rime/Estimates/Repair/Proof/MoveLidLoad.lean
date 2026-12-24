import Rime.Estimates.Repair.Proof.MoveLidBytes
import Rime.Estimates.Repair.Proof.Still
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Common
open Rime.Estimates.Repair.Still (install)
variable {G : Setting} {T : Signer G} {α β ι : Type}
def moved : Ora T → Bool
  | .h (.identity _) | .h (.run ..) | .h (.mac ..) | .h (.box ..) | .h (.mend ..) => true
  | _ => false
def Open : X T α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask z k => moved z = false ∧ ∀ v, Open (k v)
theorem open_bind {p : X T α} {f : α → X T β} (h : Open p) (h' : ∀ a, Open (f a)) : Open (p >>= f) := by
  show Open (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem open_then {p : Y T α} {f : α → Y T β} (h : Open p.run) (h' : ∀ a, Open (f a).run) : Open (p >>= f).run :=
  open_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem open_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, Open (f i).run) : Open (all l f).run := by
  induction l with
  | nil => trivial
  | cons i l ih => exact open_then (h i) fun _ => ih
theorem open_test (p : Prop) : Open (test (T := T) p).run := by unfold test; split_ifs <;> trivial
theorem open_H {x : Point G} (h : moved (T := T) (.h x) = false) : Open (H (T := T) x).run := ⟨h, fun _ => trivial⟩
theorem open_check (p : Description G) (r : RecoveryData G) : Open (check (T := T) p r).run :=
  open_then (open_test _) fun _ => open_then (open_H rfl) fun _ => open_then (open_H rfl) fun _ => open_then (open_H rfl) fun _ =>
    open_then (open_all fun _ => open_then (open_H rfl) fun _ => open_test _) fun _ => open_then ⟨rfl, fun _ => trivial⟩ fun _ => trivial
theorem Open.noDraw {p : X T α} (h : Open p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h
  | ask z k ih => exact fun v => ih v (h.2 v)
theorem Open.eval {p : X T α} (h : Open p) {γ γ' : (z : Ora T) → z.Ans} (e : ∀ z, moved z = false → γ z = γ' z) :
    Hop.eval γ p = Hop.eval γ' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => rw [eval_ask, eval_ask, e z h.1]; exact ih _ (h.2 _)

theorem noDraw_H (x : Point G) : NoDraw (H (T := T) x).run := fun _ => trivial
theorem noDraw_test (p : Prop) : NoDraw (test (T := T) p).run := (open_test p).noDraw
theorem noDraw_need (o : Option α) : NoDraw (need (T := T) o).run := trivial
theorem noDraw_tries (key sid C) (l : List (Fin 64)) : NoDraw (pieceTries (T := T) key sid C l).run := by
  induction l with
  | nil => trivial
  | cons r l ih =>
    rw [pieceTries]
    with_reducible refine noDraw_optionBind (noDraw_H _) fun _ => ?_
    with_reducible refine noDraw_optionBind (noDraw_need _) fun _ => ?_
    split_ifs
    exacts [trivial, ih]
theorem noDraw_seedId (seed sid C) : NoDraw (seedId (T := T) seed sid C).run := fun _ => trivial
theorem noDraw_noise (a : Held G) (x : T.P) (label : T.A x → Dig) (i : Party G) : NoDraw ((noise x label i).via (a.answer (T := T))) := by
  refine noDraw_via (fun _ => noDraw_each fun j => ?_) fun y => by cases y <;> first | exact fun _ => trivial | trivial
  split_ifs
  exacts [fun _ => trivial, fun _ => trivial, trivial]
theorem noDraw_piece (seed sid C) : NoDraw (piece (T := T) seed sid C).run := by
  rw [piece]; with_reducible exact noDraw_optionBind (noDraw_H _) fun _ => noDraw_tries _ _ _ _
theorem noDraw_lift {p : X T α} (h : NoDraw p) : NoDraw (OptionT.lift p : Y T α).run := noDraw_bind h fun _ => trivial
theorem noDraw_load (P : Public G) (i x) : NoDraw (load (T := T) P i x).run := by
  simp only [load, all, expandA]
  repeat' with_reducible first
    | exact noDraw_test _ | exact noDraw_H _ | exact noDraw_seedId _ _ _ | exact noDraw_piece _ _ _ | exact noDraw_call _
    | exact noDraw_noise _ _ _ _ | refine noDraw_lift ?_ | refine noDraw_optionForM fun _ => ?_
    | refine noDraw_optionMapM fun _ => ?_ | refine noDraw_optionBind ?_ fun _ => ?_
  trivial
theorem noDraw_install (q : Party G) (P l) : NoDraw (install (T := T) q P l) := by
  simp only [install, tested]
  with_reducible refine noDraw_bind (noDraw_optionMapM fun _ => noDraw_optionBind (noDraw_seedId _ _ _) fun _ => ?_) fun _ => ?_
  · exact noDraw_pure _
  split
  exacts [noDraw_map _ (noDraw_load _ _ _), trivial]

variable (γ : (z : Ora T) → z.Ans)
theorem mapM_some {f : α → Option β} {φ : α → β} {l : List α} (h : ∀ x ∈ l, f x = some (φ x)) : l.mapM f = some (l.map φ) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]; rfl
def seedOf (i : Party G) (x : List Key) (C : PieceSet G) : Key := if i ∈ C.1 then 0 else x.getD ((held i).idxOf C) 0
theorem load_congr (P : Public G) {i : Party G} {x x' : List Key} (h : ∀ C, seedOf i x C = seedOf i x' C) :
    load (T := T) P i x = load P i x' := by
  unfold seedOf at h
  simp only [load, h]
  rw [funext h]
theorem seedOf_map (i : Party G) (x : List Key) (C : PieceSet G) : seedOf i ((held i).map (seedOf i x)) C = seedOf i x C := by
  by_cases h : i ∈ C.1
  · simp [seedOf, h]
  have m := List.idxOf_lt_length_of_mem (mem_held.2 h)
  rw [seedOf, if_neg h, List.getD_eq_getElem _ _ (by simpa using m), List.getElem_map, List.getElem_idxOf]
theorem eval_test {p : Prop} {u : Unit} (h : Hop.eval γ (test (T := T) p).run = some u) : p := by
  unfold test at h; split_ifs at h with e
  · exact e
  · cases h
theorem eval_seedId (seed sid C) : Hop.eval γ (seedId (T := T) seed sid C).run = some (γ (.h (.pieceKey seed sid C))).2 := rfl
theorem load_some {P : Public G} {i x a} (h : Hop.eval γ (load (T := T) P i x).run = some a) :
    a.i = i ∧ a.seed = seedOf i x ∧ ∀ C ∈ held i, P.id C = some (γ (.h (.pieceKey (seedOf i x C) P.sid C))).2 := by
  simp only [load, eval_optionBind, Option.bind_eq_some_iff, eval_optionPure, Option.some.injEq] at h
  obtain ⟨u, h₁, k, -, A, -, E, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  refine ⟨rfl, rfl, fun C m => ?_⟩
  have := (eval_optionForM γ _ _).1 h₁ C m
  rw [eval_optionBind, eval_seedId] at this
  exact eval_test γ this
theorem eval_install (q : Party G) (P l) : (Hop.eval γ (install (T := T) q P l)).1 =
    (found q (passed l ((Hop.eval γ (tested P l).run).getD []))).bind fun x => Hop.eval γ (load P q x).run := by
  rw [install, eval_bind]; dsimp only; split <;> rename_i e <;> simp [e]
theorem install_again {q : Party G} {P l a} (h : (Hop.eval γ (install (T := T) q P l)).1 = some a) :
    a.i = q ∧ (Hop.eval γ (install (T := T) q P ((held q).map fun C => (C, a.seed C)))).1 = some a := by
  rw [eval_install] at h
  obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, s, ids⟩ := load_some γ h
  refine ⟨e, ?_⟩
  have t : Hop.eval γ (tested (T := T) P ((held q).map fun C => (C, a.seed C))).run =
      some (((held q).map fun C => (C, a.seed C)).map fun _ => true) := by
    rw [tested, eval_optionMapM]
    refine mapM_some fun y hy => ?_
    obtain ⟨C, m, rfl⟩ := List.mem_map.1 hy
    rw [eval_optionBind, eval_seedId, s]
    simpa using ids C m
  have p (l : List (PieceSet G × Key)) : passed l (l.map fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simpa [passed] using ih
  have f : found q ((held q).map fun C => (C, a.seed C)) = some ((held q).map a.seed) := by
    refine mapM_some fun C m => ?_
    rcases e : ((held q).map fun C => (C, a.seed C)).reverse.find? (·.1 = C) with _ | y
    · simpa using List.find?_eq_none.1 e (C, a.seed C) (List.mem_reverse.2 (List.mem_map_of_mem m))
    · obtain ⟨D, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some e))
      obtain rfl : D = C := by simpa using List.find?_some e
      rw [e]; rfl
  rw [eval_install, t, Option.getD_some, p, f, Option.bind_some, s, load_congr P (seedOf_map q x), h]
end Rime.Estimates.Repair.Moves.Lidded
