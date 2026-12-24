import Rime.Proof.KeyGeneration.ShellFourOps
import Rime.Reasons.Proof.Base
open Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control
open Rime.Keygen.Shell.Four (mem_sent lead_le)
variable {ρ : Row} {W : World ρ.n}

def blankInst : Run (setting ρ W) → Run (setting ρ W)
  | .one _ _ m => .one 0 0 m
  | .two _ _ v e m => .two 0 0 v e m
  | .three _ _ v v' e r s _ m => .three 0 0 v v' e r s 0 m
  | .four _ _ v _ r s e _ _ m => .four 0 0 v 0 r s e 0 (fun _ => []) m
def blankStore (s : Store ρ W) : Store ρ W :=
  ⟨s.offered, fun h => (s.committed h).map fun _ => bare, fun h => (s.revealed h).map fun y => (bare, ⟨y.2.S, [], 0, y.2.commits, 0⟩)⟩
def blank (s : Model.State ρ W) : Model.State ρ W :=
  ⟨0, s.vk, s.description, s.runs.map fun y => (y.1, y.2.map blankInst), s.processes.map fun y => process y.1.gid y.2.i,
    fun m => blankStore (s.kept m), []⟩
def Lens (i : Party (setting ρ W)) : Run (setting ρ W) → Prop
  | .four _ _ _ _ _ _ _ _ got _ => ∀ j ∈ Rime.below i, (got j).length = (sent j i).length
  | _ => True
structure Inv (s : Model.State ρ W) : Prop where
  label : ∀ p ∈ s.description, p.name.length < 256
  lens : ∀ y ∈ s.runs, ∀ a ∈ y.2, Lens y.1 a

theorem getD_map_idxOf {α β : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) (f : α → β) (d : β) :
    (l.map f).getD (l.idxOf a) d = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf h]; rfl
theorem getD_flat {ι α β : Type} [BEq α] [LawfulBEq α] {l : List ι} {f : ι → List α} {g : ι → List β} {c : α} {j : ι} (d : β)
    (len : ∀ i ∈ l, (g i).length = (f i).length) (hj : j ∈ l) (hc : c ∈ f j) (only : ∀ i, c ∈ f i → i = j) :
    (l.flatMap g).getD ((l.flatMap f).idxOf c) d = (g j).getD ((f j).idxOf c) d := by
  induction l with
  | nil => cases hj
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases e : c ∈ f i
    · obtain rfl := only i e
      rw [List.idxOf_append_of_mem e, List.getD_append _ _ _ _ (len i (by simp) ▸ List.idxOf_lt_length_of_mem e)]
    · rw [List.idxOf_append_of_notMem e, List.getD_append_right _ _ _ _ (by rw [len i (by simp)]; omega), len i (by simp),
        Nat.add_sub_cancel_left]
      exact ih (fun k m => len k (by simp [m])) ((List.mem_cons.1 hj).resolve_left fun h => e (h ▸ hc))
theorem lead_of_led {G : Setting} {C : PieceSet G} {i : Party G} (h : C ∈ dealtBy i) : dealer C = some i := by simpa using (List.mem_filter.1 h).2
theorem lead_held {G : Setting} {C : PieceSet G} {i : Party G} (h : C ∈ held i) : ∃ j, dealer C = some j := by
  refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, List.mem_finRange i, (List.mem_filter.1 h).2⟩)
theorem seed_at {G : Setting} {i : Party G} {got : Party G → List Key} (f : PieceSet G → Key)
    (len : ∀ j ∈ Rime.below i, (got j).length = (sent j i).length) {C : PieceSet G} (h : C ∈ held i) :
    ((dealtBy i).map f ++ (Rime.below i).flatMap got).getD ((dealtBy i ++ (Rime.below i).flatMap (sent · i)).idxOf C) 0 =
      (dealer C).elim 0 fun j => if j = i then f C else (got j).getD ((sent j i).idxOf C) 0 := by
  obtain ⟨j, e⟩ := lead_held h
  rw [e, Option.elim_some]
  split
  · next c =>
    have m : C ∈ dealtBy i := Live.mem_led (c ▸ e)
    rw [List.idxOf_append_of_mem m, List.getD_append _ _ _ _ (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem m),
      getD_map_idxOf m]
  · next c =>
    have m : C ∉ dealtBy i := fun m => c (Option.some.inj (e.symm.trans (lead_of_led m)))
    rw [List.idxOf_append_of_notMem m, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
      Nat.add_sub_cancel_left]
    refine getD_flat 0 len ?_ (mem_sent e h) fun k u => ?_
    · simpa [Rime.below] using lt_of_le_of_ne (lead_le e h) c
    · exact Option.some.inj ((lead_of_led (List.mem_filter.1 u).1).symm.trans e)

variable (g : Control.Table (signer ρ W))
theorem keys_from (i : Party (setting ρ W)) {a : Run (setting ρ W)} (h : Lens i a) (r) :
    Live.val g (keysFrom (shownBy (Live.val g (a.spill i r))) i (blankInst a) r) = Live.val g (roundKeys i a r) := by
  cases a <;> cases r <;> try rfl
  rename_i run rs v v' rho sid e₃ ps got mine e
  have sp : Live.val g ((held i).mapM fun C => (dealer C).elim (pure 0) fun j =>
      if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0) : Y (signer ρ W) (List Key)) =
      some ((held i).map fun C => (dealer C).elim 0 fun j => if j = i then g (.h (.dealDraw rs (.seed C))) else
        (got j).getD ((sent j i).idxOf C) 0) := val_mapM g _ _ _ fun C _ => by
    cases dealer C
    · rfl
    · simp only [Option.elim_some]; split <;> rfl
  have shown : shownBy (Live.val g (Run.spill i (.four run rs v v' rho sid e₃ ps got mine) (.four e))) =
      ⟨g (.h (.dealDraw rs .root)) :: ((dealtBy i).map fun C => g (.h (.dealDraw rs (.seed C)))) ++ (Rime.below i).flatMap got, 0,
        (parties _).map ps, []⟩ := by
    simp only [Run.spill, val_bind, val_mapM', val_H, mapM_some, Option.bind_some, val_pure, shownBy]
  rw [shown]
  simp only [keysFrom, blankInst, roundKeys, val_bind, sp, val_mapM', val_H, mapM_some, Option.bind_some, val_pure]
  refine congrArg some (congrArg₂ (fun a b => _ :: a ++ b) (List.map_congr_left fun j _ => by
    rw [show ((parties (setting ρ W)).map ps).getD j.val 0 = ps j by simp [parties, List.getD_eq_getElem?_getD]])
    (List.map_congr_left fun C m => ?_))
  rw [List.cons_append, add_comm, List.getD_cons_succ]; exact seed_at _ h m
theorem box_ne {p : Description (setting ρ W)} {seed i r b} (h : Live.val g (unboxed (T := signer ρ W) p seed i r) = some b) : b ≠ [] := by
  simp only [unboxed, check, unbox, val_bind, Option.bind_eq_some_iff, val_test_some, val_H, val_pure, Option.some.injEq] at h
  obtain ⟨_, ⟨_, t, -⟩, _, rfl, _, -, _, -, rfl⟩ := h
  have w : 0 < (setting ρ W).width := lt_of_lt_of_le i.pos (Nat.le_add_right ..)
  intro e
  have n := congrArg List.length e
  simp only [xorBytes, List.length_zipWith, (t i).2, secretLength, B.bytes, List.length_ofFn, List.length_nil] at n
  dsimp only [setting] at *; omega
theorem roundWhy_blank (p i x) (a : Run (setting ρ W)) (r) : roundWhy p i x (blankInst a) r = roundWhy p i x a r := by
  cases a <;> cases r <;> rfl
theorem sessionWhy_blank (i gid) (y : Masked.Req ρ W) (s) : sessionWhy i gid y (blankStore s) = sessionWhy i gid y s := by
  cases y with
  | offer | commit => rfl
  | reveal hd => simp only [sessionWhy, blankStore, Option.isSome_map]
  | sign hd => simp only [sessionWhy, blankStore]; cases s.revealed hd <;> rfl
theorem why_from (y : Move ρ W) {s : Model.State ρ W} (h : Inv s) :
    Live.val g (whyFrom (ev g ((secrets W).tell y s)) y (blank s)) = Live.val g (why W.C y s) := by
  have told : ev g ((secrets W).tell y s) = (Live.val g (shownAt y s)).getD .none := ev_map ..
  rw [told]
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases y with
  | name | start | ack => rfl
  | deliver m r =>
    simp only [whyFrom, why, whyWith, shownAt, blank, val_bind, val_need, List.getElem?_map]
    rcases params with _ | p
    · rfl
    rcases e : runs[m]? with _ | ⟨j, _ | a⟩
    · rfl
    · rfl
    simp only [Option.map_some, Option.bind_some, val_test, Option.isSome_some, if_true, val_attempt, val_pure,
      Option.getD_some, roundWhy_blank, keys_from g j (h.lens _ (List.mem_of_getElem? e) a rfl)]
  | recover j r =>
    simp only [whyFrom, why, whyWith, shownAt, blank, val_bind, val_need, val_attempt, val_test, val_pure]
    rcases params with _ | p
    · rfl
    by_cases c : j ∈ W.C
    · simp only [c, not_true, if_false, Option.bind_some, Option.bind_none]
    simp only [c, not_false_eq_true, if_true, Option.bind_some]
    cases e : Live.val g (unboxed (T := signer ρ W) p (seed j) j r) with
    | none => simp [ShownValues.none]
    | some b => simp [box_ne g e]
  | request m y =>
    simp only [whyFrom, why, whyWith, blank, val_bind, val_need, List.getElem?_map]
    rcases procs[m]? with _ | ⟨k, a⟩
    · rfl
    simp only [Option.map_some, Option.bind_some, process, sessionWhy_blank]
end Rime.Reasons
