import Refine.Frazil.Proof.Tables.Levers.Sums
/-! # The outputs of shared coins and adders -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open _root_.MoulinCores.Circuits (Bit)

theorem runs_ok {α β C : Type} {code : Result (α × C)} {f : α → β} {script : Result (β × C)} (h : Runs code f script) {r}
    (e : code = ok r) : script = ok (f r.1, r.2) := by
  have h' : (code >>= fun r => ok (f r.1, r.2)) = script := h
  rw [← h', e]; simp
theorem all_top {C B : Type} (c : C) (l : List B) : All (fun _ _ _ => True) c l (l.map fun _ => 0) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => trivial)

theorem leverValues_of (h : LeverScripts) : LeverValues := by
  intro W C B S L holds shows Keeps hL c
  refine ⟨fun T w t own coins g r hT ho hc hg e => ?_, fun x pieces up n r copies h0 hn hp hl e => ?_⟩
  · have ho' : own.val.length = w + 15 ∨ own.val.length = w + 16 := ho.imp_left (·.1)
    have w7 := hT.cells.cells.2.2
    let _ : Inhabited B := ⟨own.val[0]'(by omega)⟩
    have s := runs_ok (((h W C B S L c).1 T w t hT).2.2.2.2 own coins g (by omega) (by omega) hc hg).1 e
    refine ⟨(InLanes.iff hL).2 ((shared_tr (InLanes.wired hL id).top (InLanes.joins_top hL g.val) hT ho' hc _ _ (fun _ _ => all_top c _)
      fun _ _ => all_top c _).out s).1, fun k hk x coin hx hy i hi => ?_⟩
    exact (List.forall₂_map_left_iff (f := form)).1
      (((shared_tr (InLanes.wired hL (g.val * · + k)) (InLanes.joins hL W hg hk) hT ho' hc x coin hx hy).out s).2 i hi)
  · let _ : Inhabited B := ⟨x.val.head h0⟩
    have s := runs_ok ((h W C B S L c).2.2 x pieces up n copies h0 hn hp hl).1 e
    refine ⟨(InLanes.iff hL).2 ((adders_tr (InLanes.wired hL id).top 0 h0 hn hp (all_top c _) (all_top c _) (all_top c _)).out s).1,
      fun l u v y hu hv hy => ?_⟩
    obtain ⟨es, sum, carries, p1, p2, p3⟩ := ((adders_tr (InLanes.wired hL id) l h0 hn hp hu hv hy).out s).2
    exact ⟨es, sum, carries, p1, (List.forall₂_map_left_iff (f := form)).1 p2, p3⟩

end Refine.Frazil.Tables.Proof
