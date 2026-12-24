import Graupel.Proof.PassesFinish
import Graupel.Proof.PassesKernel
import Graupel.Proof.PassesRead
import Graupel.Proof.PassesTight
noncomputable section
namespace Graupel.Proof.Passes
open Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel.Proof.Noise.Shapes (Stage strict_eq)
open Graupel.Proof.Rows hiding Name

theorem bind_bind {α β γ : Type} (m : Build α) (f : α → Build β) (g : β → Build γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := funext fun n => by
  simp only [bind, List.append_assoc, List.length_append, add_assoc]
theorem pure_then {α β : Type} (a : α) (f : α → Build β) : pure a >>= f = f a := (rfl)
theorem upTo_eq {β : Type} (k : (Fin 4 → Ct) → Ct → (Fin 7 → Ct) → Build β) : upTo k = front >>= fun p => k p.1 p.2.1 p.2.2 := by
  simp only [upTo, front, bind_bind, pure_then]
def rest (x : Fin 4 → Ct) (hot : Ct) (h : Fin 7 → Ct) : Build Outputs := do
  let e ← finish x hot
  pure ⟨fun g => (e.x (.ofNat 2 g)).wire, fun k => (e.u k).wire, fun k => (h k).wire, e.holder.wire⟩
theorem sample_eq : sample = front >>= fun p => rest p.1 p.2.1 p.2.2 :=
  (show sample = upTo rest by delta sample upTo rest; with_reducible rfl).trans (upTo_eq _)
theorem sample_starts : ∃ f, sample = inputs >>= f := ⟨_, by delta sample; with_reducible rfl⟩
variable {r : Stage}
theorem Held.tail {β γ : Type} {m : Build β} {f : β → Build γ} {s : Build γ} {q} (e : s = m >>= f) (h : Held r 0 (s 0).2)
    (k : Ends r (f (m 0).1) q) : q (s 0).1 := by subst e; exact k _ h.append.2
theorem Held.head {β γ : Type} {m : Build β} {s : Build γ} {p} (e : ∃ f, s = m >>= f) (h : Held r 0 (s 0).2) (k : Ends r m p) :
    p (m 0).1 := by obtain ⟨f, rfl⟩ := e; exact k _ h.append.1
theorem Low.sized {x : Wire} (h : Low 4 x) : Sized x.claim 760 0 0 := fun σ =>
  let ⟨_, sharp, _⟩ := h.1.2.2.2; ⟨h.2 σ, by simp [sharp.b], by simp [sharp.g], by simp [sharp.e], by simp [sharp.e], by simp [sharp.f2]⟩
theorem marks_starts {φ : Fin 8 → Ct} (h : ∀ i, Exact (r.ws (φ i).wire)) : ∀ l : List (Fin 8),
    Marks r Exact (l.foldr (fun i S => put S (φ i).wire true) 0)
  | [] => marks_zero _
  | i :: l => (marks_starts h l).put fun _ => h i
theorem tight_drop {P : Program} (h : ∀ i : Fin P.length, Tight r i P[i]) (n) (j : Fin (P.drop n).length) :
    Tight r (n + j) (P.drop n)[j] := by
  simpa only [Fin.getElem_fin, List.getElem_drop] using h ⟨n + j, by have := j.2.trans_eq List.length_drop; omega⟩
attribute [local irreducible] sample front inputs finish in
theorem sizes {C G ws} (brief : Brief C) (runs : Runs G (program C 0) ws)
    (extra : ∀ i : Fin (program C 0).length, Extra ws (ws i) (program C 0)[i]) :
    (∀ k, Sized (ws (outputs.u k)).claim (11 * 10 ^ 13) (11 * 10 ^ 13) (10 ^ 12)) ∧ (∀ g < 2, Low 4 (ws (outputs.x g))) ∧
      (∀ k, Low 4 (ws (outputs.heads k))) ∧ Low 4 (ws outputs.holder) := by
  let r : Stage := ⟨G, ⟨C, 0⟩, ws⟩
  have tight (i : Fin (program C 0).length) : Tight r i (program C 0)[i] := ⟨(runs i).2, extra i⟩
  have held : Held r 0 (sample 0).2 := fun i => by
    simpa only [program, zero_add, Fin.getElem_fin, List.getElem_map] using tight ⟨i, i.2.trans_eq (List.length_map _).symm⟩
  have check := marked_all ⟨C, 0⟩
  rw [marked, strict_eq, strict_eq] at check
  obtain ⟨S, S', one, four, ends⟩ := walk_sound (r := r) _ (tight_drop tight _)
    (marks_starts (Held.head sample_starts held (ends_inputs fun _ _ _ => brief.stream)) _) (marks_zero _) (marks_zero _) check
  simp only [last, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, Nat.beq_eq] at ends
  obtain ⟨⟨⟨⟨⟨⟨x, hot⟩, level⟩, x0⟩, x1⟩, heads⟩, holder⟩ := ends
  refine ⟨Held.tail (q := fun O => ∀ k, Sized (ws (O.u k)).claim _ _ _) sample_eq held (.bind (ends_finish
    (fun f σ => (brief.equal f σ).trans (small_le σ)) (fun w => (four _ (x w).1.1).under (x w).1.2 (x w).2) (one _ hot) level)
    fun _ h => .pure h), fun g hg => ?_, fun k => four _ (heads k), four _ holder⟩
  interval_cases g
  exacts [four _ x0, four _ x1]
theorem run : Run := fun C G sw brief derives rounds => by
  obtain ⟨ws, runs, final, extra⟩ := tight_run C 0 G
  obtain ⟨u, x, heads, holder⟩ := sizes brief runs extra
  choose part hp using elt_surjective
  let O := outputs
  exact ⟨⟨fun g => (ringElement (part (ws (O.x (g / 4))).c.1 (.ofNat 4 g)), ringElement (part (ws (O.x (g / 4))).c.2 (.ofNat 4 g))),
      fun k => ctL sw (fun k => (ws (O.heads k)).c) (ws (O.u k)).c G.gamma k, ctB sw (ws O.holder).c⟩, ws,
    derives.1, derives.2, runs, rounds, final, fun g => ⟨_, _, Prod.ext (hp _).symm (hp _).symm, rfl⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun k => ⟨above_u (u k), (above_short (heads k).sized).1 k, (above_short holder.sized).2.1 k,
      fun j => (above_short (x _ ((by decide : ∀ (k : Fin 7) j, (nonceSource k j).1 < 2) k j)).sized).2.2 k j⟩⟩
end Graupel.Proof.Passes
