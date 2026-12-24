import LargeTables.Proof.Wire.Moves.Streams

/-! # The step on streams -/
noncomputable section
namespace LargeTables.Wire.Moves
namespace Streams
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal coupled_seq coupled_maps)
open LargeTables.Wire.Rare (toCells cell_run coversC Held held_of_run covers_via mem_who)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {T T' : Cells R} {B : Rec R} {U : Set (KeyAt p)} {M M' : Mem R} {j : p.Party} {J : Job R}
  {chals : List Chal} {v : View p}
attribute [local irreducible] Common.each

/-- What follows the terms in the first sender. -/
def tail₀ (C C' : Finset p.Party) (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) (M : Mem R) (m : l.Msg R) : OnCells R ((l.Msg R × l.Shut R) × Mem R) :=
  (shutO C C' j J chals l).via toCells >>= fun z => (bodiesO j l).via toCells >>= fun b => pure ((m, z) + b, M.keep j l m z)
theorem on_number (G : Good C B U) (a : B.Allows C (.send j (.number v) J chals)) (h : Rel C C' B U M M' T T') (m)
    (keys : B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin → ∀ l ∈ v.list.signers \ C, T (.table (.key .wrap v 0 l)) ≠ none) :
    Coupled (Out C C' (B.sent C j (.number v) J chals) (U ∪ shownKeys C B j J chals (.number v))) 1 0 (law (tail₀ C C' j (.number v) J chals M m) T)
      (law ((early C C' j J chals (.number v)).via toCells >>= fun _ => (tail C C' j (.number v) J chals B M' m).via toCells) T') := by
  simp only [tail₀, shutO, early, via_bind, via_pure, covers_via, macs_via, LawfulMonad.bind_assoc, pure_bind, op, via_call, toCells, bodiesO]
  refine front (reads_covers v) h.off fun z K K' n₁ hz => front (reads_macs v j _) n₁.off fun t L L' n₂ ht => ?_
  have n := n₁.trans n₂
  replace h := h.move n
  replace hz : Held L v z := (Held.plain (held_of_run hz) n₁.off).keep n₂.grows
  replace ht := (macs_of_run ht).plain n₂.off
  have new : L (.spot (.wrap v j)) = none := by have := h.wrap v j; rwa [if_neg a.2.1] at this
  have shut : (⟨.wrap, v, 0, j⟩ : KeyAt p) ∉ U := fun u => a.2.1 ((G.opened v (G.keys _ u).2.2).1 (G.keys _ u).1)
  generalize e : (J.numbersOf C' chals v (J.masked chals z) j, t) = y
  rw [tail, via_bind, via_sample, law, law, lawWith_seq, lawWith_sample_seq, cell_run, ro_none _ new, PMF.bind_map]
  refine coupled_seq (Rel := fun (x w : Numbers R × Terms R) => y + x = w) ?_ ?_
  · exact MoulinCores.coupled_unif (Equiv.addLeft y)
  rintro x _ rfl
  have k := h.noted (K := update L (.spot (.wrap v j)) (some x)) a m (y + x) (fun c o => update_of_ne (by rintro rfl; exact o) ..)
    (fun w l o => update_of_ne (fun u => o (by cases u; exact ⟨rfl, rfl⟩)) ..) (fun w i l o => update_of_ne (fun u => by cases u) ..)
    (fun w o => by cases o; exact ⟨shut, z, t, hz, ht, by rw [update_self, shut_self, e, add_sub_cancel_left]⟩) nofun
  simp only [bodiesO, pure_bind]
  split_ifs with c
  · exact unwrapping _ k (all_sent c.1) (mem_who.2 (.inr ⟨rfl, rfl⟩)) jobs_self
      (fun l o => by rw [update_of_ne fun u => by cases u]; exact Swap.Grows.ne_none n.grows (keys c l o)) fun _ => ⟨fun u => u.2.2, fun u => ⟨c.1, c.2, u⟩⟩
  · have : shownKeys C B j J chals (.number v) = ∅ := Set.eq_empty_of_forall_notMem fun _ u => c ⟨u.1, u.2.1⟩
    rw [this, Set.union_empty]
    exact Coupled.pure ⟨rfl, k⟩
theorem on_release (G : Good C B U) (a : B.Allows C (.send j (.release v) J chals)) (h : Rel C C' B U M M' T T') (m)
    (keys : ∀ i : Fin 16, B.Shows C J chals j v i.val ∧ J.Passes v i → ∀ l ∈ v.list.signers \ C, T (.table (.key .lock v i l)) ≠ none) :
    Coupled (Out C C' (B.sent C j (.release v) J chals) (U ∪ shownKeys C B j J chals (.release v))) 1 0 (law (tail₀ C C' j (.release v) J chals M m) T)
      (law ((tail C C' j (.release v) J chals B M' m).via toCells) T') := by
  have new (i : Fin 16) : T (.spot (.lock v i j)) = none := by have := h.lock v i j; rwa [if_neg fun x => a.2.1 x.1] at this
  have shut (i : Fin 16) : (⟨.lock, v, i, j⟩ : KeyAt p) ∉ U := fun u => a.2.1 ((G.keys _ u).2.1 (G.keys _ u).1)
  have f := fresh_locks (T := T) (v := v) (j := j) id injective_id (fun i => Released v i) (fun i => J.responseAt C' chals v i j) fun i _ => new i
  rw [← unif_pi] at f
  simp only [tail₀, shutO, via_each, via_ite, via_map, via_pure, op, via_call, toCells]
  rw [tail, via_bind, via_sample, law, law, lawWith_seq, lawWith_sample_seq, Label.noise, PMF.monad_map_eq_map, PMF.bind_map]
  refine coupled_seq f ?_
  rintro ⟨_, K⟩ w ⟨rfl, b, c⟩
  dsimp only [id] at b c
  have k := h.noted (K := K) a m (fun i : Fin 16 => if Released v i then w i else 0) (fun x o => c x fun i _ u => by subst u; exact o)
    (fun _ _ _ => c _ fun _ _ u => by cases u) (fun u i l o => c _ fun _ _ x => o (by cases x; exact ⟨rfl, rfl⟩)) nofun fun u i o => by
      cases o
      refine ⟨shut i, ?_⟩
      split_ifs with r
      · rw [shut_self]; simp only [if_pos r]; exact b i r
      · exact (c _ fun i' r' x => r (by cases x; exact r')).trans (new i)
  simp only [comp_def, via_bind]
  refine front (reads_bodies _) k.off fun y L L' n _ => ?_
  have := unlocking (J := J) (chals := chals) (U' := shownKeys C B j J chals (.release v)) ((m, fun i : Fin 16 => if Released v i then w i else 0) + y)
    (k.move n) (fun i => B.Shows C J chals j v i.val ∧ J.Passes v i) (fun i x => ⟨x.1.1, all_sent x.1.2.1⟩) jobs_self
    (fun i x l o => Swap.Grows.ne_none n.grows (by rw [c (.table _) fun _ _ u => by cases u]; exact keys i x l o))
    (fun _ _ ⟨i, _, _, _, e⟩ => by split_ifs at e <;> cases e) fun u i l => ⟨fun ⟨i', s, _, o, e⟩ => by
      split_ifs at e with ps <;> cases e
      exact ⟨rfl, ⟨s, ps⟩, o⟩, fun ⟨e, s, o⟩ => ⟨i, s.1, l, o, by rw [if_pos s.2, e]⟩⟩
  rw [via_bind] at this
  convert this
  rfl
theorem sending {l} (G : Good C B U) (a : B.Allows C (.send j l J chals)) (h : Rel C C' B U M M' T T') :
    Coupled (Out C C' (B.sent C j l J chals) (U ∪ shownKeys C B j J chals l)) 1 0 (law (sendC (midSend C C') j l J chals B M) T)
      (law (sendC (eagerSend C C') j l J chals B M') T') := by
  simp only [sendC, midSend, rest, eagerSend, via_bind, via_sample, via_pure]
  refine front (reads_total l) h.off fun total K K' n₁ ht => front (q := sample _) (fun _ => trivial) n₁.off fun u L L' n₂ _ => ?_
  have e : completed C B M' j l J total u = completed C B M j l J total u := by simp only [completed, h.mem.1]
  have back {c} (o : Plain c) (x : K' c ≠ none) : L c ≠ none := Swap.Grows.ne_none n₂.grows (n₁.off c o ▸ x)
  replace h := h.move (n₁.trans n₂)
  rw [e]
  cases l with
  | number v => exact on_number G a h _ fun c l o => back (c := .table _) trivial (total_wraps ht c l o)
  | release v => exact on_release G a h _ fun i c l o => back (c := .table _) trivial (total_locks ht i c l o)
  | _ =>
    simp only [shutO, bodiesO, early, tail, Label.noise, via_pure, pure_bind, via_bind, via_sample, shownKeys, Set.union_empty, law, lawWith_sample_seq]
    rw [show (pure () : PMF Unit) = .pure () from rfl, PMF.pure_bind]
    exact Coupled.pure ⟨rfl, h.noted a _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) nofun nofun⟩
theorem steps : Steps C C' (midSend (R := R) C C') (eagerSend C C') (Rel C C') :=
  ⟨Rel.first, fun h c x => h.off c (probed_plain x), fun X h a b g _ => h.probes X a b g, fun z G h => h.hash z G, fun _ _ _ _ G a _ h => sending G a h⟩
end Streams

theorem stepStreams : StepStreams := fun _ _ _ _ F => (Streams.steps.le F).trans (Streams.drop_early _ _ F)

end LargeTables.Wire.Moves
