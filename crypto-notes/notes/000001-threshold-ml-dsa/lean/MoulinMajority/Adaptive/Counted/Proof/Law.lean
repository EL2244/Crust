import MoulinMajority.Adaptive.Counted.Proof.LawMove
import MoulinMajority.Adaptive.Counted.Proof.LawFall
import MoulinMajority.Adaptive.Counted.Proof.LawMend
import Common.Hops.Proof.LawComp
/-! # The stored form has the distribution of the simulator behind the front -/
noncomputable section
namespace MoulinMajority.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem Par.serve {E : σ → τ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (u : ∀ x s t, E s t → Par (fun a b => a.1 = b.1 ∧ E a.2 b.2) (h x s) (h' x t)) (p : Prog Q R α) {s t} (e : E s t) :
    Par (fun a b => a.1 = b.1 ∧ E a.2 b.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, e⟩
  | draw q k ih => exact .draw q fun b => ih b e
  | ask x k ih => exact (u x s t e).bind fun a b r => r.1 ▸ ih a.1 r.2
/-- A layer with no oracle of its own. -/
theorem run_plain (ν) (s : σ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (l : α → σ → Prog Q' R' β) (A : Unit → Prog Q R α) :
    (⟨σ, Empty, Nothing, ν, fun _ => pure ((), s), fun x s => (h x s).via fun y => call (Sum.inl y),
      fun a s => (l a s).via fun y => call (Sum.inl y)⟩ : Layer Unit R α Unit R' β).run A () = (A ()).serve h s >>= fun r => l r.1 r.2 := by
  simp only [Layer.run, pure_bind, ← via_serve, ← via_bind, aside, serve_via, serve_call, Common.keeps, serve_still, via_self, Functor.map_map, id_map']
theorem par_answer (hG : G.Fit) (x : Act G) {z : Stand G} {n b} (h : Good z n b) :
    Par (fun r r' => (r.1, r.2.1) = r'.1 ∧ Stays (grown (begun z) x r.1) r.2.1.w r.2.2 r'.2) (Sim.answer ∅ x (z, n)) ((answer x z).serve Book.answer b) := by
  rcases x with x | j
  · simp only [Sim.answer, union_empty]
    rw [← bind_pure (Prog.serve ..)]
    exact (mirrors_move z x n b ⟨h.1, rfl, h.2⟩).bind fun _ _ r => .ret r
  simp only [Sim.answer, answer, union_empty, notMem_empty, if_false]
  split_ifs
  · obtain ⟨b', e, g, l⟩ := patched mends G z n b j hG h
    rw [serve_map, e]
    refine .ret ⟨rfl, g.1, Eq.trans ?_ l, h.2⟩
    exact List.map_map ..
  · exact .ret ⟨rfl, h.1, rfl, h.2⟩
theorem begun_eq (l : List (Party G × Task G)) (x : Counted.Call G) (y : x.act.Reply) : x.begun l y = grown l x.act y := by
  cases x <;> first | rfl | (cases y <;> rfl)
theorem sameLaw : SameLaw := fun G all A hG => by
  let h (x : Counted.Call G) (l) : Prog (Act G) Act.Reply _ := .ask x.act fun y => .ret (x.shown l y, x.begun l y)
  let h' (x : Counted.Call G) (z) := (fun r => (x.shown (begun z) r.1, r.2)) <$> answer x.act z
  let last (o) (z : Stand G) : OverIdeal Box.Output := if z.Counts o then (letI := Bad.of z.fallen; Sim.last o z.s) else pure ⟨none, []⟩
  have e₁ := (run_plain (fun _ => pure ()) (.init, ⟨[], []⟩) (Sim.answer ∅) (fun o z => last (trim all o) z.1) ((Counted.front G Win).run A)).trans
    (congrArg (fun p => Prog.serve _ p _ >>= _) (run_plain _ [] h (fun a _ => pure a) A))
  have e₂ := (run_plain (fun _ => pure ()) ⟨[], fun _ => none⟩ Book.answer (fun o _ => pure o) ((steps G all).run A)).trans
    (congrArg (fun p => Prog.serve _ p _ >>= _) (run_plain (fun _ => pure ()) Stand.init h' (fun o z => up (last (trim all o) z)) A))
  refine .of_eq (e₁.trans (Eq.trans ?_ ((Hop.run_comp ..).trans e₂).symm))
  simp only [serve_seq, serve_serve_pair, serve_pure, serve_up, bind_map_left, pure_bind, LawfulMonad.bind_assoc, bind_pure]
  refine ((Par.serve (E := fun s t => s.2.1 = t.1 ∧ Stays s.1 t.1.w s.2.2 t.2) ?_ (A ()) ?_).bind fun a b r => ?_).eq
  · rintro x ⟨l, z, n⟩ ⟨_, b⟩ ⟨rfl, f, e, ok⟩
    obtain rfl : begun z = l := e
    simp only [h, h', Prog.ask_eq, serve_seq, serve_call, serve_map, Functor.map_map, _root_.map_bind]
    refine (par_answer hG x.act ⟨f, ok⟩).bind ?_
    rintro ⟨y, z', n'⟩ ⟨_, b'⟩ ⟨rfl, r⟩
    exact .ret ⟨rfl, rfl, begun_eq _ x y ▸ r⟩
  · exact ⟨rfl, ⟨List.nodup_nil, rfl, nofun, fun _ => rfl, rfl, nofun⟩, rfl, nofun⟩
  · rw [r.1, r.2.1]
    simpa using Par.maps (R := Eq) (f := id) (g := id) _ fun _ => rfl
end MoulinMajority.Adaptive.Stored
