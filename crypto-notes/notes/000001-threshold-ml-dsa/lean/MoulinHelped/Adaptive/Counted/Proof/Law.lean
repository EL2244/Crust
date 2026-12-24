import MoulinHelped.Adaptive.Counted.Proof.LawMove
import MoulinHelped.Adaptive.Counted.Proof.LawFall
import MoulinHelped.Adaptive.Counted.Proof.LawRound
import MoulinHelped.Adaptive.Counted.Proof.LawPads
import MoulinHelped.Adaptive.Counted.Proof.LawKeep
import Common.Hops.Proof.LawComp
/-! # The stored form has the distribution of the simulator behind the front -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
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
theorem par_move (x : Move G) {z : Stand G} {y n b} (h : Good y z n b) (u : Lined z y.spoke) :
    Par (fun r r' => r.1 = r'.1.1 ∧ r.2.1 = r'.1.2.1 ∧ Stays r'.1.2.2 (grown (begun z) (.move x) r.1) r.2.1.w r.2.2 r'.2)
      (Sim.answer ∅ (.move x) (z, n)) ((answer (.move x) (z, y)).serve Book.answer b) := by
  simp only [Sim.answer, union_empty]
  by_cases q : Rounded x
  · match x with
    | .online (.fastSign c ts msg x) =>
      rw [answer, serve_map, Stand.move, StateT.run_map, Functor.map_map, ← bind_pure_comp, ← bind_pure_comp]
      refine (abreast_open u c ts msg x z.links y n b h.1).bind ?_
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ ⟨rfl, rfl, f⟩
      exact .ret ⟨rfl, rfl, f, rfl, h.2⟩
    | .online (.fastNext c r x) =>
      rw [answer, serve_map, Stand.move, StateT.run_map, Functor.map_map, ← bind_pure_comp, ← bind_pure_comp]
      refine (abreast_reply u c r x z.links y n b h.1).bind ?_
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ ⟨rfl, rfl, f⟩
      exact .ret ⟨rfl, rfl, f, rfl, h.2⟩
  · have e : answer (.move x) (z, y) = (fun r => (r.1, r.2, y)) <$> z.move (@hooks G (Bad.of z.fallen)) (@around G (Bad.of z.fallen) (session z.w x)) noRounds x := by
      rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact (q trivial).elim
    rw [e, serve_map, ← bind_pure_comp, ← bind_pure_comp]
    exact (mirrors_move z x q n b ⟨h.1, rfl, h.2⟩).bind fun _ _ r => .ret ⟨congrArg (·.1) r.1, congrArg (·.2) r.1, r.2⟩
theorem par_answer (hG : G.Fit) (x : Act G) {z : Stand G} {y n b} (h : Good y z n b) (u : Lined z y.spoke) (t : z.Tidy) :
    Par (fun r r' => (r.1 = r'.1.1 ∧ r.2.1 = r'.1.2.1 ∧ Stays r'.1.2.2 (grown (begun z) x r.1) r.2.1.w r.2.2 r'.2 ∧ Lined r'.1.2.1 r'.1.2.2.spoke) ∧ r.2.1.Tidy)
      (Sim.answer ∅ x (z, n)) ((answer x (z, y)).serve Book.answer b) := by
  refine .left ?_ (sim_tidy t x n)
  rcases x with x | j
  · exact ((par_move x h u).right (kept t u x)).mono fun _ _ r => ⟨r.1.1, r.1.2.1, r.1.2.2, r.2⟩
  simp only [Sim.answer, answer, union_empty, notMem_empty, if_false]
  split_ifs
  · obtain ⟨b', e, g, u', l, f⟩ := patched hG h u j
    rw [serve_seq, e, pure_bind, serve_seq, ← bind_pure_comp]
    generalize (List.range z.w.committed.length).foldl (Stand.patchAt z.fallen j) (z, n) = r at *
    rw [← show r.1.fallen = z.fallen from congrArg List.toFinset f]
    refine (par_rounds g.1 u' j).bind ?_
    rintro ⟨z', _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, f, v, e⟩
    rw [begun, ← e] at l
    rw [← e] at f
    exact .ret ⟨rfl, rfl, ⟨f, (List.map_map ..).trans l, h.2⟩, v.without j⟩
  · exact .ret ⟨rfl, rfl, ⟨h.1, rfl, h.2⟩, u⟩
theorem begun_eq (l : List (Party G × Task G)) (x : Counted.Call G) (y : x.act.Reply) : x.begun l y = grown l x.act y := by
  cases x <;> first | rfl | (cases y <;> rfl)
theorem sameLaw : SameLaw := fun G all A hG => by
  let h (x : Counted.Call G) (l) : Prog (Act G) Act.Reply _ := .ask x.act fun y => .ret (x.shown l y, x.begun l y)
  let h' (x : Counted.Call G) (z : Stand G × Side G) := (fun r => (x.shown (begun z.1) r.1, r.2)) <$> answer x.act z
  let last (o) (z : Stand G) : OverIdeal Box.Output := letI := Bad.of z.fallen; Sim.last o z.s
  have e₁ := (run_plain (fun _ => pure ()) (.init, { coins := [], moved := [] }) (Sim.answer ∅) (fun o z => last (trim all o) z.1) ((Counted.front G Win).run A)).trans
    (congrArg (fun p => Prog.serve _ p _ >>= _) (run_plain _ [] h (fun a _ => pure a) A))
  have e₂ := (run_plain (fun _ => pure ()) ⟨[], fun _ => none⟩ Book.answer (fun o _ => pure o) ((steps G all).run A)).trans
    (congrArg (fun p => Prog.serve _ p _ >>= _) (run_plain (fun _ => pure ()) (Stand.init, Side.init) h' (fun o z => up (last (trim all o) z.1)) A))
  refine .of_eq (e₁.trans (Eq.trans ?_ ((Hop.run_comp ..).trans e₂).symm))
  simp only [serve_seq, serve_serve_pair, serve_pure, serve_up, bind_map_left, pure_bind, LawfulMonad.bind_assoc, bind_pure]
  refine ((Par.serve (E := fun s t => s.2.1 = t.1.1 ∧ Stays t.1.2 s.1 t.1.1.w s.2.2 t.2 ∧ Lined t.1.1 t.1.2.spoke ∧ t.1.1.Tidy) ?_ (A ()) ?_).bind fun a b r => ?_).eq
  · rintro x ⟨l, z, n⟩ ⟨⟨_, y⟩, b⟩ ⟨rfl, ⟨f, e, ok⟩, u, t⟩
    obtain rfl : begun z = l := e
    simp only [h, h', Prog.ask_eq, serve_seq, serve_call, serve_map, Functor.map_map, _root_.map_bind]
    refine (par_answer hG x.act ⟨f, ok⟩ u t).bind ?_
    rintro ⟨v, z', n'⟩ ⟨⟨_, _, y'⟩, b'⟩ ⟨⟨rfl, rfl, r, u⟩, t⟩
    exact .ret ⟨rfl, rfl, begun_eq _ x v ▸ r, u, t⟩
  · exact ⟨rfl, ⟨⟨List.nodup_nil, rfl, nofun, fun _ => rfl, rfl, nofun, List.nodup_nil, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩, rfl, nofun⟩,
      lined_init, Stand.tidy_init⟩
  · rw [r.1, r.2.1]
    simpa using Par.maps (R := Eq) (f := id) (g := id) _ fun _ => rfl
end MoulinHelped.Adaptive.Stored
