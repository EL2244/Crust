import ExactSeeds.Robust.Proof.StepReplyOrderTied
import ExactSeeds.Robust.Proof.StepReplyOrderMove
/-! The invariant after a party has moved or closed a task. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

variable {E : X.G.H → List X.Shut}
theorem ended_new (o : Order p none) (run : (p.m.tasks false i)[n]? = some (some u))
    (new : ∀ j, ∀ w ∈ E j, w ∈ p.m.ended j ∨ (j = i ∧ X.Closes p.T u w)) :
    ∀ j, ∀ z ∈ E j, ∃ u, X.InRun p.m p.T u ∧ X.Closes p.T u z ∧ p.said u.g j := fun j z h => by
  rcases new j z h with h | ⟨rfl, h⟩
  · exact o.ended j z h
  · obtain ⟨-, kind, ld, -, sd, -⟩ := o.tasks false j n u run nofun
    exact ⟨u, Leads.inRun ld kind, h, sd⟩
theorem inv_pending (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) (run : (m.tasks false i)[n]? = some (some u))
    (key : u.key = .inl r) (stp : X.Steps T u v) (w : Cleared (pub ((m, s), L, T) ((m, x), (st', W), T)) u) {live : Bool}
    (mv : Moved st' st₁' i n r u.view v.view live) (l : live ↔ v.Goes X.t) (q : v.step X.t ≠ .stop) (z : Same st₁ st₁')
    (new : ∀ j, ∀ w ∈ E j, w ∈ m.ended j ∨ (j = i ∧ X.Closes T u w)) :
    Inv μ (some (i, n, v)) (({ m with ended := E }, withSt s st₁), L, T) (({ m with ended := E }, x), (st₁', W), T) := by
  obtain ⟨k, kind, mem, fit, lv, ns, came, nw⟩ := pending I.order run stp w
  refine ⟨rfl, rfl, order_moved (au := false) (i := i) (n := n) (R := m.tasks) I.order (mv.reach I.order.reach) mv.keeps mv.batches mv.length
    (fun _ _ => mv.request) (fun _ _ h => mv.other fun e => h ⟨rfl, e⟩) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => ⟨h, v, rfl, kind⟩) (fun _ h => ?_) (ended_new I.order run new) ?_, tied_noted (tied_moved I.tied mv z) m.tasks E⟩
  · rw [run] at h; cases h
  · rintro _ _ _ ⟨⟩
    refine ⟨⟨u, kind ▸ run, k⟩, mem, fit, lv, q, ns, came, nw, ?_, fun r' e => ?_⟩
    · unfold Entered
      rw [k, key]
      exact ⟨_, List.mem_of_getElem? mv.placed, rfl, List.prefix_rfl⟩
    · obtain rfl : r = r' := Sum.inl.inj ((k.trans key).symm.trans e)
      exact ⟨live, mv.placed, l⟩
theorem inv_shut (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) (run : (m.tasks false i)[n]? = some (some u))
    (key : u.key = .inl r) {w} (mv : Moved st' st₁' i n r u.view w false) (z : Same st₁ st₁')
    (new : ∀ j, ∀ w ∈ E j, w ∈ m.ended j ∨ (j = i ∧ X.Closes T u w)) :
    Inv μ none ((Mem.put { m with ended := E } false i n none, withSt s st₁), L, T)
      ((Mem.put { m with ended := E } false i n none, x), (st₁', W), T) :=
  have _ := key
  ⟨rfl, rfl, order_moved (au := false) (i := i) (n := n) (R := (m.put false i n none).tasks) I.order (mv.reach I.order.reach) mv.keeps
    mv.batches mv.length (fun _ _ => mv.request) (fun _ _ h => mv.other fun e => h ⟨rfl, e⟩) (fun _ _ _ => put_other)
    (fun _ _ => put_length _ _)
    (fun z h => (put_none z h).elim) (fun _ _ => ⟨_, mv.placed, rfl⟩) (ended_new I.order run new) nofun,
    tied_noted (tied_moved I.tied mv z) (m.put false i n none).tasks E⟩
theorem keeps_same (st : X.St) : Keeps st st :=
  ⟨fun h => ⟨_, h, rfl, id, id, id⟩, id, fun h => ⟨_, h, .refl _⟩, id, id, id, id, id, id, id⟩
theorem inv_pending_audit (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) (run : (m.tasks true i)[n]? = some (some u))
    (stp : X.Steps T u v) (nr : ¬ u.Reveals X.t) : Inv μ (some (i, n, v)) ((m, s), L, T) ((m, x), (st', W), T) := by
  obtain ⟨-, au, ld, goes, sd, -⟩ := I.order.tasks true i n u run nofun
  obtain ⟨k, kind, mem, fit, lv, ns, came, nw⟩ := pending I.order run stp fun h => (nr h).elim
  refine ⟨rfl, rfl, order_moved (au := true) (i := i) (n := n) (R := m.tasks) (E := m.ended) I.order I.order.reach (keeps_same _) rfl
    (fun _ => rfl) (fun _ z h => ⟨z, h, rfl⟩) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => ⟨h, v, rfl, kind⟩) nofun I.order.ended ?_, I.tied⟩
  rintro _ _ _ ⟨⟩
  refine ⟨⟨u, kind ▸ run, k⟩, mem, fit, lv, audit_goes au goes nr (steps_follows stp), ns, came, nw, ?_, fun r' e => ?_⟩
  · have := (I.order.of_said ld sd).2.2.1
    obtain ⟨l, e⟩ := au_iff.1 au
    unfold Entered at this ⊢
    rw [k]
    rw [e] at this ⊢
    exact this
  · rw [run_au e] at kind; cases kind
theorem inv_shut_audit (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) :
    Inv μ none ((m.put true i n none, s), L, T) ((m.put true i n none, x), (st', W), T) :=
  ⟨rfl, rfl, order_moved (au := true) (i := i) (n := n) (R := (m.put true i n none).tasks) (E := m.ended) I.order I.order.reach
    (keeps_same _) rfl (fun _ => rfl) (fun _ z h => ⟨z, h, rfl⟩) (fun _ _ _ => rfl) (fun _ _ _ => put_other)
    (fun _ _ => put_length _ _)
    (fun z h => (put_none z h).elim) nofun I.order.ended nofun, tied_noted I.tied (m.put true i n none).tasks m.ended⟩
end ExactSeeds.Robust.Proof.Setup.Taking
