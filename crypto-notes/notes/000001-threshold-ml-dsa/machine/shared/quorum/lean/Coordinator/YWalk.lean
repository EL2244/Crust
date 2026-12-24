import Coordinator.YLine
/-! The play with clones is a play on one line. -/
namespace Threshold.Moulin.Out.Y
open Skel hiding upd
open E2E Classical Lang Orc
variable {O : Oracle} {m : Nat → Machine XQ Store} {R : Coordinator} {W : Num → Com} {c : Docket} {F : Stage PartySlots → Prop} {Ok : Bytes → Prop}
  {Sane : Option Store → Prop} {s₀ : Stage PartySlots}

noncomputable def view (s : Stage Pools) : Stage PartySlots := swap s fun k => ((s.side k).1.find? (·.2 = (true, (s.side k).2))).bind (·.1)
noncomputable abbrev mv (m : Nat → Machine XQ Store) (R : Coordinator) (W : Num → Com) (c : Docket) :=
  move R (c.serve m) (min c.S.length 128) fun k => Honest W (c.who k)
/-- Moves keep F, requests are Ok, and they run without fault on sane stores. -/
structure Ground (O : Oracle) (m : Nat → Machine XQ Store) (R : Coordinator) (W : Num → Com) (c : Docket) (F : Stage PartySlots → Prop) (Ok : Bytes → Prop)
    (Sane : Option Store → Prop) : Prop where
  step : ∀ s x, F s → ∃ r, Gives O (mv m R W c s x) r ∧ F r.2
  queue : ∀ s, F s → ∀ k, ∀ u ∈ s.queue k, Ok u
  run : ∀ k z u, Honest W (c.who k) → Sane z → Ok u → ∃ a y, Step O (c.serve m) k z (u, some a) y ∧ Sane y
def Pool (O : Oracle) (m : Nat → Machine XQ Store) (c : Docket) (Ok : Bytes → Prop) (Sane : Option Store → Prop) (z₀ z : Option Store) (k : Nat)
    (p : List (Option Store × Bool × Chain) × Chain) : Prop :=
  (∀ v ∈ p.2, Ok v.1) ∧ (z, true, p.2) ∈ p.1 ∧ ∀ e ∈ p.1, Sane e.1 ∧ (e.2.1 = true → Line O (c.serve m) k z₀ e.2.2.reverse e.1)
def Inv (O : Oracle) (m : Nat → Machine XQ Store) (R : Coordinator) (W : Num → Com) (c : Docket) (F : Stage PartySlots → Prop) (Ok : Bytes → Prop)
    (Sane : Option Store → Prop) (s₀ : Stage PartySlots) (s : Stage Pools) : Prop :=
  ∃ l t x, s = swap t x ∧ (∀ v, Gives O ((script v l).via (mv m R W c) s₀) (v, t)) ∧ F t ∧ ∀ k, Pool O m c Ok Sane (s₀.side k) (t.side k) k (x k)
theorem pool_upd {z z' : PartySlots} {x : Pools} {k p} (h : ∀ j, Pool O m c Ok Sane (s₀.side j) (z j) j (x j)) (e : ∀ j, j ≠ k → z' j = z j)
    (a : Pool O m c Ok Sane (s₀.side k) (z' k) k p) (j : Nat) : Pool O m c Ok Sane (s₀.side j) (z' j) j (upd x k p j) := by
  unfold upd
  split
  · next y => rw [y]; exact a
  · next y => rw [e j y]; exact h j
theorem Pool.add {z₀ z k p e v y} (h : Pool O m c Ok Sane z₀ z k p) (he : e ∈ p.1) (a : Step O (c.serve m) k e.1 v y) (b : Sane y) :
    Pool O m c Ok Sane z₀ z k (p.1 ++ [(y, e.2.1, e.2.2 ++ [v])], p.2) :=
  ⟨h.1, List.mem_append_left _ h.2.1, fun f hf => (List.mem_append.1 hf).elim (h.2.2 f) fun g => by
    rw [List.mem_singleton.1 g]; exact ⟨b, fun t => Line.snoc.2 ⟨_, (h.2.2 e he).2 t, a⟩⟩⟩
theorem relink_inv (G : Ground O m R W c F Ok Sane) {s} (h : Inv O m R W c F Ok Sane s₀ s) (x : Move) :
    ∃ r, Gives O (c.relink m R W s x) r ∧ Inv O m R W c F Ok Sane s₀ r.2 := by
  obtain ⟨l, t, p, rfl, g, f, q⟩ := id h
  have go : ∀ x a p', (∀ k, x ≠ .take k) → (∀ k, Pool O m c Ok Sane (s₀.side k) (t.side k) k (p' k)) → ∃ r, Gives O (move R
      (fun y _ _ => .ret (a, y, false)) (min c.S.length 128) (fun k => Honest W (c.who k)) (swap t p') x) r ∧ Inv O m R W c F Ok Sane s₀ r.2 :=
    fun x a p' hx q' =>
      let ⟨r, g1, f1⟩ := G.step t x f
      let ⟨e, _, g2⟩ := move_swap hx g1 p'
      ⟨_, g2, l ++ [x], r.2, p', rfl, fun v => script_snoc g1 l _ (g v), f1, e ▸ q'⟩
  cases x with
  | take k => exact ⟨_, rfl, h⟩
  | skip k => exact ⟨_, rfl, h⟩
  | xof y => exact go (.xof y) [] p nofun q
  | drop k => exact go (.drop k) [] p nofun q
  | next y => exact go (.next y) [] p nofun q
  | hand k a =>
    simp only [Docket.relink]
    by_cases ho : Honest W (c.who k)
    case neg => rw [if_pos ho]; exact go _ _ _ nofun q
    rw [if_neg (not_not_intro ho), show (swap t p).side = p from rfl, show (swap t p).queue = t.queue from rfl]
    cases he : (p k).1[num a.nat.tail]? with
    | none => exact ⟨_, rfl, h⟩
    | some e =>
    have me := List.mem_of_getElem? he
    have ok : ∀ u, ((p k).2.map (·.1) ++ t.queue k)[e.2.2.length]? = some u → Ok u := fun u y =>
      (List.mem_append.1 (List.mem_of_getElem? y)).elim (fun y => let ⟨v, a, b⟩ := List.mem_map.1 y; b ▸ (q k).1 v a) (G.queue t f k u)
    have add : ∀ v y, Step O (c.serve m) k e.1 v y → Sane y → Inv O m R W c F Ok Sane s₀
        { swap t p with side := upd p k ((p k).1 ++ [(y, e.2.1, e.2.2 ++ [v])], (p k).2), flag := (swap t p).flag || false } := fun v y a b =>
      ⟨l, t, _, by rw [Bool.or_false]; rfl, g, f, pool_upd q (fun _ _ => rfl) ((q k).add me a b)⟩
    simp only [Option.elim_some]
    split
    · next u _ y =>
      obtain ⟨b, z, a1, a2⟩ := G.run k e.1 u ho ((q k).2.2 e me).1 (ok u y)
      refine ⟨_, (a1 (fun _ => e.1) rfl).map _, ?_⟩
      have := add _ _ a1 a2
      rw [← show upd (fun _ => e.1) k z k = z by simp [upd]] at this
      exact this
    · next u _ y => exact ⟨_, rfl, add (u, none) _ rfl ((q k).2.2 e me).1⟩
    · next u r _ _ =>
      split
      case isFalse => exact ⟨_, rfl, h⟩
      next y =>
      obtain ⟨z, e⟩ := e
      cases y.1
      obtain ⟨z', l1, l2⟩ := Line.snoc.1 (((q k).2.2 _ me).2 rfl)
      cases l1.one (((q k).2.2 _ (q k).2.1).2 rfl)
      have np : Pool O m c Ok Sane (s₀.side k) z k ((p k).1, (p k).2 ++ [(u, r)]) := ⟨fun v hv => (List.mem_append.1 hv).elim ((q k).1 v) fun b => by
        rw [List.mem_singleton.1 b]; exact G.queue t f k u (List.mem_of_mem_head? y.2), me, (q k).2.2⟩
      cases r with
      | none => exact go (.skip k) _ _ nofun (pool_upd q (fun _ _ => rfl) ((show z = t.side k from l2) ▸ np))
      | some b =>
        obtain ⟨r, g1, f1⟩ := G.step t (.take k) f
        obtain ⟨e1, _, g2⟩ := take_swap y.2 ho (l2 t.side rfl) g1 (upd p k ((p k).1, (p k).2 ++ [(u, some b)]))
        exact ⟨_, g2, l ++ [.take k], r.2, _, rfl, fun v => script_snoc g1 l _ (g v), f1, pool_upd q (fun j y => by simp [e1, upd, y])
          (by rw [e1, show upd t.side k z k = z by simp [upd]]; exact np)⟩
    · exact ⟨_, rfl, h⟩
theorem view_eq {s} (h : Inv O m R W c F Ok Sane s₀ s) (v) : ∃ l, Gives O ((script v l).via (mv m R W c) s₀) (v, view s) := by
  obtain ⟨l, t, p, rfl, g, -, q⟩ := h
  have e : (fun k => ((p k).1.find? (·.2 = (true, (p k).2))).bind (·.1)) = t.side := funext fun k => by
    cases y : (p k).1.find? (·.2 = (true, (p k).2)) with
    | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 y _ (q k).2.1)
    | some v =>
      have a := ((q k).2.2 v (List.mem_of_find?_eq_some y)).2
      have b := List.find?_some y
      rw [of_decide_eq_true b] at a
      exact (a rfl).one (((q k).2.2 _ (q k).2.1).2 rfl)
  refine ⟨l, ?_⟩
  rw [view, show (swap t p).side = p from rfl, e]
  exact g v
/-- Each result of the play with clones is a result of a play on one line. -/
theorem linked_le {w : World Store} {a} (G : Ground O m R W c F Ok Sane) (g : Gives O (c.opening R W w (c.partySlots w)) (a, s₀)) (f : F s₀)
    (h : ∀ k, Sane (c.partySlots w k)) (h' : ∀ k, ∀ P ∈ w.procs, P.who = c.who k → Sane (some P.store)) (B : Player Pools) :
    Always O (fun r => ∃ B', Gives O (c.stage m R W w B') r) (c.linked m R W w B) := by
  have e : s₀.side = c.partySlots w := (run_swap g ()).1
  refine Always.bind (Always.of_gives (run_swap g _).2.2 (Always.map ((Always.via (I := Inv O m R W c F Ok Sane s₀)
    (fun _ x a => let ⟨_, g, b⟩ := relink_inv G a x; Always.of_gives g b) B _ ⟨[], s₀, _, rfl, fun _ => rfl, f, fun k => ?_⟩).mono fun r a => ?_)))
  · refine ⟨fun _ y => absurd y List.not_mem_nil, e ▸ List.mem_cons_self, List.forall_mem_cons.2 ⟨⟨h k, fun _ => (congrFun e k).symm⟩, fun v y => ?_⟩⟩
    obtain ⟨P, b, rfl⟩ := List.mem_map.1 y
    exact ⟨h' k P (List.mem_filter.1 b).1 (of_decide_eq_true (List.mem_filter.1 b).2), nofun⟩
  · exact let ⟨l, b⟩ := view_eq a r.1; ⟨_, g.bind b⟩
theorem relink_budget (hR : ∀ q ∈ [R.take, R.next, R.call], ∃ n, n < 2 ^ 24 ∧ q.cost = some n)
    (hs : ∀ x k a, (c.serve m x k a).Budget (fun _ => 1) (2 ^ 31)) (s : Stage Pools) (x : Move) :
    (c.relink m R W s x).Budget (fun _ => 1) (x.isXof + 2 ^ 32 * x.isCall) := by
  have go := fun a => move_budget hR (serve := fun (y : Pools) _ _ => .ret (a, y, false)) (fun _ _ _ => trivial) (Nat.min_le_right c.S.length 128)
    fun k => Honest W (c.who k)
  cases x with
  | take k => trivial
  | skip k => trivial
  | xof y => exact go [] s (.xof y)
  | drop k => exact go [] s (.drop k)
  | next y => exact go [] s (.next y)
  | hand k a =>
    simp only [Docket.relink]
    split
    · exact go ..
    cases (s.side k).1[num a.nat.tail]? with
    | none => trivial
    | some e =>
      simp only [Option.elim_some]
      split
      · exact budget_map ((hs ..).mono (by simp only [Move.isCall, Move.isXof]; omega)) _
      · trivial
      · split
        · split <;> exact go ..
        · trivial
      · trivial
end Threshold.Moulin.Out.Y
