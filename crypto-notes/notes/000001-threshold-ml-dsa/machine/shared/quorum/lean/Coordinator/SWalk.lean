import Coordinator.SDef
/-! Each branch of the play is a script of a phase and a script of a dispute. -/
namespace Threshold.Moulin.Out.S
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang Orc
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R J : Coordinator} {ask : Lang.Proc}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {RepJ : Option (Case × DisputeCoord) → Store → Prop} {W : Num → Com}
  {hW : ∀ d, (W d).Fit} {O : Oracle} {c : Docket × Octets} {w : World Store} {t : RWorld K} {b : BK} {L u : Lim}
variable {τ τ' : Type} {n : Nat} {hon : Nat → Prop} {sv : τ → Nat → Bytes → Orc (Bytes × τ × Bool)} {sv' : τ' → Nat → Bytes → Orc (Bytes × τ' × Bool)}

theorem run_total (s : Stage τ) (p a b c d) : ∃ r, Gives O (s.run p a b c d) r := ⟨_, (events_gives ..).map _⟩
theorem rings_total (h : Octets) : ∀ (l : List Nat) (s : Stage τ), ∃ r, Gives O (l.foldlM (ringS R h) s) r
  | [], _ => ⟨_, rfl⟩
  | k :: l, s =>
    let ⟨_, a⟩ := run_total (O := O) s R.call [k, h.nat.getD (k + 1) 0] [] [] []
    let ⟨r, g⟩ := rings_total h l _
    ⟨r, Gives.bind (T := ringS R h s k) (a.map _) g⟩
/-- A move commutes with a map of the side. -/
theorem move_lift (f : τ → τ') (hs : ∀ x k a, ∃ r, Gives O (sv x k a) r ∧ Gives O (sv' (f x) k a) (r.1, f r.2.1, r.2.2)) (s : Stage τ) (m : Move) :
    ∃ r a, Gives O (move R sv n hon s m) r ∧ Gives O (move R sv' n hon (Y.swap s (f s.side)) m) (a, Y.swap r.2 (f r.2.side)) := by
  have hand : ∀ (s : Stage τ) a b, ∃ r, Gives O ((s.run R.take a b).map (·.2)) r := fun s a b => let ⟨_, g⟩ := run_total (O := O) s R.take a b [] []; ⟨_, g.map _⟩
  have other : (∀ k, m ≠ .take k) → (∃ r, Gives O (move R sv n hon s m) r) →
      ∃ r a, Gives O (move R sv n hon s m) r ∧ Gives O (move R sv' n hon (Y.swap s (f s.side)) m) (a, Y.swap r.2 (f r.2.side)) := fun hm ⟨r, g⟩ =>
    let ⟨e, a, g'⟩ := Y.move_swap (sv' := sv') hm g (f s.side); ⟨r, a, g, e ▸ g'⟩
  cases m with
  | xof p => exact other nofun ⟨_, rfl⟩
  | drop k => exact other nofun ⟨_, rfl⟩
  | hand k a =>
    refine other nofun ?_
    simp only [move]
    split
    · exact let ⟨_, g⟩ := hand ..; ⟨_, g.map _⟩
    · exact ⟨_, rfl⟩
  | skip k =>
    refine other nofun ?_
    simp only [move]
    split
    · exact let ⟨_, g⟩ := hand ..; ⟨_, g.map _⟩
    · exact ⟨_, rfl⟩
  | next h =>
    obtain ⟨z, a⟩ := run_total (O := O) s R.next [h.nat.headD 0] [] [] []
    obtain ⟨r, g⟩ := rings_total (O := O) (R := R) h (List.range n) _
    exact other nofun ⟨_, Gives.map (a.bind g) _⟩
  | take k =>
    cases e : (s.queue k).head? with
    | none =>
      simp only [move, show ((Y.swap s (f s.side)).queue k).head? = none from e, e]
      exact ⟨_, _, rfl, rfl⟩
    | some u =>
      simp only [move, show ((Y.swap s (f s.side)).queue k).head? = some u from e, e]
      split
      · obtain ⟨r, g1, g2⟩ := hs s.side k u
        obtain ⟨y, g3⟩ := hand _ r.1 [k % 256]
        obtain ⟨e1, g4⟩ := Y.hand_swap g3 (f r.2.1)
        exact ⟨_, _, (g1.bind g3).map _, by rw [show y.side = r.2.1 from e1]; exact (g2.bind g4).map _⟩
      · exact ⟨_, _, rfl, rfl⟩
theorem serve_total (c : Docket) (x k a) : ∃ r, Gives O (c.serve (fun _ => codeMachine code) x k a) r := by
  unfold Docket.serve
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, (events_gives ..).map _⟩
theorem hear_total (p a) : ∃ r, Gives O (hearAt code W w p a) r := by
  unfold hearAt answerOn
  split
  · exact ⟨_, (events_gives ..).map _⟩
  · exact ⟨_, rfl⟩
variable (code R J ask W O c w) in
def Inv (s₀ : Stage PartySlots) (s : Stage Suit) : Prop := ∃ l t, (∀ v, Gives O ((Y.script v l).via (move R (c.1.serve fun _ => codeMachine code)
    (min c.1.S.length 128) fun k => Honest W (c.1.who k)) s₀) (v, t)) ∧ (s = Y.swap t (t.side, none) ∨
  ∃ (a : Octets) (z : Bytes × Stage PartySlots), let p := plaintOf c a.nat z.1
    Gives O (t.run ask [F.pi (a.nat, t), F.pj (a.nat, t), F.pk (a.nat, t)] []) z ∧ s.side.2 = some (a.nat, z.1, t.phaseCoord) ∧
    (IsBytes z.1 → z.2.flag = w.flag → ∃ l' r, Gives O ((startJ W p w).run J.open p.inp.nat c.2.nat) r ∧
      Gives O ((Y.script [] l').via (sit (fun _ => codeMachine code) J W w c.1.d Lang.Proc.events) r.2) ([], Y.swap s ())))
theorem sue_inv {s₀ s} (h : Inv code R J ask W O c w s₀ s) (x : Move) :
    ∃ r, Gives O (sue R J ask W c w (fun _ => codeMachine code) Lang.Proc.events s x) r ∧ Inv code R J ask W O c w s₀ r.2 := by
  obtain ⟨l, t, g, rfl | ⟨a, z, g1, e, g2⟩⟩ := h
  · obtain ⟨r, y, k1, k2⟩ := move_lift (O := O) (R := R) (n := min c.1.S.length 128) (hon := fun k => Honest W (c.1.who k))
      (sv := c.1.serve fun _ => codeMachine code) (sv' := fun (z : Suit) k a => (c.1.serve (fun _ => codeMachine code) z.1 k a).map
        fun r => (r.1, (r.2.1, z.2), r.2.2)) (·, none) (fun y k a => let ⟨r, e⟩ := serve_total c.1 y k a; ⟨r, e, e.map _⟩) t x
    have go : Inv code R J ask W O c w s₀ (Y.swap r.2 (r.2.side, none)) := ⟨l ++ [x], r.2, fun v => Y.script_snoc k1 l _ (g v), .inl rfl⟩
    unfold sue
    dsimp only
    rw [if_neg (show ¬ (Y.swap t ((t.side, none) : Suit)).side.2 ≠ none from (· rfl))]
    split
    · next k a =>
      split
      · exact ⟨_, k2, go⟩
      obtain ⟨z, z1⟩ := run_total (O := O) t ask [F.pi (a.nat, t), F.pj (a.nat, t), F.pk (a.nat, t)] [] [] []
      obtain ⟨q, q1⟩ := run_total (O := O) { startJ W (plaintOf c a.nat z.1) w with flag := z.2.flag } J.open (charge c a.nat z.1) c.2.nat [] []
      exact ⟨_, (Y.run_swap z1 _).2.2.bind ((Y.run_swap q1 (t.side, some (a.nat, z.1, t.phaseCoord))).2.2.map _), l, t, g, .inr ⟨a, z, z1, rfl, fun y f =>
        ⟨[], q, by rw [f, ← charge_nat y] at q1; exact q1, rfl⟩⟩⟩
    · exact ⟨_, k2, go⟩
  · obtain ⟨q, y, k1, k2⟩ := move_lift (O := O) (R := J) (n := (W c.1.d).N) (hon := fun k => Honest W (c.1.d, k))
      (sv := serveJ code W (plaintOf c a.nat z.1) w) (sv' := fun (z : Suit) k a => (answerOn (fun _ => codeMachine code) W w (c.1.d, k) a.tail).map
        fun r => (r.1, z, r.2.2 || a.head? ≠ some 13)) (fun _ => s.side)
      (fun y k b => let ⟨_, e⟩ := hear_total (c.1.d, k) b.tail; ⟨_, e.map _, e.map _⟩) (Y.swap s ()) x
    unfold sue
    dsimp only
    rw [if_pos (by rw [e]; nofun)]
    refine ⟨_, k2.map _, l, t, g, .inr ⟨a, z, g1, e, fun u f => ?_⟩⟩
    obtain ⟨l', r, g3, g4⟩ := g2 u f
    exact ⟨l' ++ [x], r, g3, Y.script_snoc (mv := sit (fun _ => codeMachine code) J W w c.1.d Lang.Proc.events) (k1.map _) l' _ g4⟩
theorem cut_always (B : Player Suit) : Always O (Cut code R J ask W O c w) (playS R J ask W c w (fun _ => codeMachine code) Lang.Proc.events B) := by
  obtain ⟨r₀, g⟩ : ∃ r, Gives O (c.1.opening R W w (c.1.partySlots w)) r := run_total ..
  have e : r₀.2.side = c.1.partySlots w := (Y.run_swap g ()).1
  refine Always.bind (Always.of_gives (Y.run_swap g _).2.2 (Always.map ((Always.via (I := Inv code R J ask W O c w r₀.2)
    (fun _ x a => let ⟨_, g, b⟩ := sue_inv a x; Always.of_gives g b) B _ ⟨[], r₀.2, fun _ => rfl, .inl (by rw [e])⟩).mono fun r ⟨l, t, a, b⟩ => ?_)))
  exact ⟨l, t, fun v => g.bind (a v), b.imp_right fun ⟨a, z, g1, g2, g3⟩ => ⟨a, z, g1, g2, fun y f =>
    let ⟨l', _, g4, g5⟩ := g3 y f; ⟨l', g4.bind (g5.map _)⟩⟩⟩
theorem core_cost (hR : Refines code room Rep) (hS : Serves R ask Rep') (hJ : Sits J RepJ) (hW : ∀ d, (W d).Fit) {B : Player Suit} {q n : Nat}
    (h1 : B.Budget Move.isXof q) (h2 : B.Budget Move.isCall n) :
    ((playS R J ask W c w (fun _ => codeMachine code) Lang.Proc.events B).bind (restS code W c w)).Budget (fun _ => 1) (q + 2 ^ 33 * (n + 128)) := by
  have one : ∀ s x, (sue R J ask W c w (fun _ => codeMachine code) Lang.Proc.events s x).Budget (fun _ => 1) (x.isXof + 2 ^ 32 * x.isCall) := fun s x => by
    have go := move_budget (fun p m => hS.cost p (List.mem_cons_of_mem _ (List.mem_append_left [ask] m)))
      (serve := fun (z : Suit) k a => (c.1.serve (fun _ => codeMachine code) z.1 k a).map fun r => (r.1, (r.2.1, z.2), r.2.2))
      (fun _ _ _ => budget_map (serve_budget hR ..) _) (Nat.min_le_right c.1.S.length 128) (fun k => Honest W (c.1.who k)) s x
    unfold sue
    dsimp only
    split
    · exact budget_map (move_budget (fun p m => hJ.cost p (List.mem_cons_of_mem _ m)) (fun _ _ _ => budget_map (hearAt_budget hR.cost_le _ _) _)
        (hW _).2.2.2.1 ..) _
    split
    · split
      · exact go
      · exact ((run_budget (hS.cost _ (by simp)) ..).bind fun _ => budget_map (run_budget (hJ.cost _ List.mem_cons_self) ..) _).mono
          (by simp only [Move.isCall, Move.isXof]; omega)
    · exact go
  exact (((run_budget (hS.cost _ List.mem_cons_self) ..).bind fun _ => budget_map (Prog.Budget.via one (h1.add (h2.scale _)) _) _).bind fun _ =>
    (hearAt_budget hR.cost_le _ _).bind fun _ => (hearAt_budget hR.cost_le _ _).bind fun _ => budget_map (hearAt_budget hR.cost_le _ _) _).mono (by omega)
end Threshold.Moulin.Out.S
