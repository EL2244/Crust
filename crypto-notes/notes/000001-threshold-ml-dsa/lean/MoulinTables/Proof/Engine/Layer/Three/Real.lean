import MoulinTables.Proof.Engine.Layer.Three.Low

/-! # The game on keys is the program over the cells under hidden keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame Layers
open MoulinCores.Run.Swap (lift aside_serve)
open Local (bind_leaves)
namespace Real
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable {α β : Type} (N : ℕ) (key : Key) (W : Env V.Call (Outer.Ans V.O.Ans)) (κ κ' : Keys L)
/-- The keys of the game. -/
def fill (k : L.Rings) : L.Rings := fun j => (k j).map (filled L κ j)
/-- The wants, answered from the cells. -/
def cells : (c : Low L ⊕ (scheme L ν).Want) → Frame.Code F L.Call L.Ans (Two (Low.Ans L) (Scheme.Want.Ans (scheme L ν)) c)
  | .inl c => call c
  | .inr (.inl l) => L.pad l.1 <$> L.ask (.pad (κ (.inr (.inl l.2.1))) l.1 l.2.1)
  | .inr (.inr (⟨.commit a, j⟩, u)) => sample (unif L.Fresh) >>= fun x => L.ask (.seed x j a) >>= fun s => (fun w => (L.noise w u, ())) <$> L.ask (.stream s)
theorem serve_ask (z : L.Ask) (u) : (L.ask z).serve (low L W κ) u = (·, u) <$> call (R := Cells.Ans L) (.inl (.inl z)) := by
  simp only [Layers.ask, port, via_call, serve_call, low_ask]
theorem mid_real (x : Mid L ν α) (u) : (x.serve (lift (low L W κ')) u).via ((scheme L ν).real κ) = (x.via (cells L ν κ)).serve (low L W κ') u := by
  rw [via_serve, serve_via]
  congr 1; funext c u
  rcases c with c | l | ⟨⟨(a | a | a), j⟩, y⟩ <;> first | exact j.elim | skip
  · simp only [MoulinCores.Run.Swap.lift, cells, serve_call, via_via, via_call, Scheme.real]; exact via_self _
  · simp only [MoulinCores.Run.Swap.lift, cells, serve_map, via_map, via_call, Scheme.real, Functor.map_map]
    rw [serve_ask, Functor.map_map]
  · simp only [MoulinCores.Run.Swap.lift, cells, serve_map, serve_seq, serve_sample, serve_ask, via_map, via_call, Scheme.real, Functor.map_map, bind_map_left, map_bind]
    rfl
theorem up_cells (x : Frame.Code F L.Call L.Ans α) : (up L ν x).via (cells L ν κ) = x := by
  simp only [up, via_via, via_call, cells]; exact via_self _
theorem pads_cells (k : L.Rings) (j l) : (padsD L ν (k j) j l).via (cells L ν κ) = L.pads L.ask ((fill L κ k).at j) j l := by
  rw [padsD, via_each, Layers.pads]
  congr 1; funext i
  rcases e : k j with _ | r
  · rw [dif_neg (by simp), up_cells]; simp only [Rings.at, fill, e]; rfl
  · by_cases h : Hid C j i
    · rw [dif_pos ⟨h, rfl⟩, want, via_call]; simp only [Rings.at, fill, e, Option.map_some, Option.getD_some, filled, if_pos h]; rfl
    · rw [dif_neg fun c => h c.1, up_cells]; simp only [Rings.at, fill, e, Option.map_some, Option.getD_some, filled, if_neg h]
theorem send_cells (m : Mine F.R) (k : L.Rings) (j chals A y l) :
    (sendD L ν m (k j) j chals A y l).via (cells L ν κ) = L.send m ((fill L κ k).at j) j chals A y l := by
  simp only [sendD, Layers.send, via_bind, via_pure, pads_cells, up_cells]

theorem send_spent (m : Mine F.R) (k : L.Ring) (j chals A y l) : (L.send m k j chals A y l).Spent (fun c => (hid L c).toNat) 0 := by
  refine Spend.zero (Spend.each (a := 0) fun i => ?_) fun _ => Spend.zero (covers_spent (fun _ => rfl) ..) fun _ => trivial
  cases k i
  exacts [trivial, Spend.map (port_spent (Spend.call le_rfl))]
theorem fill_update (k : L.Rings) (j) (y : L.Ring) : fill L κ (update k j (some fun l => if Hid C j l then none else y l)) =
    update (fill L κ k) j (some (filled L κ j y)) := by
  funext i
  by_cases d : i = j
  · subst d
    simp only [fill, update_self, Option.map_some]
    congr 1; funext l; simp only [filled]; split_ifs <;> rfl
  · simp only [fill, update_of_ne d]
theorem turn_code (x : F.Turn C C' L.Post) (a : L.Allows x) (d : ∀ j, x ≠ .draw j) (s k) : (L.turn N key 0 x (s, fill L κ k)).Spent (fun c => (hid L c).toNat) 0 ∧
    L.turn N key 0 x (s, fill L κ k) = (fun r => (r.1, r.2.1, fill L κ r.2.2)) <$> (turnD L ν N key x (s, k)).via (cells L ν κ) := by
  have plain (hx : Plain x) : ((fun r => (r.1, r.2, fill L κ k)) <$> Frame.turn N L.ports key 0 x s).Spent (fun c => (hid L c).toNat) 0 ∧
      (fun r => (r.1, r.2, fill L κ k)) <$> Frame.turn N L.ports key 0 x s = (fun r => (r.1, r.2.1, fill L κ r.2.2)) <$>
        ((fun r => (r.1, r.2, k)) <$> up L ν (Frame.turn N L.ports key 0 x s)).via (cells L ν κ) :=
    ⟨Spend.map (Prog.Spent.of_calls (turn_hid L N key x hx a s)), by rw [via_map, up_cells, Functor.map_map]⟩
  cases x with
  | fix | read => exact a.elim
  | draw j => exact (d j rfl).elim
  | commit j b =>
    simp only [Layers.turn, turnD]
    by_cases g : s.desk.Waits j b ∧ (b ∈ s.desk.book.committed ∨ s.desk.book.tries < N)
    · rw [if_pos g, if_pos g]
      refine ⟨Spend.zero (Spend.sample _ _) fun _ => Spend.zero (port_spent (Spend.call le_rfl)) fun _ => Spend.zero (port_spent (Spend.call le_rfl)) fun _ =>
        Spend.zero (send_spent ..) fun _ => trivial, ?_⟩
      simp only [via_bind, via_map, send_cells]
      simp only [want, via_call, cells, LawfulMonad.bind_assoc, bind_map_left, map_bind, Functor.map_map, bind_pure_comp]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun w => congrArg _ (send_cells L ν κ _ k j _ _ _ (.commit b)).symm)))
    · rw [if_neg g, if_neg g]; exact ⟨trivial, rfl⟩
  | late y =>
    simp only [Layers.turn, turnD]
    by_cases g : Frame.Late y ∧ s.desk.Admits y
    · rw [if_pos g, if_pos g]
      refine ⟨Spend.zero (booking_spent key (fun _ => rfl) y s) fun r => ?_, ?_⟩
      · split
        exacts [Spend.map (send_spent ..), trivial]
      · rw [via_bind, up_cells, map_bind]
        refine congrArg (booking N key C C' y s >>= ·) (funext fun r => ?_)
        rcases (s.desk.note (fun _ => {}) r.1.2 y r.1.1).2 with _ | ⟨j, l, c⟩
        · rfl
        · simp only [via_map, send_cells, Functor.map_map]
    · rw [if_neg g, if_neg g]; exact ⟨trivial, rfl⟩
  | _ => exact plain trivial
theorem turn_eq (x : F.Turn C C' L.Post) (a : L.Allows x) (s k u) : (L.turn N key 0 x (s, fill L κ k)).serve (low L W κ) u =
    (fun r => ((r.1.1, r.1.2.1, fill L κ r.1.2.2), r.2)) <$> ((turnD L ν N key x (s, k)).via (cells L ν κ)).serve (low L W κ') u := by
  by_cases d : ∀ j, x ≠ .draw j
  · have := turn_code L ν N key κ x a d s k
    rw [serve_plain L W κ κ' (Spend.calls this.1), this.2, serve_map]
  obtain ⟨j, rfl⟩ : ∃ j, x = .draw j := by simpa using d
  simp only [Layers.turn, turnD, via_bind, up_cells, serve_seq, map_bind]
  rw [serve_plain L W κ κ' (turn_hid L N key (.draw j) trivial a s)]
  refine bind_leaves (draw_leaves L W κ' N key j s u) fun r hr => ?_
  have n : fill L κ k j = none ↔ k j = none := Option.map_eq_none_iff
  by_cases c : Option.isSome r.1.1 ∧ k j = none
  · rw [if_pos ⟨c.1, n.2 c.2⟩, if_pos c, via_map, up_cells, serve_map, Functor.map_map, serve_seq]
    have := reading_eq L W κ κ' j r.2 (by rw [hr, if_pos c.1]; exact Set.mem_insert ..)
    rw [reading] at this
    rw [this, bind_map_left, map_eq_pure_bind]
    simp only [serve_pure, fill_update, reading]
  · rw [if_neg fun b => c ⟨b.1, n.1 b.2⟩, if_neg c]; rfl

/-- The moves of the game. -/
def hostL : (x : Move L) → F.Home × L.Rings → Frame.Code F L.Call L.Ans (Move.Ans L x × F.Home × L.Rings)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => L.turn N key 0 x.1 s
def refill (v : (F.Home × L.Rings) × Set p.Party × W.σ) : (F.Home × L.Rings) × Set p.Party × W.σ := ((v.1.1, fill L κ v.1.2), v.2)
theorem step_eq (x : Move L) (v) : (fun r => (r.1, refill L W κ r.2)) <$> (stepD L ν N key W x v).via ((scheme L ν).real κ) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (hostL L N key x (refill L W κ v).1).serve (low L W κ) (refill L W κ v).2 := by
  obtain ⟨⟨s, k⟩, u⟩ := v
  rw [stepD, via_map, mid_real, Functor.map_map]
  rcases x with z | x
  · simp only [hostL, hostD, refill, via_map, up_cells, serve_map, Functor.map_map, hashed, serve_call, low_hash]
  · simp only [hostL, hostD, refill]
    rw [turn_eq L ν N key W κ (Classical.arbitrary _) x.1 x.2 s k u, Functor.map_map]
theorem last_low (m B u) : (last key m B : Frame.Code F L.Call L.Ans _).serve (low L W κ) u = (·, u) <$> (last key m B : Frame.Code F L.Ask Layers.Ask.Ans _) := by
  have e (z u) : (hashed z : Frame.Code F L.Call L.Ans _).serve (low L W κ) u = (·, u) <$> (hashed z : Frame.Code F L.Ask Layers.Ask.Ans _) := by
    simp only [hashed, serve_call, low_hash]
  have c {Q : Type} {A : Q → Type} : (accepts hashed 55 key.pub.pk m.1 m.2 : Frame.Code F Q A _) = (accepts (call : Bytes → Common.P Out) 55 key.pub.pk m.1 m.2).via hashed := by
    simp only [via_accepts', via_call]
  simp only [last, c, serve_seq, MoulinCores.Run.Swap.serve_quiet (g := hashed) (g' := hashed) e, bind_map_left, serve_pure, map_bind, map_pure]
theorem ending_real (m B) : (ending L ν key m B).via ((scheme L ν).real κ) = last (F := F) key m B := by
  simp only [ending, via_via, via_call, Scheme.real]; exact via_self _
theorem play_eq (P : KeyShown → L.Player (Bytes × Sig)) : L.play N P = aside L.law (aside (fun _ => unif Out) (aside Table.law
    (sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
      (P w).serve (hostL L N key) ({ fixed := True }, fun _ => none) >>= fun r => last key r.1 r.2.1.desk.book))) := by
  rw [Layers.play]; congr 4
end Real
open Real
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
/-- **Behind the shield the game is the program over the cells.** -/
theorem real_eq (N : ℕ) (W : Env V.Call (Outer.Ans V.O.Ans)) (κ : Keys L) (P : KeyShown → L.Player (Bytes × Sig)) :
    W.law (shielded V L.label (p.preparers \ C) κ (L.play N P)) True =
      lazy (scheme L ν).ν ((whole L ν N W P).via ((scheme L ν).real κ)) (fun _ => none) True := by
  rw [shielded, play_eq, aside_serve, map_aside, law_aside, whole, via_bind, via_sample, lazy_sample]
  refine congrArg (fun x : PMF Prop => x True) (congrArg W.start.bind (funext fun s => ?_))
  rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  show lazy L.law (Prod.fst <$> Prog.serve (base L W κ) _ (∅, s)) _ = _
  rw [aside_serve, aside_serve, map_aside, map_aside, lazy_aside, lazy_aside]
  refine congrArg (lazy (laws L) · _) ?_
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))
  have := serve_abs (refill L W κ) (h := fun x v => (stepD L ν N key W x v).via ((scheme L ν).real κ))
    (h' := fun x v => (fun r => (r.1.1, r.1.2, r.2)) <$> (hostL L N key x v.1).serve (low L W κ) v.2) (step_eq L ν N key W κ) (P w) (({ fixed := True }, fun _ => none), ∅, s)
  rw [serve_serve_pair, bind_map_left, via_serve]
  refine (congrArg (· >>= _) this.symm).trans ?_
  rw [bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [ending_real]
  exact (congrArg (Prod.fst <$> ·) (last_low L key W κ ..)).trans ((Functor.map_map ..).trans (id_map' _))

end MoulinTables.Run.Keyed
