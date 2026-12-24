import Graupel.Keygen.Joins.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Sim.Steps
/-! # The two hosts, their relation, and closed forms for the answers on ideal channels -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Whole.Order (Takes)
open Whole.Joins (Rest noted)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α : Type} (F : After Λ.Hist α) (v : Early)

/-! ## The hosts and the relation -/
abbrev Left := (Bool × Floor Λ F) × Answers × Mid Λ
abbrev Right := (Desk Λ × Bool × Whole.Run × Rest F) × Answers
def left : Hosting (Tamper.Named (Call.Ans Λ F) Names) (Left F) := under (both (ro dist) (Mid.answer N C v)) (upper Λ T N C loads F)
def right : Hosting (Tamper.Named (Call.Ans Λ F) Names) (Right F) := under (ro dist) fun x s =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> (simulated T N C F x s.1).serve ((Whole.Joins.host T N C loads F).ideal N C) s.2
/-- The origin that is kept is the history of a party that has stored. -/
def Origin (a : Party → Seat Λ) (o : Option Λ.Hist) : Prop := ∀ h, o = some h → ∃ i, (a i).round = 32 ∧ (a i).hist = h
def Tie (x : Left F) (y : Right F) : Prop :=
  let ((named, a, f, g), o, m) := x; let (((named', b, t), named'', s, f', org, g'), o') := y
  o' = o ∧ named' = named ∧ named'' = named ∧ f' = f ∧ g' = g ∧ Origin a org ∧ t = m.t.bare ∧
    (named = false → ∀ i, (a i).round = 21) ∧ Faces a b ∧ ∃ log, World.Core T N C v ⟨o, a, m, s, log⟩
/-- One move keeps the relation, or two fingerprints have met. -/
def Keeps (z : Call Λ F ⊕ Names) : Prop := ∀ x y, Tie T N C F v x y →
  Coupled (fun r r' => r.2.2.2.lost ∨ r.1 = r'.1 ∧ Tie T N C F v r.2 r'.2) 1 0 (left T N C loads F v z x) (right T N C loads F z y)
abbrev Played := Bool × Whole.Run × Rest F
def engine : (x : Whole.Joins.Call F ⊕ Names) → Played F → Whole.Code (Tamper.Named (Whole.Joins.Call.Ans F) Names x × Played F) :=
  (Whole.Joins.host T N C loads F).ideal N C
/-- The game on ideal channels over the oracles. -/
def game : Hosting (Tamper.Named (Whole.Joins.Call.Ans F) Names) (Played F × Answers) := under (ro dist) (engine T N C loads F)
variable {T N C loads F v}
theorem Origin.still {a : Party → Seat Λ} {o i} (h : Origin a o) (n : (a i).round ≠ 32) (x : Seat Λ) : Origin (update a i x) o := fun y e =>
  let ⟨j, r, q⟩ := h y e; have : j ≠ i := fun c => n (c ▸ r); ⟨j, by rwa [update_of_ne this], by rwa [update_of_ne this]⟩

/-! ## Closed forms -/
/-- Channel code runs alike on the last store and on the tables of the simulator. -/
theorem running_chan {β : Type} {p : Steps Λ β} (hp : p.Calls isOther 0) (o : Answers) (m : Mid Λ) (u : Played F × Answers) :
    lawWith (game T N C loads F) (running C F p m.t.bare) u =
      (lawWith (lower N C v) p (o, m)).map fun r => ((r.1, r.2.2.t.bare), u) := by
  induction p generalizing m with
  | ret a => exact Eq.symm (PMF.pure_map _ (a, _))
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (hp b) m)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    have hx : isOther x = false := by have := hp.1; cases e : isOther x <;> simp_all
    rcases x with z | x
    · cases hx
    have e : lawWith (game T N C loads F) (Tables.answer C x m.t.bare) u =
        (Mid.answer N C v x m).map fun r => ((r.1, r.2.t.bare), u) := by
      rw [law_bare _ _ x hx]
      cases x <;> cases hx <;> simp only [Mid.answer, Mid.tables_eq, PMF.map_comp] <;> rfl
    refine (lawWith_bind _ _ _).trans ?_
    rw [e, PMF.bind_map]
    show _ = PMF.map _ (PMF.bind (PMF.map _ _) _)
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [hx] using hp.2 r.1) r.2)
theorem engine_move (x : F.Q) (n s f o g) : engine T N C loads F (.inl (.inl x)) (n, s, f, o, g) =
    (fun r => (r.1, n, r.2)) <$> (fun r => (r.1, s, f, o, r.2)) <$> onOracle (F.answer x g) := rfl
theorem engine_reply (i : Party) (x : Reply) (d n s g) : engine T N C loads F (.inl (.inr (.inr (i, x, d)))) (n, s, g) =
    (fun r => (r.1, n, r.2)) <$> if i ∉ honest N C then pure (none, s, g) else
      (fun y => (y.1.bind Sum.getLeft?, y.2, noted T N C F i (s.round i) d y g)) <$> s.step T N C loads i x := rfl
theorem game_oracle (z : Oracle ⊕ Stream) (u : Played F) (o : Answers) : game T N C loads F (.inl (.inr (.inl z))) (u, o) =
    (ro dist z o).map fun r => (r.1, u, r.2) := by
  have : engine T N C loads F (.inl (.inr (.inl z))) u = .ask z fun r => .ret (r, u) := rfl
  rw [game, under, this]; exact (PMF.map_bind ..).trans (by simp only [lawWith, PMF.pure_map]; rfl)
theorem running_oracles {β : Type} (p : Whole.Code β) (t : Tables Λ) (u : Played F) (o : Answers) :
    lawWith (game T N C loads F) (running C F (p.via fun z => .ask (.inl z) .ret) t) (u, o) =
      (lawWith (ro dist) p o).map fun r => ((r.1, t), u, r.2) := by
  induction p generalizing o with
  | ret a => exact Eq.symm (PMF.pure_map _ (a, _))
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b o)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show PMF.bind (game T N C loads F (.inl (.inr (.inl z))) (u, o)) _ = PMF.map _ (PMF.bind _ _)
    rw [game_oracle, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem send_view (s : Whole.Run) (i ι w u) : (s.send T N C i ι w u).2.view i = w := by
  simp only [Run.view, Order.send_round, Order.send_sent, update_self, Option.getD_some]
/-- A reply to an honest party whose oracle answers are in the table. -/
theorem game_reply {i : Party} {x : Reply} {n : Bool} {s : Whole.Run} {d g o w} (hi : i ∈ honest N C)
    (t : Takes o (s.view i) (s.round i) x w) : game T N C loads F (.inl (.inr (.inr (i, x, d)))) ((n, s, g), o) =
      if ¬ s.Passes T N C loads i (s.view i) w (s.round i) then .pure (none, (n, { s with round := update s.round i 0 }, g), o)
      else if s.round i = 31 then .pure (none, (n, { s.note i x with round := update (s.note i x).round i 32 },
        g.1, some (g.2.1.getD d), F.store ⟨inside N ((s.note i x).secrets T N C i w), g.1, g.2.1.getD d⟩ g.2.2), o)
      else (unif Padded).map fun u => let y := (s.note i x).send T N C i (s.round i + 1) w u; (some y.1, (n, y.2,
        if s.round i = 28 then (update g.1 i (some ((s.note i x).secrets T N C i w).share), g.2) else g), o) := by
  obtain ⟨p, e, r⟩ := t.reads
  simp only [game, under, engine_reply, hi, not_true, if_false, lawWith_map, Order.step_some e, lawWith_seq,
    Order.law_of_reads r, PMF.pure_bind, Order.after]
  by_cases a : s.Passes T N C loads i (s.view i) w (s.round i)
  swap
  · simp only [a, not_false_eq_true, if_true, lawWith_pure, PMF.pure_map]; rfl
  by_cases b : s.round i = 31
  · simp only [a, not_true, if_false, if_pos b, lawWith_pure, PMF.pure_map]; rfl
  simp only [a, not_true, if_false, if_neg b, lawWith_map, lawWith_sample, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  simp only [comp, noted, send_view]
  rfl

/-! ## The parts of a step -/
variable (T N C F v) in
/-- Both sides have sent one message, and the relation holds. -/
def Said (W : World Λ) (i : Party) (n : Bool) (g : Rest F)
    (r : (Message × Seat Λ) × Answers × Mid Λ) (r' : (Message × Seat Λ × Tables Λ) × Played F × Answers) : Prop :=
  r.1.1 = r'.1.1 ∧ r'.1.2 = (r.1.2.face, r.2.2.t.bare) ∧ r.2.1 = W.o ∧
    ∃ s log, r'.2 = ((n, s, g), W.o) ∧ World.Core T N C v ⟨W.o, update W.a i r.1.2, r.2.2, s, log⟩
/-- The message of round κ. In round 23 the party has read its masks. -/
def Speaks (κ : ℕ) : Prop := ∀ (Λ : Tools) T N C loads α (F : After Λ.Hist α) v (W : World Λ) i a w m n g, T ≤ N → W.Core T N C v →
  W.Ready T N C v i κ a w → Mid.Drew i κ W.m m → (κ ≠ 23 → m = W.m) →
  Exact (Said T N C F v W i n g) (lawWith (lower N C v) (a.speak T N κ) (W.o, m)) ((unif Padded).bind fun u =>
    lawWith (game T N C loads F) (dress T N C F a.face κ ((W.noted T N C i κ a).send T N C i κ w u).1 W.m.t.bare)
      ((n, ((W.noted T N C i κ a).send T N C i κ w u).2, g), W.o))
/-- The store. -/
def Storing : Prop := ∀ (Λ : Tools) T N C loads α (F : After Λ.Hist α) v (W : World Λ) i r sealed b u, W.Core T N C v → i ∈ honest N C →
  (W.a i).round = 31 → W.Heard N C i (.openings r) → (∀ k : Party, N ≤ k.val → r k = 0) → Faces W.a b →
  let a := (W.a i).after (.openings r) sealed (W.a i).view
  let s := W.s.note i (W.m.t.bare.told T N C b a.face (.openings r))
  Exact (fun y y' => y.1.1 = { tags := y'.1.1 } ∧ y'.1.2 = y.2.2.t.bare ∧ y'.2 = u ∧ y.2.1 = W.o ∧
      y.1.2 = inside N (s.secrets T N C i (W.s.view i)) ∧
      World.Core T N C v ⟨W.o, update W.a i { a with round := 32 }, y.2.2, { s with round := update s.round i 32 }, W.log⟩)
    (lawWith (lower N C v) (a.store T N) (W.o, W.m))
    (lawWith (game T N C loads F) (running C F (a.face.tagsTo N (.stored a.face.group)) W.m.t.bare) u)

/-- Tags on what the party has sent keep the relation, and both sides make the same tags. -/
theorem tags_tied {W : World Λ} (c : W.Core T N C v) (a : Seat Λ) (e : Echoed) (made : W.Made a.me a.hist e) (u : Played F × Answers) :
    Exact (fun r r' => r' = ((r.1, r.2.2.t.bare), u) ∧ r.2.1 = W.o ∧ World.Core T N C v { W with m := r.2.2 })
      (lawWith (lower N C v) (a.tagsTo N e) (W.o, W.m)) (lawWith (game T N C loads F) (running C F (a.tagsTo N e) W.m.t.bare) u) := by
  rw [running_chan (v := v) (p := a.tagsTo N e) (among_calls fun _ => ⟨le_rfl, fun _ => trivial⟩) W.o]
  refine .of_fun fun r hr => ⟨rfl, ?_⟩
  unfold Seat.tagsTo among at hr
  let Inv (s : Answers × Mid Λ) := s.1 = W.o ∧ World.Core T N C v { W with m := s.2 }
  refine (each_post (Le := fun s s' => Inv s → Inv s') (Pre := fun _ _ => True) (Post := fun _ _ _ => True) (fun _ => id)
    (fun a b => b ∘ a) (fun _ _ _ _ _ => id) (fun j s _ r hr => ⟨fun i => ?_, trivial, fun _ _ => id⟩) (fun _ => trivial) r hr).1
    (show Inv (W.o, W.m) from ⟨rfl, c⟩)
  split_ifs at hr
  swap
  · rwa [mem_lawWith_pure.1 hr]
  rw [show s = (s.1, s.2) from rfl, lower_prim, Mid.answer, Mid.tables_eq, Tables.law_tag, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split_ifs at hy
  · rw [(PMF.mem_support_pure_iff ..).1 hy]; exact i
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨i.1, i.2.grow (.refl _) ⟨rfl, (Order.ro_keeps _ hz).1, .refl _, .refl _, .refl _⟩ (fun x hx => ?_) i.2.prints i.2.fine⟩
  by_cases q : x = s.2.t.at a.me j (a.me, j, .tag e a.hist)
  · exact .inr ⟨_, _, _, _, q, made⟩
  · exact .inl (ro_other hz q ▸ hx)
end Graupel.Keygen.Links.Joins
