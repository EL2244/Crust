import LargeTables.Proof.Join.Mid.Defs
import LargeTables.Proof.Join.Keeps.Lands

/-! # From steps of the engine to turns, for a value that is filled in -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares)

section Only
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type} {S : Q → Prop} {S' : Q' → Prop}
/-- All calls lie in S. -/
def Only (S : Q → Prop) : Prog Q R α → Prop | .ret _ => True | .draw _ k => ∀ b, Only S (k b) | .ask x k => S x ∧ ∀ r, Only S (k r)
theorem only_pure (a : α) : Only S (pure a : Prog Q R α) := trivial
theorem Only.bind {x : Prog Q R α} {f : α → Prog Q R β} (h : Only S x) (h' : ∀ a, Only S (f a)) : Only S (x >>= f) := by
  induction x with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {x : Prog Q R α} (h : Only S x) (f : α → β) : Only S (f <$> x) := by rw [map_eq_pure_bind]; exact h.bind fun _ => trivial
theorem only_sample (l : PMF α) : Only S (sample l : Prog Q R α) := fun _ => trivial
theorem only_call {z : Q} (h : S z) : Only S (call z : Prog Q R (R z)) := ⟨h, fun _ => trivial⟩
theorem only_true (x : Prog Q R α) : Only (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem Only.via {x : Prog Q R α} (h : Only S x) {k : (z : Q) → Prog Q' R' (R z)} (hk : ∀ z, S z → Only S' (k z)) : Only S' (x.via k) := by
  induction x with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact (hk z h.1).bind fun r => ih r (h.2 r)
theorem Only.serve {x : Prog Q R α} (h : Only S x) {k : (z : Q) → σ → Prog Q' R' (R z × σ)} (hk : ∀ z s, S z → Only S' (k z s)) (s : σ) :
    Only S' (x.serve k s) := by
  induction x generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b) s
  | ask z f ih => exact (hk z s h.1).bind fun r => ih r.1 (h.2 r.1) r.2
theorem only_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only S (f i)) : Only S (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_mapM {f : α → Prog Q R β} (l : List α) (h : ∀ a, Only S (f a)) : Only S (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem only_forM {f : α → Prog Q R Unit} (l : List α) (h : ∀ a, Only S (f a)) : Only S (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun _ => ih
theorem only_ite {c : Prop} [Decidable c] {x y : Prog Q R α} (h : Only S x) (h' : Only S y) : Only S (if c then x else y) := by split_ifs <;> assumption

/-- One step from a filled state is the late step followed by the filling. -/
def Fills (l : PMF ι) (fill : ι → τ → σ) (x : σ → Prog Q R (α × σ)) (x' : τ → Prog Q R (α × τ)) (u : τ) : Prop :=
  (sample l >>= fun c => x (fill c u)).Same (x' u >>= fun r => sample l >>= fun c => pure (r.1, fill c r.2))
theorem fills_of_eq {l : PMF ι} {fill : ι → τ → σ} {x : σ → Prog Q R (α × σ)} {x' : τ → Prog Q R (α × τ)} {u : τ}
    (h : ∀ c, (x (fill c u)).Same ((fun r => (r.1, fill c r.2)) <$> x' u)) : Fills l fill x x' u := by
  refine (Prog.Same.right _ h).trans ?_
  simp only [map_eq_pure_bind]
  exact Prog.Same.sample_comm l (x' u) fun c r => pure (r.1, fill c r.2)
theorem serve_fill_on {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} {l : PMF ι} {fill : ι → τ → σ}
    (step : ∀ x u, S x → Fills l fill (k x) (k' x) u) {D : Prog Q R α} (hD : Only S D) (u : τ) : Fills l fill (D.serve k) (D.serve k') u := by
  induction D generalizing u with
  | ret a => exact .refl _
  | draw m f ih =>
    exact (Prog.Same.sample_swap l m fun c b => (f b).serve k (fill c u)).trans (Prog.Same.right (sample m) fun b => ih b (hD b) u)
  | ask x f ih =>
    have e : (sample l >>= fun c => (Prog.ask x f).serve k (fill c u)) =
        (sample l >>= fun c => k x (fill c u)) >>= fun r => (f r.1).serve k r.2 := by rw [bind_assoc]; rfl
    have e' : (Prog.ask x f).serve k' u = k' x u >>= fun r => (f r.1).serve k' r.2 := rfl
    rw [Fills, e, e', bind_assoc (k' x u)]
    refine ((step x u hD.1).left _).trans ?_
    rw [bind_assoc]
    refine Prog.Same.right _ fun r => ?_
    simp only [bind_assoc, pure_bind]; exact ih r.1 (hD.2 r.1) r.2
/-- The first call is a step at u, and the rest lies in S. -/
theorem serve_fill_ask {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} {l : PMF ι} {fill : ι → τ → σ}
    (step : ∀ x u, S x → Fills l fill (k x) (k' x) u) {x : Q} {f : R x → Prog Q R α} (hf : ∀ r, Only S (f r)) {u : τ} (h : Fills l fill (k x) (k' x) u) :
    Fills l fill ((Prog.ask x f).serve k) ((Prog.ask x f).serve k') u := by
  have e : (sample l >>= fun c => (Prog.ask x f).serve k (fill c u)) =
      (sample l >>= fun c => k x (fill c u)) >>= fun r => (f r.1).serve k r.2 := by rw [bind_assoc]; rfl
  have e' : (Prog.ask x f).serve k' u = k' x u >>= fun r => (f r.1).serve k' r.2 := rfl
  rw [Fills, e, e', bind_assoc (k' x u)]
  refine (h.left _).trans ?_
  rw [bind_assoc]
  refine Prog.Same.right _ fun r => ?_
  simp only [bind_assoc, pure_bind]; exact serve_fill_on step (hf r.1) r.2
end Only

variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) {α σ τ ι : Type}
/-- The calls of the engine that store, draw or start. -/
def Plain : F.setting.Both → Prop | .inl (.result ..) | .inr _ => False | _ => True
def PlainCall : ((F.setting.Both ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings → Prop | .inl (.inl (.inl z)) => Plain z | _ => True
/-- The turns of the game over a host of the engine. -/
def hostBy (dealt : Option KeyOnly.Key) (M : Mat) (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (x : Move' F) (s : F.Home × σ) : O F (x.Ans × F.Home × σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> served (turn C C' N F.runPorts dealt M (fun _ => masks) (fourthList · M) ν x s.1) e onWire s.2

theorem only_look (z : F.Table) : Only PlainCall (look (F := F) (A := Both.Ans F.setting) z) := only_call trivial
theorem only_wire (z : Wire.Table F.rings) : Only (PlainCall (F := F)) (Wire.look (Y := Two (Two (Both.Ans F.setting) fun _ => Out) Table.Val) z) := only_call trivial
theorem only_port {x : Prog F.setting.Both (Both.Ans _) α} (h : Only Plain x) : Only PlainCall (port (F := F) x) := h.via fun _ hz => only_call hz
theorem only_list (s : F.Home) (j l o₁ o₂ y) : Only PlainCall (Home.list (A := Both.Ans F.setting) C s j l o₁ o₂ y) := by
  unfold Home.list
  repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
theorem only_send (m : Wire.Mine F.rings) (j chals A y l) :
    Only (PlainCall (F := F)) (m.send (Y := Two (Two (Both.Ans F.setting) fun _ => Out) Table.Val) C j chals A y l) := by
  cases l <;> simp only [Wire.Mine.send, Wire.keyed, Wire.Mine.shut, Wire.bodies, Wire.macs, Wire.chain] <;>
  repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
theorem only_booked (W : Wire.Desk F.rings) (x) : Only PlainCall (W.booked C N (hashed (F := F) (A := Both.Ans F.setting)) x) := by
  refine ((only_true _).serve (fun z T _ => ?_) _).map _
  rcases z with z | z
  · exact (only_call (S := PlainCall) (z := .inl (.inl (.inr z))) trivial).map _
  · cases z <;> first | exact only_pure _ | exact only_sample _
theorem only_move (W : Wire.Desk F.rings) (x : Wire.Move F.rings) :
    Only PlainCall (W.move C N (hashed (F := F) (A := Both.Ans F.setting)) ν x) := by
  cases x with
  | release j n D c π =>
    simp only [Wire.Desk.move]
    cases W.book.next j n D c <;> simp only [Option.elim, Wire.Proof.holds] <;>
    repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
  | «show» j n i k =>
    simp only [Wire.Desk.move]
    cases W.shown j n i <;> simp only [Option.elim] <;>
    repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
  | late x =>
    cases x with
    | number j n κ =>
      refine (only_booked ..).bind fun r => ?_
      obtain ⟨_ | o, W⟩ := r
      exacts [only_pure _, (only_send ..).map _]
    | _ => simp only [Wire.Desk.move]; repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
  | _ => simp only [Wire.Desk.move]; repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only

theorem host_fills (dealt : Option KeyOnly.Key) (M : Mat) {e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)}
    {e' : (z : F.setting.Both) → τ → O F (Both.Ans _ z × τ)} {l : PMF ι} {fill : ι → τ → σ} (plain : ∀ z u, Plain z → Fills l fill (e z) (e' z) u)
    (x : Move' F) (u : F.Home × τ) (here : ∀ z, Fills l fill (e z) (e' z) u.2) :
    Fills l (fun c (u : F.Home × τ) => (u.1, fill c u.2)) (hostBy C C' N ν dealt M e x) (hostBy C C' N ν dealt M e' x) u := by
  suffices h : Fills l fill (served (turn C C' N F.runPorts dealt M (fun _ => masks) (fourthList · M) ν x u.1) e onWire)
      (served (turn C C' N F.runPorts dealt M (fun _ => masks) (fourthList · M) ν x u.1) e' onWire) u.2 by
    have := h.map fun r => (r.1.1, r.1.2, r.2)
    simpa only [Fills, hostBy, map_bind, bind_map_left, map_pure] using this
  have step : ∀ (z : ((F.setting.Both ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings) (u : τ), PlainCall z → Fills l fill
      ((fun | .inl (.inl (.inl z)), s => e z s | .inl (.inl (.inr z)), s => (·, s) <$> onHash z | .inl (.inr z), s => (·, s) <$> onKeys z
            | .inr z, s => (·, s) <$> onWire z : (z : _) → σ → O F (Two (Two (Two (Both.Ans F.setting) fun _ => Out) Table.Val) Wire.Table.Val z × σ)) z)
      ((fun | .inl (.inl (.inl z)), s => e' z s | .inl (.inl (.inr z)), s => (·, s) <$> onHash z | .inl (.inr z), s => (·, s) <$> onKeys z
            | .inr z, s => (·, s) <$> onWire z : (z : _) → τ → O F (Two (Two (Two (Both.Ans F.setting) fun _ => Out) Table.Val) Wire.Table.Val z × τ)) z) u := by
    rintro (((z | z) | z) | z) u h
    · exact plain z u h
    all_goals exact fills_of_eq fun c => .of_eq (by simp only [Functor.map_map])
  have by' {D : F.Code F.setting.Both (Both.Ans _) (x.Ans × F.Home)} (h : Only PlainCall D) : Fills l fill (served D e onWire) (served D e' onWire) u.2 :=
    serve_fill_on step h u.2
  cases x with
  | engine z =>
    refine serve_fill_ask step (x := .inl (.inl (.inl (.inr z)))) (fun r => ?_) (here _)
    exact trivial
  | collect j n =>
    simp only [turn]
    cases u.1.runs j n with
    | none => exact by' (only_pure _)
    | some o =>
      refine serve_fill_ask step (x := .inl (.inl (.inl (.inl (.result j n))))) (fun r => ?_) (here _)
      simp only [Prog.bind, Prog.via]
      repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_move .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
  | move y => refine by' ?_; cases y with
    | late y => cases y <;> simp only [turn] <;> repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_move .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
    | _ => simp only [turn]; repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_move .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
  | _ => refine by' ?_; simp only [turn, runPorts]
         repeat' first | (with_reducible first | exact only_pure _ | exact only_look _ | exact only_wire _ | exact only_sample _ | exact only_list .. | exact only_send .. | exact only_booked .. | exact only_move .. | exact only_port (only_call trivial) | refine Only.map ?_ _ | refine only_each fun _ => ?_ | refine only_mapM _ fun _ => ?_ | refine only_forM _ fun _ => ?_ | refine Only.bind ?_ fun _ => ?_) | split | dsimp only
         all_goals exact only_port (only_call trivial)

/-- Whole runs, where the invariant holds on draws in the support. -/
theorem serve_fill_lands {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    {l : PMF ι} {fill : ι → τ → σ} (Inv : τ → Prop) (keeps : ∀ x u, Inv u → Lands (fun r => Inv r.2) (k' x u))
    (step : ∀ x u, Inv u → Fills l fill (k x) (k' x) u) (D : Prog Q R α) (u : τ) (hu : Inv u) : Fills l fill (D.serve k) (D.serve k') u := by
  induction D generalizing u with
  | ret a => exact .refl _
  | draw m f ih =>
    exact (Prog.Same.sample_swap l m fun c b => (f b).serve k (fill c u)).trans (Prog.Same.right (sample m) fun b => ih b u hu)
  | ask x f ih =>
    have e : (sample l >>= fun c => (Prog.ask x f).serve k (fill c u)) =
        (sample l >>= fun c => k x (fill c u)) >>= fun r => (f r.1).serve k r.2 := by rw [bind_assoc]; rfl
    have e' : (Prog.ask x f).serve k' u = k' x u >>= fun r => (f r.1).serve k' r.2 := rfl
    rw [Fills, e, e', bind_assoc (k' x u)]
    refine ((step x u hu).left _).trans ?_
    rw [bind_assoc]
    intro σ g s
    rw [lawWith_seq, lawWith_seq]
    refine bind_congr_support _ fun r hr => ?_
    have := ih r.1.1 r.1.2 ((keeps x u hu).mem g s r hr) σ g r.2
    simpa only [bind_assoc, pure_bind] using this
theorem whole_fills {dealt : Option KeyOnly.Key} {M : Mat} {e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)}
    {e' : (z : F.setting.Both) → τ → O F (Both.Ans _ z × τ)} {l : PMF ι} {fill : ι → τ → σ} (Inv : F.Home × τ → Prop)
    (keeps : ∀ x u, Inv u → Lands (fun r => Inv r.2) (hostBy C C' N ν dealt M e' x u)) (plain : ∀ z u, Plain z → Fills l fill (e z) (e' z) u)
    (here : ∀ u, Inv u → ∀ z, Fills l fill (e z) (e' z) u.2) (P : Acts F α) (u : F.Home × τ) (hu : Inv u) :
    Fills l (fun c (u : F.Home × τ) => (u.1, fill c u.2)) (whole P (hostBy C C' N ν dealt M e)) (whole P (hostBy C C' N ν dealt M e')) u :=
  serve_fill_lands Inv (fun | .inl _, _, h => Lands.map (Lands.all _ fun _ => h) | .inr x, u, h => keeps x u h)
    (fun | .inl _, _, _ => fills_of_eq fun _ => .of_eq (by simp only [Functor.map_map])
         | .inr x, u, h => host_fills C C' N ν dealt M plain x u (here u h)) P u hu

end LargeTables.Run.Over
