import Graupel.Keygen.Links.Proof.Effects
import Graupel.Keygen.Links.Proof.ManyTools
import Graupel.Keygen.Links.Statement.Cut
import MoulinUnaided.Proof.Active.EngineCode
import MoulinUnaided.Proof.Played.Walk
/-! # A network with runs of one session reads the streams of this session alone -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Single
open Common Common.Prog Moulin.Engine Apart Classical Finset Function Graupel.Keygen.Links.Effects
open Graupel.Keygen.Links.Many hiding Asks
open Graupel.Keygen.Links (Many.Asks.map Many.Asks.bind)
open Graupel.Keygen.Links.Cut (session)
open MoulinUnaided.Played (Walk Host)

abbrev Asks {Q α : Type} {R : Q → Type} (ok : Q → Prop) (p : Prog Q R α) := Graupel.Keygen.Links.Many.Asks ok p
section
variable {Q α β ι σ : Type} {R : Q → Type} {ok : Q → Prop} {P : α → Prop} {p : Prog Q R α}
theorem only_of (h : Asks ok p) (l : Leaves P p) : Only ok P p := by
  induction p with
  | ret a => exact l
  | draw _ _ ih => exact fun b => ih b (h b) (l b)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem asks_mapM {f : ι → Prog Q R β} (h : ∀ x, Asks ok (f x)) (l : List ι) : Asks ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => trivial
theorem walk_only {h : Host R σ} {s a s'} (w : Walk h p s a s') (o : Only ok P p) : P a ∧ Walk (fun x s r s' => ok x ∧ h x s r s') p s a s' := by
  induction w with
  | ret => exact ⟨o, .ret _ _⟩
  | draw b hb _ ih => exact (ih (o b)).imp_right (.draw b hb)
  | ask r s₁ hx _ ih => exact (ih (o.2 r)).imp_right (.ask r s₁ ⟨o.1, hx⟩)
theorem walk_leaves {h : Host R σ} {s a s'} (w : Walk h p s a s') (l : Leaves P p) : P a := (walk_only w (only_of (asks_all p) l)).1
end

variable {G : Setup} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (n : Name G)
/-- The moves of a relay in the session n, before the pass. -/
def During : Move F Γ ⊕ Small Γ → Prop
  | .inl (.start _ t) => t = n.1 | .inl (.begin _ ns) => ns = n.2 | .inl (.reply ..) | .inl (.G _) => True | _ => False
def Inside : Top F ⊕ Read G → Prop | .inl _ => True | .inr y => (session y.2).1 = n
def Fitting : Op F ⊕ Prim Γ → Prop
  | .inr (.tag _ _ _ d _) | .inr (.test _ _ _ d _ _) => nameOf d = n | .inr (.encrypt m ..) | .inr (.receive m ..) => m = n | _ => True
/-- All runs serve the session n. -/
structure Alone (w : Whole Γ) : Prop where
  tasks : ∀ y ∈ w.1.runs, y.2 = n.1
  ready : ∀ y ∈ w.1.ready, y.2.1 = n.2
  nonces : ∀ c, ∀ ns ∈ w.2.1.nonces c, ns = n.2
  runs : ∀ c : ℕ, ∀ a ∈ w.2.2.1.runs[c]?, a.dg.1 = n.1 ∧ (a.dg.2 = [] → a.wait.bind (·.1) = none) ∧ (a.dg.2 ≠ [] → nameOf a.dg = n)
variable {Φ ρ L s n}

/-! ## Streams -/
theorem inside_code (x : Op F ⊕ Prim Γ) (z : Held Γ) (h : Fitting n x) : Asks (Inside n) (code ρ s x z) := by
  have one (k : Named Γ) (i j y) (e : nameIn y = n) : Asks (fun y => nameIn y.2 = n) (stream k i j y) :=
    Only.ite (fun _ => trivial) fun _ => ⟨e, fun _ => trivial⟩
  have lift {β : Type} (o) {p : Streams Γ β} (e : Asks (fun y => nameIn y.2 = n) p) : Asks (Inside (F := F) n)
      (p.via fun y => (.ask (.inr (o, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)) :=
    e.via fun y e => ⟨by obtain ⟨_, ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩⟩ := y <;> exact e, fun _ => trivial⟩
  rcases x with x | x
  · exact Many.Asks.map ((asks_all _).via fun _ _ => ⟨trivial, fun _ => trivial⟩)
  cases x with
  | toss => exact Many.Asks.map ((asks_all _).serve (fun _ _ _ => by exact fun _ => trivial) _)
  | key => trivial
  | tag | test => exact Many.Asks.map (lift _ (Many.Asks.map (one _ _ _ _ ((nameOf_between ..).trans h))))
  | encrypt => exact Many.Asks.map (lift _ (Many.Asks.map (one _ _ _ _ h)))
  | receive => exact Many.Asks.map (lift _ (Many.Asks.map (asks_mapM (fun _ => by exact Many.Asks.map (one _ _ _ _ h)) _)))
theorem fits (x : Op F ⊕ Prim Γ) (h : Fitting n x) : Asks (Fitting n) (.ask x .ret : Code F Γ _) := ⟨h, fun _ => trivial⟩
theorem fits_tested {d : Digest G} (h : nameOf d = n) (i e x tags) : Asks (Fitting n) (tested (F := F) (Γ := Γ) i e d x tags) :=
  Many.Asks.map (asks_mapM (fun _ => by exact fits (.inr (.test ..)) h) _)
theorem fits_hear {d : Digest G} {e} (h : e ≠ none → nameOf d = n) (i r sum tags) : Asks (Fitting n) (hear (F := F) (Γ := Γ) i d r sum tags e) := by
  rcases e with _ | e
  · trivial
  rw [hear_eq]
  refine (fits_tested (h nofun) ..).bind fun _ => Only.ite (fun _ => Many.Asks.bind (Only.ite (fun _ => fits (.inr (.toss _)) trivial) fun _ => trivial) ?_)
    fun _ => trivial
  rintro (_ | v)
  exacts [trivial, Many.Asks.map (Only.ite (fun _ => fits (.inr (.receive ..)) (h nofun)) fun _ => trivial)]
theorem fits_emit {d : Digest G} (h : nameOf d = n) (i m) : Asks (Fitting n) (emit (F := F) (Γ := Γ) i d m) := by
  obtain ⟨body, _ | e, y⟩ := m
  · trivial
  rw [emit_eq]
  exact Many.Asks.bind (Only.ite (fun _ => Many.Asks.map (fits (.inr (.toss _)) trivial)) fun _ => trivial) fun _ =>
    (asks_mapM (fun _ => by exact fits (.inr (.tag ..)) h) _).bind fun _ =>
      Many.Asks.map (Only.ite (fun _ => asks_mapM (fun _ => by exact fits (.inr (.encrypt ..)) h) _) fun _ => trivial)
variable {w : Whole Γ}
theorem Alone.name (I : Alone n w) {c a ns} (ha : w.2.2.1.runs[c]? = some a) (hn : w.2.1.nonces c = some ns) (r) :
    nameOf (a.dg.1, filled Γ a.party a.dg ns r :: a.dg.2) = n := by
  obtain ⟨t, -, name⟩ := I.runs c a ha
  rcases d : a.dg.2 with _ | ⟨x, l⟩
  · exact Prod.ext t ((filled_nonces d ns r).trans (I.nonces c ns hn))
  · simpa only [nameOf, d, List.getLast?_cons_cons] using name (by simp [d])
/-- The run that passes has taken a reply. -/
def Late (w : Whole Γ) : Move F Γ → Prop | .pass c .. => ∀ a ∈ w.2.2.1.runs[c]?, a.dg.2 ≠ [] | _ => False
theorem inside_wire (I : Alone n w) (x : Move F Γ) (h : During n (.inl x) ∨ Late w x) :
    Asks (Inside n) ((wire L s.W x w.2.1).serve (code ρ s) w.2.2) := by
  have go {β : Type} {p : Code F Γ β} (e : Asks (Fitting n) p) : Asks (Inside n) (p.serve (code ρ s) w.2.2) := e.serve inside_code _
  cases x with
  | base | key => exact h.elim False.elim False.elim
  | G => exact go (Many.Asks.map (fits (.inr (.toss _)) trivial))
  | start j t =>
    refine go (Many.Asks.bind (fits (.inl .look) trivial) fun l => ?_)
    rcases w.2.1.matrices L s.W t with _ | W
    · trivial
    · exact Only.ite (fun _ => Many.Asks.bind (fits (.inl (.start ..)) trivial) fun m => by cases m <;> trivial) fun _ => trivial
  | begin c ns =>
    refine go (Many.Asks.bind (fits (.inl .look) trivial) fun l => ?_)
    rcases l[c]? with _ | ⟨i, d, e⟩
    · trivial
    · exact Only.ite (fun _ => Many.Asks.bind (Many.Asks.map (asks_mapM (fun _ => by
        exact Only.ite (fun _ => Many.Asks.map (fits (.inr (.toss _)) trivial)) fun _ => trivial) _)) fun _ => trivial) fun _ => trivial
  | pass c v tags =>
    rw [wire, look, List.getElem?_map]
    rcases ha : w.2.2.1.runs[c]? with _ | a
    · trivial
    exact go (Only.ite (fun _ => (fits_tested ((I.runs c a ha).2.2 (h.resolve_left id a ha)) ..).bind fun _ =>
      Only.ite (fun _ => Many.Asks.map (fits (.inl (.pass ..)) trivial)) fun _ => trivial) fun _ => trivial)
  | reply c r held sum tags =>
    rw [wire, look, List.getElem?_map]
    rcases ha : w.2.2.1.runs[c]? with _ | a
    · trivial
    rcases hn : w.2.1.nonces c with _ | ns
    · trivial
    refine go (Only.ite (fun _ => (fits_hear (fun e => (I.runs c a ha).2.2 fun d => e ((I.runs c a ha).2.1 d)) ..).bind ?_) fun _ => trivial)
    rintro (_ | ⟨v, y⟩)
    · trivial
    refine Many.Asks.bind (fits (.inl (.step ..)) trivial) ?_
    rintro (_ | m)
    exacts [trivial, (fits_emit (I.name ha hn r) ..).bind fun _ => trivial]
theorem pass_eq (x : Move F Γ) (z : Desk G × Held Γ) : (Named.pass x).serve (Named.carried ρ L s) z =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (wire L s.W x z.1).serve (code ρ s) z.2 := by
  have : (fun (x : Op F ⊕ Prim Γ) z => (Prog.ask (Sum.inl x) .ret : Prog _ (Asked F Γ) _).serve (Named.ground ρ s) z) = code ρ s :=
    funext₂ fun _ _ => serve_call ..
  refine (serve_call ..).trans ?_
  rw [Named.carried, wiring, serve_via, this]
theorem inside_lines (I : Alone n w) (x : Move F Γ) (h : During n (.inl x) ∨ Late w x) :
    Asks (Inside n) (Named.lines Φ ρ L s (.inl x) w) := by
  have p (x) (h : During n (.inl x) ∨ Late w x) {γ : Type} (f : x.Reply → γ) :
      Asks (Inside n) (Prog.serve (Named.carried ρ L s) (f <$> Named.pass (F := F) x) w.2) := by
    rw [serve_map, pass_eq]; exact Many.Asks.map (Many.Asks.map (inside_wire I x h))
  refine Many.Asks.map ?_
  cases x with
  | reply c r held sum tags =>
    rw [Named.padding]
    split
    split_ifs
    · rename_i i t ns x run ready _
      rw [serve_seq]
      refine (only_of (Only.serve (ok := Sum.elim (fun _ => False) fun y => (session y.2).1 = n) (P := fun _ => True) ?_ ?_ _)
        (share_still L Φ ..)).bind ?_
      · refine Many.Asks.map (asks_mapM (fun _ => Many.Asks.map (Only.ite (fun _ => by trivial) fun _ => ?_)) _)
        refine ⟨?_, fun _ => trivial⟩
        exact Prod.ext (I.tasks _ (List.mem_of_getElem? run)) (I.ready (c, ns, x) (by obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 ready; simp [e]))
      · rintro (_ | y) z e
        exacts [e.elim, ⟨e, fun _ => trivial⟩]
      · rintro ⟨y, _⟩ rfl
        exact p (.reply c r (cells y) sum tags) (.inl trivial) _
    all_goals exact p _ h _
  | _ => exact p _ h _

/-! ## Runs -/
theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem book_lines (I : Alone n w) (x : Move F Γ) (h : During n (.inl x)) :
    Leaves (fun r => (∀ y ∈ r.2.1.runs, y.2 = n.1) ∧ ∀ y ∈ r.2.1.ready, y.2.1 = n.2) (Named.lines Φ ρ L s (.inl x) w) := by
  refine leaves_map (leaves_serve (P := fun r : _ × Book Γ => (∀ y ∈ r.2.runs, y.2 = n.1) ∧ ∀ y ∈ r.2.ready, y.2.1 = n.2) ?_ _ _)
  have same {γ : Type} (p : Named.Padding F Γ γ) := leaves_map (f := (·, w.1)) (leaves_all p fun _ => And.intro I.tasks I.ready)
    (P' := fun r => (∀ y ∈ r.2.runs, y.2 = n.1) ∧ ∀ y ∈ r.2.ready, y.2.1 = n.2)
  cases x with
  | start j t =>
    refine leaves_map (leaves_all _ ?_)
    rintro (_ | _)
    exacts [⟨I.tasks, I.ready⟩, ⟨List.forall_mem_append.2 ⟨I.tasks, List.forall_mem_singleton.2 h⟩, I.ready⟩]
  | begin c ns =>
    refine leaves_map (leaves_all _ ?_)
    rintro (_ | _)
    exacts [⟨I.tasks, I.ready⟩, ⟨I.tasks, List.forall_mem_cons.2 ⟨h, I.ready⟩⟩]
  | reply c r held sum tags =>
    rw [Named.padding]
    split
    split_ifs
    · exact leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => leaves_map (leaves_all _ fun _ =>
        ⟨I.tasks, fun y m => I.ready y (List.mem_of_mem_filter m)⟩)
    all_goals exact same _
  | G => exact same _
  | _ => exact h.elim
theorem start_lines (hρ : ρ.Ok) (j t) : Leaves (fun r => ∀ a, r.2.2.2.1.runs = w.2.2.1.runs ++ [a] → Waits 0 a)
    (Named.lines (F := F) Φ ρ L s (.inl (.start j t)) w) := by
  have no (a) : w.2.2.1.runs ≠ w.2.2.1.runs ++ [a] := by simp
  refine leaves_map ?_
  rw [Named.padding, serve_map, pass_eq, wire, look]
  refine leaves_map (leaves_map ?_)
  rcases w.2.1.matrices L s.W t with _ | W
  · exact fun a e => (no a e).elim
  dsimp only
  split_ifs
  swap; · exact fun a e => (no a e).elim
  rw [serve_seq]
  refine leaves_bind (leaves_op (leaves_start hρ j t W _)) ?_
  rintro ⟨_ | m, z'⟩ ⟨⟨e, h⟩ | ⟨e, a, h, q⟩, k⟩ <;> cases e
  exacts [fun a e => (no a (h.symm.trans e)).elim, fun b e => by cases List.append_cancel_left (h.symm.trans e); exact q.2.2.2]
theorem Alone.same (I : Alone n w) {w' : Whole Γ} (b : (∀ y ∈ w'.1.runs, y.2 = n.1) ∧ ∀ y ∈ w'.1.ready, y.2.1 = n.2) (e : sight w'.2 = sight w.2) :
    Alone n w' := by
  simp only [sight, Prod.mk.injEq] at e
  exact ⟨b.1, b.2, e.2.1 ▸ I.nonces, e.2.2 ▸ I.runs⟩
theorem alone_lines (hρ : ρ.Ok) (I : Alone n w) (x : Move F Γ) (h : During n (.inl x)) :
    Leaves (fun r => Alone n r.2) (Named.lines Φ ρ L s (.inl x) w) := by
  have both := leaves_and (book_lines (Φ := Φ) (ρ := ρ) (L := L) (s := s) I x h) (lines_effect L Φ x w)
  cases x with
  | G => exact leaves_mono both fun _ q => I.same q.1 q.2
  | start j t =>
    refine leaves_mono (leaves_and both (start_lines hρ j t)) ?_
    rintro ⟨_, w'⟩ ⟨⟨b, ⟨-, e⟩ | ⟨-, a, e, -, d, -⟩⟩, mute⟩
    · exact I.same b e
    simp only [sight, Prod.mk.injEq] at e
    refine ⟨b.1, b.2, e.2.1 ▸ I.nonces, fun c y o => ?_⟩
    rw [e.2.2] at o
    rcases lt_or_ge c w.2.2.1.runs.length with l | l
    · exact I.runs c y ((List.getElem?_append_left l).symm.trans o)
    rw [Option.mem_def, List.getElem?_append_right l, List.getElem?_singleton] at o
    split_ifs at o; cases o
    refine ⟨d ▸ h, fun _ => ?_, fun q => absurd (by rw [d]) q⟩
    rcases q : a.wait with _ | ⟨x, f⟩
    exacts [rfl, (mute a e.2.2 x f q).2.1 rfl]
  | begin c ns =>
    refine leaves_mono both ?_
    rintro ⟨_, w'⟩ ⟨b, ⟨-, e⟩ | ⟨-, -, e⟩⟩
    · exact I.same b e
    simp only [sight, Prod.mk.injEq] at e
    refine ⟨b.1, b.2, fun k y o => ?_, e.2.2 ▸ I.runs⟩
    rw [e.2.1, update_apply] at o; split_ifs at o
    exacts [(Option.some.inj o).symm.trans h, I.nonces k y o]
  | reply c r held sum tags =>
    refine leaves_mono both ?_
    rintro ⟨_, w'⟩ ⟨b, ⟨-, e⟩ | ⟨a, ha, ns, hn, -, a', e, -, d, -⟩⟩
    · exact I.same b e
    simp only [sight, Prod.mk.injEq] at e
    refine ⟨b.1, b.2, e.2.1 ▸ I.nonces, fun k y o => ?_⟩
    rw [e.2.2] at o
    by_cases u : c = k
    swap; · exact I.runs k y ((List.getElem?_set_ne u).symm.trans o)
    subst u
    cases (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1).symm.trans o
    rw [d]
    exact ⟨(I.runs c a ha).1, nofun, fun _ => I.name ha hn r⟩
  | _ => exact h.elim
end MoulinUnaided.EngineWire.Single
