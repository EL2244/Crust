import Graupel.Reshare.Strong.Proof.Generated.Real
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text
/-! # Graupel across resharing after the ideal key generation, by points: the run with ideal links -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Nothing Game Layer)
open Graupel.Proof.Text (serve_kept map_twice map_then then_map then_assoc lazy_of_fixed)
open Graupel.Out (lazy_side)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Opens Test)
open Graupel.Reshare.AfterKeygen (Twins Longer Seated Pairs Rings playing picking recording family dealing entries entries_sub)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} (F : Prims E L kem.CT) (C : Finset (Seat L)) (test : Test E)
attribute [local irreducible] rings Short dealing
namespace Functions
abbrev Asked (L : Line) (kem : Kem) := Prog (PrfAsk L kem.CT ⊕ (Oracles ⊕ Empty) ⊕ PrfAsk L kem.CT)
  (Two PrfAsk.Ans (Two (Two Oracles.Ans Nothing) PrfAsk.Ans))
/-- Random functions as oracles, or drawn at first use and kept. -/
theorem chance_eq (P : Asked L kem Bool) : (prfs F false).chance (fun _ => aside (laws (laws Oracles.dist fun e => e.elim) (·.2.dist)) P) =
    (lazy Oracles.dist (Prod.fst <$> P.serve functions fun _ => none) (fun _ => none) true).toReal := by
  let e : PrfAsk L kem.CT ⊕ (Oracles ⊕ Empty) ⊕ PrfAsk L kem.CT → Oracles ⊕ PrfAsk L kem.CT ⊕ PrfAsk L kem.CT := fun
    | .inl c => .inr (.inl c) | .inr (.inl (.inl z)) => .inl z | .inr (.inl (.inr e)) => e.elim | .inr (.inr c) => .inr (.inr c)
  let m : ∀ y, Two Oracles.Ans (Two PrfAsk.Ans PrfAsk.Ans) (e y) → Two PrfAsk.Ans (Two (Two Oracles.Ans Nothing) PrfAsk.Ans) y := fun
    | .inl _ => id | .inr (.inl (.inl _)) => id | .inr (.inl (.inr e)) => e.elim | .inr (.inr _) => id
  have served : P.serve functions (fun _ => none) =
      (P.via fun y => m y <$> call (e y)).serve (keeps (laws (·.2.dist) (·.2.dist))) fun _ => none := by
    rw [Common.serve_via]
    refine congrArg (P.serve · _) (funext fun y => funext fun U => ?_)
    rcases y with c | (z | z) | c
    exacts [(bind_pure _).symm, rfl, z.elim, (bind_pure _).symm]
  refine (chance_on ..).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [served, Hop.play, Text.pure_then, serve_kept (r := call) fun _ => rfl, Common.via_self, Text.map_then, bind_pure, lazy_side]
  erw [lazy_side]
  refine Eq.symm (Moment.tables.1 _ _ _ _ _ _ _ e m _ ?_ ?_)
  · rintro (a | (a | a) | a) (b | (b | b) | b) h <;> first | exact a.elim | exact b.elim | (cases h <;> rfl)
  · rintro (a | (a | a) | a) <;> first | exact a.elim | exact PMF.map_id _
variable (win : Win E L kem (Forgery (types L kem.EK)))
/-- The caller of the stores over the stores at level 6, with a last step that reads the goal win. -/
abbrev caller := (playing F C (fun g f p l => (fun ok => decide (ok ∧ Apart (F.naming g) p.trace)) <$> win _ l f p.log) false test).comp
  (picking F C Bool)
abbrev stack := (caller F C test win).comp (toPrf F C 6)
/-- The state of these layers, and their three programs. -/
abbrev Stacked := ((Option Unit × Option Bool × Σ g, Seated F g) × (Seat L → Option Pairs)) × Rings L kem × Vault L kem.CT
def opening : Asked L kem (Given F × Stacked F) := (stack F C test win).first ()
def hosting (x : AfterKeygen.Call F) (s : Stacked F) : Asked L kem (Reply F x × Stacked F) := (stack F C test win).host x s
def closing (f : Forgery (types L kem.EK)) (s : Stacked F) : Asked L kem Bool := (stack F C test win).last f s
theorem host_eq (x s U) : (fun r => (r.1.1, r.1.2, r.2)) <$> (hosting F C test win x s).serve functions U = (linked F C test).answer x (s, U) := by
  obtain ⟨⟨⟨_ | _, _ | _, _⟩, _⟩, _⟩ := s <;> rcases x with ((_ | _ | _ | _) | d) | c <;> rfl
theorem first (U) : (opening F C test win).serve functions U = closed (rings L kem) >>= fun k =>
    (fun y => ((((linked F C test).start k y.1 y.2).1, ((linked F C test).start k y.1 y.2).2.1), U)) <$> (dealing L).via baseOracle := by
  have shut {β γ δ : Type} (p : Closed β) (f : β → γ) (k : γ → Asked L kem δ) : (Common.right (f <$> closed p) >>= k).serve functions U =
      closed p >>= fun a => (k (f a)).serve (functions (L := L) (kem := kem)) U := by
    induction p with
    | ret a => rfl
    | draw q n ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z => exact z.elim
  refine (shut ..).trans (bind_congr fun k => ?_)
  dsimp only [caller, Layer.comp, playing, IdealKeygen.drawn, Tamper.late, Tamper.wider, recording, family]
  generalize dealing L = p
  induction p with
  | ret a => rfl
  | draw q n ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z n ih => exact congrArg (Prog.ask _) (funext ih)
theorem last (g f s U) : fixed g (Prod.fst <$> (closing F C test win f s).serve functions U) true =
    fixed g (closes (linked F C test) win f (s, U)) true := by
  obtain ⟨⟨⟨u, _ | b, n, y, p, l⟩, t⟩, k, v⟩ := s
  · simp only [closes, linked, reduceCtorEq, false_and, if_false, Option.elim]
    exact congrArg (PMF.pure · true) (@decide_eq_false _ (_) id).symm
  have e : Prod.fst <$> (closing F C test win f (((u, some b, ⟨n, y, p, l⟩), t), k, v)).serve functions U =
      (fun ok => sound (if b then decide (ok ∧ Apart (F.naming n) p.trace) else false) v) <$> win _ l f p.log := by
    show Prod.fst <$> Prog.serve functions (Prog.serve ((toPrf F C 6).inner _) (Prog.serve ((picking F C Bool).inner _)
      (_ <$> (((_ <$> win _ l f p.log).via _).via _)) t >>= _) (k, v) >>= _) U = _
    generalize win _ l f p.log = q
    induction q with
    | ret a => rfl
    | draw q n ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z n ih => exact congrArg (Prog.ask _) (funext ih)
  rw [e]
  by_cases ok : b = true ∧ Apart (F.naming n) p.trace ∧ sound true v
  · simp only [closes, linked, ok.1, ok.2.1, ok.2.2, and_self, if_true, Option.elim, and_true]
    refine congrArg (fun f => fixed g (f <$> _) true) (funext fun a => ?_)
    simpa [sound] using fun _ => ok.2.2
  · have no : (fun ok => sound (if b then decide (ok ∧ Apart (F.naming n) p.trace) else false) v) = fun _ => false := funext fun a => by
      by_contra h; cases b <;> simp_all [sound]
    simp only [closes, linked, Option.some.injEq, if_neg ok, Option.elim, no, fixed_map]
    exact (congrArg (· true) (PMF.map_const ..)).trans (le_antisymm ((PMF.pure_apply_of_ne false true nofun).trans_le zero_le)
      ((congrArg (· true) (PMF.pure_map (fun b : Prop => @decide b (propDecidable b)) False)).trans_le (lost _)))
theorem served_play {Q I σ : Type} {R : Q → Type} (f : Asked L kem (I × σ)) (h : (x : Q) → σ → Asked L kem (R x × σ))
    (l : α → σ → Asked L kem Bool) (B : I → Prog Q R α) (U) :
    Prod.fst <$> (f >>= fun y => (B y.1).serve h y.2 >>= fun r => l r.1 r.2).serve functions U = f.serve functions U >>= fun y =>
      (B y.1.1).serve (fun x (u : σ × Memo L kem.CT) => (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve functions u.2) (y.1.2, y.2) >>=
        fun r => Prod.fst <$> (l r.1 r.2.1).serve functions r.2.2 := by
  rw [Text.serve_then, then_map]
  refine bind_congr fun y => ?_
  rw [Text.serve_then, Common.serve_serve_pair, map_then, then_map]
/-- The run with ideal links is the run of the reduction to the PRF at level 6. -/
theorem success_linked (B : Adversary F) :
    (linked F C test).success win B = (prfs F false).chance ((toPrf F C 6).run ((caller F C test win).run B)) := by
  let G := linked F C test
  let P (l : Forgery (types L kem.EK) → G.σ → Prog Oracles Oracles.Ans Bool) := closed (rings L kem) >>= fun k =>
    (dealing L).via baseOracle >>= fun y => (B (G.start k y.1 y.2).1).serve G.answer (G.start k y.1 y.2).2 >>= fun r => l r.1 r.2
  have e : Prod.fst <$> (opening F C test win >>= fun y => (B y.1).serve (hosting F C test win) y.2 >>= fun r =>
      closing F C test win r.1 r.2).serve functions (fun _ => none) = P fun f s => Prod.fst <$> (closing F C test win f s.1).serve functions s.2 := by
    rw [served_play, first, funext₂ fun x (u : _ × _) => host_eq F C test win x u.1 u.2]
    exact (then_assoc ..).trans (bind_congr fun k => map_then ..)
  have le {l l'} (h : ∀ g f s, fixed g (l f s) true ≤ fixed g (l' f s) true) :
      lazy Oracles.dist (P l) (fun _ => none) true ≤ lazy Oracles.dist (P l') (fun _ => none) true := lazy_of_fixed _ fun g =>
    twins_then (.refl _) g fun _ _ e => e ▸ twins_then (.refl _) g fun _ _ e => e ▸ twins_then (.refl _) g fun _ _ e => e ▸ h ..
  have run : (stack F C test win).run B = fun _ => aside (laws (laws Oracles.dist fun e => e.elim) (·.2.dist)) (opening F C test win >>=
      fun y => (B y.1).serve (hosting F C test win) y.2 >>= fun r => closing F C test win r.1 r.2) := funext fun ⟨⟩ => by
    unfold opening hosting closing; rfl
  rw [← composes, run, chance_eq, e, success_eq]
  let l (f) (s : G.σ) := Prod.fst <$> (closing F C test win f s.1).serve functions s.2
  have same (g f) (s : G.σ) : fixed g (l f s) true = fixed g (closes G win f s) true := last F C test win g f s.1 s.2
  show (lazy Oracles.dist (P (closes G win)) (fun _ => none) true).toReal = (lazy Oracles.dist (P l) (fun _ => none) true).toReal
  rw [le_antisymm (le fun g f s => (same g f s).ge) (le fun g f s => (same g f s).le)]
end Functions
theorem linked_eq : Functional := fun _ _ _ F C B => Functions.success_linked F C Opens Strong.beyond B
/-- The states agree, but for a longer record on the left. -/
def Beside (s t : Option Unit × Option Bool × Σ g, Seated F g) : Prop := s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Longer F s.2.2 t.2.2
/-- The players of two tests make the same calls, and the record of answered attempts is the longer one. -/
theorem playing_step (fin) (x s t) (h : Beside F s t) :
    Twins (Q := (StoreCall L kem.CT ⊕ Pairs) ⊕ Oracles) (R := Two (Tamper.Named StoreCall.Ans Pairs) Oracles.Ans)
      (fun a b : Reply F x × Option Unit × Option Bool × Σ g, Seated F g => a.1 = b.1 ∧ Beside F a.2 b.2)
      ((playing F C fin false fun _ _ _ _ _ => True).host x s) ((playing F C fin false test).host x t) := by
  have inner (x) (s t) (h : Longer F s t) : Twins (Q := StoreCall L kem.CT ⊕ Oracles) (R := Two StoreCall.Ans Oracles.Ans)
      (fun a b : Moves F x × Σ g, Seated F g => a.1 = b.1 ∧ Longer F a.2 b.2)
      ((recording F C fin fun _ _ _ _ _ => True).host x s) ((recording F C fin test).host x t) := by
    obtain ⟨g, y, p, l, l', rfl, rfl, sub⟩ := h
    have one (x : Move (scheme (F.naming g))) : Twins (fun a b => a.1 = b.1 ∧ Longer F ⟨g, a.2⟩ ⟨g, b.2⟩)
        ((fun r => (r.1, y, r.2, entries (F.naming g) (fun _ _ _ _ _ => True) y.2.1 p.core x r.1 ++ l')) <$>
          (players (F.naming g) C fun _ _ => pure ()).host x p)
        ((fun r => (r.1, y, r.2, entries (F.naming g) test y.2.1 p.core x r.1 ++ l)) <$>
          (players (F.naming g) C fun _ _ => pure ()).host x p) :=
      Twins.maps _ fun r => ⟨rfl, g, y, r.2, _, _, rfl, rfl, List.append_subset.2
        ⟨fun _ m => List.mem_append_left _ (entries_sub _ test _ _ _ _ m), fun _ m => List.mem_append_right _ (sub m)⟩⟩
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    exacts [(one (.oracle z)).map fun _ _ => id, (one (.step i n x)).map fun _ _ => id, (one (.corrupt i)).map fun _ _ => id, x.elim]
  obtain ⟨a, b, s⟩ := s; obtain ⟨_, _, t⟩ := t; obtain ⟨rfl, rfl, h⟩ := h
  rcases x with (x | d) | c
  · simp only [playing, IdealKeygen.drawn, Tamper.late]
    split_ifs
    · exact (((inner x s t h).via _).map (P' := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ Longer F u.2.2 v.2.2)
        fun _ _ e => ⟨e.1, rfl, e.2⟩).map fun _ _ e => ⟨e.1, rfl, e.2⟩
    all_goals exact .ret ⟨rfl, rfl, rfl, h⟩
  · obtain ⟨g, y, p, l, l', rfl, rfl, sub⟩ := h
    simp only [playing, IdealKeygen.drawn, Tamper.late]
    split_ifs
    any_goals exact .ret ⟨trivial, rfl, rfl, g, y, p, l, l', rfl, rfl, sub⟩
    exact .ask _ fun _ => .ret ⟨trivial, rfl, rfl, _, _, _, _, _, rfl, rfl, List.Subset.refl _⟩
  · obtain ⟨g, y, p, l, l', rfl, rfl, sub⟩ := h
    cases a
    · exact .ret ⟨rfl, rfl, rfl, g, y, p, l, l', rfl, rfl, sub⟩
    · exact .draw _ fun κ => .ret ⟨rfl, rfl, rfl, g, _, p, l, l', rfl, rfl, sub⟩
/-- The state of the run, and its answers and end with this type. -/
abbrev Held := Functions.Stacked F × Memo L kem.CT
def answers (x : AfterKeygen.Call F) (s : Held F) : Prog Oracles Oracles.Ans (Reply F x × Held F) := (linked F C test).answer x s
def ends (s : Held F) := (linked F C test).ended s
/-- The states of two runs agree, but for a longer record on the left. -/
def Along (s t : Held F) : Prop := Beside F s.1.1.1 t.1.1.1 ∧ s.1.1.2 = t.1.1.2 ∧ s.1.2 = t.1.2 ∧ s.2 = t.2
theorem along_step (x s t) : Along F s t → Twins (fun a b => a.1 = b.1 ∧ Along F a.2 b.2)
    (answers F C Tamper.Release.Answered x s) (answers F C test x t) := by
  obtain ⟨⟨⟨s, p⟩, v⟩, U⟩ := s; obtain ⟨⟨⟨t, _⟩, _⟩, _⟩ := t
  rintro ⟨h, rfl, rfl, rfl⟩
  have a := (playing_step F C test (fun g => verdict (F.naming g) (Apart (F.naming g))) x s t h).serve
    ((picking F C Bool).inner _) p
  have b := (a.map (f := fun r => (r.1.1, r.1.2, r.2)) (g := fun r => (r.1.1, r.1.2, r.2))
    (P' := fun a b => a.1 = b.1 ∧ Beside F a.2.1 b.2.1 ∧ a.2.2 = b.2.2)
    fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩).serve ((toPrf F C 6).inner _) v
  have c := (b.map (f := fun r => (r.1.1, r.1.2, r.2)) (g := fun r => (r.1.1, r.1.2, r.2))
    (P' := fun a b => a.1 = b.1 ∧ Beside F a.2.1.1 b.2.1.1 ∧
      a.2.1.2 = b.2.1.2 ∧ a.2.2 = b.2.2) fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2, e.2⟩).serve functions U
  exact c.map fun _ _ e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2, e.2⟩
theorem along_ends (s t) : Along F s t → ends F C Tamper.Release.Answered s = none ∧ ends F C test t = none ∨
    ∃ F' w l l', l ⊆ l' ∧ ends F C Tamper.Release.Answered s = some ⟨F', w, l'⟩ ∧ ends F C test t = some ⟨F', w, l⟩ := by
  obtain ⟨⟨⟨⟨a, b, s⟩, p⟩, v⟩, U⟩ := s; obtain ⟨⟨⟨⟨_, _, t⟩, _⟩, _⟩, _⟩ := t
  rintro ⟨⟨rfl, rfl, g, y, q, l, l', rfl, rfl, sub⟩, rfl, rfl, rfl⟩
  simp only [ends, linked]
  split_ifs
  exacts [.inr ⟨_, _, _, _, sub, rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
theorem idealAnswered : IdealAnswered := fun _ _ _ F C A test =>
  longer_le (G := linked F C Tamper.Release.Answered) (G' := linked F C test) (fun s t => Along F s t)
    (fun _ _ _ => ⟨rfl, ⟨rfl, rfl, _, _, _, _, _, rfl, rfl, List.Subset.refl _⟩, rfl, rfl, rfl⟩) (along_step F C test) (fun s t h _ _ _ e => by
    obtain ⟨u, -⟩ | ⟨_, _, l, _, sub, u, v⟩ := along_ends F C test s t h <;> cases u.symm.trans e
    exact ⟨l, sub, v⟩) A
end Graupel.Reshare.Strong.Generated
