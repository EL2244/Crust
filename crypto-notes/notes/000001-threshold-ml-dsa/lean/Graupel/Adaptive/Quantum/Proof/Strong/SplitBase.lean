import Graupel.Adaptive.Quantum.Proof.Strong.Outer
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # The adaptive game with its record, the first layers and the reduction to MSIS at a fixed table -/
noncomputable section
namespace Graupel.Adaptive.Strong.Split
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg Nothing Layer via_self)
open Graupel.Falls.Mirror (first)
open Graupel.OneMore (dealAt marked High)
open Graupel.OneMore.Up (boxed Fine yields_marked yields_mapM yields_accepts deal_at via_marked pure_out)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Sign.Table (fromTable lazy_fromTable)
open Graupel.Proof.Text (map_then then_map then_assoc map_twice via_twice)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type} (g : (z : Query) → z.Ans)

/-! ## Runs -/
abbrev up (z : Oracle) : Prog Query Query.Ans z.Ans := call (R := Query.Ans) (.inl z)
/-- The dealer for a given seed of the matrix, and the first state. -/
def dealt (ρ : Key) : Prog Query Query.Ans (Table × (Party → State E)) := (dealAt F T N ρ).via up
def begun (d : Table × (Party → State E)) : Config (scheme F T N) := ⟨⟨d.1, []⟩, fun i => (d.2 i, []), ()⟩
theorem fixed_play {σ : Type} (s : Config (scheme F T N) → σ) (h : (x : Move (scheme F T N)) → σ → Prog Query Query.Ans (x.Reply × σ))
    (l : α → σ → Prog Query Query.Ans Bool) (B : Plays F T N α) :
    fixed g (play (first F T N s) h l B) true = avg (unif Key) fun ρ => avg (fixed g (dealt F T N ρ)) fun d =>
      avg (fixed g ((B (d.1, fun _ => none)).serve h (s (begun F T N d)))) fun r => fixed g (l r.1 r.2) true := by
  have e : play (first F T N s) h l B = sample (unif Key) >>= fun ρ => dealt F T N ρ >>= fun d =>
      (B (d.1, fun _ => none)).serve h (s (begun F T N d)) >>= fun r => l r.1 r.2 := by
    simp only [play, first, scheme, deal_at, map_then, Hop.via_bind, Common.via_sample, then_assoc]; rfl
  rw [e]
  refine (bind_true ..).trans (congrArg _ (funext fun ρ => ?_))
  refine (congrArg (· true) (fixed_bind g (dealt F T N ρ) _)).trans ((bind_true ..).trans (congrArg _ (funext fun d => ?_)))
  exact (congrArg (· true) (fixed_bind ..)).trans (bind_true ..)
/-- The record changes nothing in the rest of the state. -/
theorem unrecorded (p : Prog (Move (scheme F T N)) (Moves F T N) α) (s : Config (scheme F T N)) (l) :
    p.serve (model F T N).answer s = (fun r => (r.1, r.2.1)) <$> p.serve (answer F T N) (s, l) :=
  (Out.serve_onto (H := answer F T N) (h := (model F T N).answer) Prod.fst (fun _ _ => (map_twice ..).trans (id_map _)) p (s, l)).symm
theorem dealt_facts (ρ) : ∀ d ∈ (fixed g (dealt F T N ρ)).support, d.1.A = g (.inl (.expandA ρ)) ∧ Traced g (begun F T N d, []) := fun d m => by
  have start (D : Graupel.Control.Dealt) : Traced g (begun F T N (D.table, D.state E T N), []) := by
    have := Graupel.Control.Trace.Whole.start (g := Control.oraOf g) (F := Control.keyed F (Control.prfOf g)) (T := T) (N := N) (C := ∅) D
    rw [Graupel.Control.Dealt.start, Finset.toList_empty] at this
    exact this
  simp only [dealt, dealAt, Hop.via_bind, Common.via_sample, Hop.via_pure, via_call] at m
  simp only [sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  exact ⟨rfl, start ⟨_, _, _, _⟩⟩
/-- The log keeps the table, and its notes are those of the outputs. -/
def Kept (t : Table) (c : Config (scheme F T N)) : Prop :=
  c.log.pub = t ∧ ∀ i r x o k, Event.step (S := scheme F T N) i r x o k ∈ c.log.events → k = notes o
theorem kept_step (t) (x : Move (scheme F T N)) (s : Config (scheme F T N) × List Mark) (h : Kept F T N t s.1) :
    ∀ r ∈ (fixed g (answer F T N x s)).support, Kept F T N t r.2.1 := by
  refine Core.support_fixed g (Leaves.map _ ?_)
  rcases x with z | ⟨i, k, x⟩ | i | ⟨_, x⟩
  · exact fun _ => h
  · rw [Model.answer]; split_ifs
    swap; · exact h
    refine fun c => Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    refine Leaves.bind (P := fun r : ((Output × List (Threshold.Note types)) × _) × _ => r.1.1.2 = notes r.1.1.1)
      (Release.serve_leaves (P := fun r : (Output × List (Threshold.Note types)) × _ => r.1.2 = notes r.1.1) _ (Release.via_leaves _ ?_) _) ?_
    · cases input (State.secrets (s.1.state i).1) x
      exacts [rfl, leaves_map _ fun _ => rfl]
    · rintro ⟨⟨y, u⟩, z⟩ e
      refine ⟨h.1, fun _ _ _ _ _ m => ?_⟩
      rcases List.mem_cons.1 m with v | m
      exacts [by cases v; exact e, h.2 _ _ _ _ _ m]
  · rw [Model.answer]; split_ifs
    exacts [⟨h.1, fun _ _ _ _ _ m => h.2 _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun)⟩, h]
  · exact x.elim
theorem Kept.origin {t c} (h : Kept F T N t c) {o} (p : (model F T N).Protects c.log true o) : o.key = t.pk := by
  rcases p.1 with e | ⟨_, -, i, -, run, aux, -, x, y, k, ev, m⟩
  · rw [show o = _ from e, ← h.1]
  · have none (o : Output) (k : PK) : Threshold.Note.key k ∉ notes o := by cases o <;> simp [notes]
    exact (none y _ (h.2 _ _ _ _ _ ev ▸ m)).elim
theorem run_facts {P : α → Prop} {p : Prog (Move (scheme F T N)) (Moves F T N) α} (h : Leaves P p) (ρ) (d) (hd : d ∈ (fixed g (dealt F T N ρ)).support) :
    ∀ r ∈ (fixed g (p.serve (answer F T N) (begun F T N d, []))).support, P r.1 ∧ Kept F T N d.1 r.2.1 ∧ Traced g r.2 := fun r hr =>
  have a := Key.serve_keeps g (J := fun s => Kept F T N d.1 s.1) (kept_step F T N g d.1) h (begun F T N d, []) ⟨rfl, nofun⟩ r hr
  ⟨a.1, a.2, Graupel.Control.More.sure_fixed (Traced.serve p _ (dealt_facts F T N g ρ d hd).2) r hr⟩

/-! ## A layer that ends by calls of the hash -/
def under : (x : Move (scheme F T N) ⊕ Empty) → Config (scheme F T N) × List Mark →
    Prog Query Query.Ans (Two (Moves F T N) Nothing x × Config (scheme F T N) × List Mark)
  | .inl x, s => answer F T N x s
theorem serve_aside (ν U) (p : Prog (Move (scheme F T N) ⊕ Empty) (Two (Moves F T N) Nothing) α) (s) :
    (Prod.fst <$> p.serve (keeps ν) U).serve (answer F T N) s = p.serve (under F T N) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    rcases x with x | e
    · exact congrArg (answer F T N x s >>= ·) (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem fixed_ending (last) (val : PK → α → β) (yields : ∀ {X : Type} (ev : Prog _ (Two (Moves F T N) Nothing) β → X) hash pk a,
      (∀ y, Yields ev (hash y) (hashOf g y)) → Yields ev (last hash pk a) (val pk a)) (A : Plays F T N α) (i s) :
    fixed g (((ending F T N last).run A i).serve (answer F T N) s) =
      (fixed g ((A i).serve (answer F T N) s)).map fun r => (val i.1.pk r.1, r.2) := by
  have pass (p : Prog (Move (scheme F T N)) (Moves F T N) α) (s) : (p.serve (ending F T N last).host i.1.pk).serve (under F T N) s =
      (fun r => ((r.1, i.1.pk), r.2)) <$> p.serve (answer F T N) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw p f ih => exact congrArg _ (funext fun b => ih b s)
    | ask x f ih =>
      refine Eq.trans ?_ (then_map _ (answer F T N x s) _).symm
      exact congrArg (answer F T N x s >>= ·) (funext fun r => ih r.1 r.2)
  refine (congrArg _ (serve_aside ..)).trans ?_
  refine (congrArg _ (Law.serve_bind ((A i).serve (ending F T N last).host i.1.pk) _ _)).trans ?_
  refine (congrArg (fun p => fixed g (p >>= _)) (pass (A i) s)).trans ((congrArg _ (map_then ..)).trans ((fixed_bind ..).trans ?_))
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (fun p => fixed g (Prog.serve (under F T N) p r.2)) (bind_pure ((ending F T N last).last r.1 i.1.pk)).symm).trans ?_
  exact yields (fun p => fixed g (p.serve (under F T N) r.2)) _ i.1.pk r.1 (fun _ _ => rfl) pure
theorem fixed_packed (n) (A : Plays F T N Many) (i s) : fixed g (((packing F T N n).run A i).serve (answer F T N) s) =
    (fixed g ((A i).serve (answer F T N) s)).map fun r => (boxed r.1 (OneMore.Up.marks (hashOf g) i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) :=
  fixed_ending F T N g _ (fun pk (a : Many) => boxed a (OneMore.Up.marks (hashOf g) pk a.2.1 (a.2.2.take n)))
    (fun _ _ pk a u => (yields_marked u n pk a).map (boxed a)) A i s

/-! ## The reduction to MSIS -/
variable (n : ℕ) (A : Plays F T N Many)
def played (ρ : Key) : Prog Query Query.Ans (Many × Config (scheme F T N)) :=
  dealt F T N ρ >>= fun d => (A (d.1, fun _ => none)).serve (model F T N).answer (begun F T N d)
def solving (r : Many × Config (scheme F T N)) (M : Mat) : Prog Query Query.Ans Bool :=
  (fun m => decide (OneMore.Up.Solves M (OneMore.Up.gap m))) <$> marked n ask r.2.log.pub.pk r.1
def solver : Prog Query Query.Ans Bool := sample (unif Key) >>= fun ρ => .ask (Sum.inl (Oracle.expandA ρ)) fun M =>
  played F T N A ρ >>= fun r => solving F T N n r M
def cellOf (a : Rho × Mat) : Tab Query.Ans := @update _ _ (fun a b => propDecidable (a = b)) (fun _ => none) (.inl (.expandA a.1)) (some a.2)
theorem planted_eq (a : Rho × Mat) : planted a = fun z => (fromTable (cellOf a) z).via fun z => id <$> call (Sum.inr z) := by
  funext z
  by_cases h : z = .inl (.expandA a.1)
  · subst h; simp only [planted, fromTable, cellOf, update_self, if_true]; rfl
  · rw [fromTable, show cellOf a z = none from @update_of_ne _ _ (_) _ _ h _ _]
    rcases z with (_ | ρ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    case inl.expandA => rw [planted, if_neg fun e => h (by rw [e])]; rfl
    all_goals rfl
theorem msis_body (a : Rho × Mat) : ((toMsis F T N n).first a >>= fun y => (A y.1).serve (toMsis F T N n).host y.2 >>= fun r =>
    (toMsis F T N n).last r.1 r.2) = (played F T N A a.1 >>= fun r =>
      (fun m => (OneMore.Up.gap m, -a.2.app (OneMore.Up.gap m))) <$> marked n ask r.2.log.pub.pk r.1).via (planted a) := by
  simp only [played, dealt, Hop.via_bind, Hop.via_serve, Hop.via_map, via_marked, toMsis, then_assoc, via_twice, via_call]
  refine (map_then ..).trans (congrArg _ (funext fun d => ?_))
  exact (congrArg (· >>= _) (Key.serve_carry (fun a x s => ((model F T N).answer x s).via (planted a)) a _ _)).trans (map_then ..)
theorem msis_eq : World.rom.msis65 ((toMsis F T N n).run A) = (lazy Query.law (solver F T N n A) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  refine (Reprogram.unif_prod _).trans (congrArg _ (funext fun ρ => ?_))
  refine Eq.trans ?_ (lazy_ask_none _ rfl).symm
  refine congrArg _ (funext fun M => ?_)
  refine (congrArg (lazy _ · _) (pure_out ((toMsis F T N n).run A (ρ, M)) fun y => (y.1, y.2) ≠ 0 ∧
    M.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554)).trans ?_
  refine (lazy_map ..).trans ((congrArg (fun p => (lazy _ (aside Query.law p) _).map _) (msis_body F T N n A (ρ, M))).trans ?_)
  rw [planted_eq, ← via_twice]
  erw [Out.lazy_side]
  refine (congrArg (PMF.map _) (Moment.tables.1 Query (Bytes ⊕ Query) _ Query.Ans (Two (fun _ => Out) Query.Ans) Query.law
    (laws (fun _ => unif Out) Query.law) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)).trans ?_
  rw [lazy_fromTable, ← lazy_map]
  simp only [Option.or_none, then_map, map_twice]
  rfl
/-- The solver at a fixed table, on the run with the record. -/
theorem fixed_solver : fixed g (solver F T N n A) true = avg (unif Key) fun ρ => avg (fixed g (dealt F T N ρ)) fun d =>
    avg (fixed g ((A (d.1, fun _ => none)).serve (answer F T N) (begun F T N d, []))) fun r => PMF.pure (decide (OneMore.Up.Solves (g (.inl (.expandA ρ)))
      (OneMore.Up.gap (OneMore.Up.marks (hashOf g) r.2.1.log.pub.pk r.1.2.1 (r.1.2.2.take n))))) true := by
  refine (bind_true ..).trans (congrArg _ (funext fun ρ => ?_))
  show fixed g (played F T N A ρ >>= fun r => solving F T N n r (g (.inl (.expandA ρ)))) true = _
  rw [played, then_assoc, fixed_bind, bind_true]
  refine congrArg _ (funext fun d => ?_)
  rw [unrecorded F T N _ _ [], map_then, fixed_bind, bind_true]
  exact congrArg _ (funext fun r => congrArg (· true) ((yields_marked (δ := Bool) (ev := fixed g) (v := hashOf g) (hash := ask)
    (fun _ _ => rfl) n r.2.1.log.pub.pk r.1).map _).fixed)
end Graupel.Adaptive.Strong.Split
