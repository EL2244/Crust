import Graupel.Proof.Release.Outer
import Graupel.Turns.Crew.Proof.FollowBase
import Graupel.Turns.Crew.Proof.FollowJoin
import Graupel.Turns.Keys.Proof.FormZero.FollowStages
/-! # After key generation, form 0 by turns: Graupel's game around the wrapper, as one game with stages -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew hiding Primitives placed late wrapping wrapped random advCollision
open Graupel.Turns.Crew.Follow hiding lowGame rightFirst rightLast around under_route random_eq collision_eq win_eq hit_eq
open Graupel.Tamper (Change play_abs)
open Graupel.Tamper.Release (Opens)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_then pure_then)
open scoped ENNReal
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) {α β Q Q' σ : Type} {R : Q → Type}
  {R' : Q' → Type}

/-! ## Graupel's game with stages -/
abbrev below := graupel F.toPrimitives (Z.f + 1) Z.N C
abbrev Ground := Dealt.Held (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) (List (HashInput E)) Release.Entry
abbrev lowNote := Tamper.Release.entries F.toPrimitives (Z.f + 1) Z.N Opens
/-- Its host on random functions, which lists the inputs of the hash. -/
abbrev hashing (ora : (z : Oracle) → Prog Q R z.Ans) (hidden : (c : PrfCall) → Prog Q R c.Ans) :=
  Graupel.hosting F.toPrimitives (Z.f + 1) Z.N ora (Graupel.listing F.toPrimitives C ora hidden)
theorem hashing_via (ora : (z : Oracle) → Prog Q R z.Ans) (hidden) (f : (x : Q) → Prog Q' R' (R x)) (x s) :
    (hashing F Z C ora hidden x s).via f = hashing F Z C (fun z => (ora z).via f) (fun c => (hidden c).via f) x s := by
  refine (Out.hosting_via ..).trans ?_
  simp only [Out.listing_via]
theorem low_begun (ora : (z : Oracle) → Prog Q R z.Ans) (u : σ) : (below F Z C).begun (N := β) C ora u =
    (fun y => ((below F Z C).hide (y.1.table, fun i => if i ∈ C then some (y.2 i) else none), some (), none,
      (y.1, ⟨⟨y.1.table, C.toList.map .corrupt⟩, y.2, ()⟩, u), [])) <$> (Tamper.dealer F.toPrimitives (Z.f + 1) Z.N).via ora := by
  simp only [Dealt.begun, Dealt.opening, graupel, Hop.via_map, map_twice]
theorem begun_via (ora : (z : Oracle) → Prog Q R z.Ans) (u : σ) (f : (x : Q) → Prog Q' R' (R x)) :
    ((below F Z C).begun (N := β) C ora u).via f = (below F Z C).begun C (fun z => (ora z).via f) u :=
  (Hop.via_map ..).trans (congrArg _ (via_twice ..))
theorem hosted_via (h) (f : (x : Q) → Prog Q' R' (R x)) (x) (s : Staged (Dealt.Held _ σ _)) :
    ((below F Z C).hosted o h (lowNote F Z) (fun _ u => u) x s).via f =
      (below F Z C).hosted o (fun x s => (h x s).via f) (lowNote F Z) (fun _ u => u) x s :=
  (staged_via ..).trans (congrArg (staged _ _ · _ _ _ x s) (funext fun _ => funext fun _ => Hop.via_map ..))
/-- A run of this game with any host and last step. -/
def lowRun (ora : (z : Oracle) → Prog Q R z.Ans) (u : σ) (h) (lost : β) (l : α → Dealt.Held _ σ _ → Prog Q R β) :=
  Hop.play ((below F Z C).begun C ora u) ((below F Z C).hosted o h (lowNote F Z) fun _ u => u) (ended lost l)
theorem lowRun_via (ora : (z : Oracle) → Prog Q R z.Ans) (u : σ) (h) (lost : β) (l : α → _) (f : (x : Q) → Prog Q' R' (R x)) (B) :
    (lowRun F Z o C ora u h lost l B).via f =
      lowRun F Z o C (fun z => (ora z).via f) u (fun x s => (h x s).via f) lost (fun a s => (l a s).via f) B :=
  (via_play ..).trans (play_congr (begun_via ..) (funext fun x => funext fun s => hosted_via F Z o C h f x s)
    (funext fun a => funext fun s => ended_via f a s) B)
def lowGame (l : β → Ground F Z → Prog Cell Cell.Ans Bool) : Game (Given E) (Reply o (Graupel.Moves F.toPrimitives (Z.f + 1) Z.N) Change) β :=
  .on Cell.dist ((below F Z C).begun C Out.cell []) ((below F Z C).hosted o (hashing F Z C Out.cell Out.tabled) (lowNote F Z) fun _ u => u)
    (ended false l)
def judge (ora : (z : Oracle) → Prog Q R z.Ans) (f : Forgery Graupel.types) (s : Dealt.Held _ σ _) :=
  Release.Up.judge F.toPrimitives (Z.f + 1) Z.N ora f (s.1.2, s.2)
theorem random_eq (B) : (prf F.toPrimitives false).chance (fun _ => (toPrf F Z o C).run B ()) =
    (lowGame F Z o C (judge F Z Out.cell)).chance B := by
  have run : (toPrf F Z o C).run B () = aside Oracle.dist (lowRun F Z o C (fun z => call (Sum.inr z)) ()
      (Graupel.hosting F.toPrimitives (Z.f + 1) Z.N (fun z => call (Sum.inr z)) fun p x u => (·, u) <$> Out.route F.toPrimitives C
        (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) p x) false (judge F Z fun z => call (Sum.inr z)) B) :=
    congrArg (Layer.run · B ()) (Dealt.playing_eq ..)
  refine Eq.trans ?_ (chance_on ..).symm
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, run, Out.lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, lowRun_via]
  refine congrArg (fun p => (lazy Cell.dist p (fun _ => none) true).toReal) ?_
  refine play_abs (fun s : Staged (Ground F Z) => (s.1, s.2.1, (s.2.2.1.1, s.2.2.1.2.1, ()), s.2.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) B
  · symm; exact map_twice ..
  · refine staged_onto (fun s : Ground F Z => ((s.1.1, s.1.2.1, ()), s.2)) ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) x s
    rintro x ⟨⟨k, g, l⟩, n⟩
    have e : (fun r => (r.1, r.2.1, ())) <$> hashing F Z C Out.cell Out.tabled x (g, l) = Graupel.hosting F.toPrimitives (Z.f + 1) Z.N Out.cell
        (fun p x (u : Unit) => (·, u) <$> Out.route F.toPrimitives C Out.cell Out.tabled p x) x (g, ()) := by
      rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
      · exact map_twice ..
      · rw [hashing, Out.hosting_step, Out.hosting_step]
        split_ifs
        · rw [← Out.serve_onto (H := Graupel.listing F.toPrimitives C Out.cell Out.tabled (g.state i : State E).secrets) (fun _ => ()) ?_ _ l,
            map_twice]
          · exact map_twice ..
          rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
        · rfl
      · rfl
      · exact x.elim
    rw [Dealt.kept, Dealt.kept, Out.hosting_via, map_twice]
    refine (congrArg _ (Eq.trans ?_ e.symm)).trans (map_twice ..)
    congr 1
    funext p x u
    refine (Hop.via_map ..).trans (congrArg _ ?_)
    cases x
    exacts [rfl, rfl, by simp only [Out.route, Out.keyed_via]; rfl]
  · obtain ⟨t, _ | b, s⟩ := s
    exacts [rfl, congrArg ((if b then · else false) <$> ·) ((Release.Up.judge_via ..).trans rfl)]
theorem collision_eq (B) : collision F.toPrimitives ((random F Z o C).run B ()) =
    (lowGame F Z o C fun a _ => pure (hit F a)).chance B := by
  have run : (random F Z o C).run B () = aside Cell.dist (lowRun F Z o C (fun z => call (Sum.inr (Sum.inl z))) []
      (hashing F Z C (fun z => call (Sum.inr (Sum.inl z))) fun c => call (Sum.inr (Sum.inr c))) none (fun a _ => pure a) B) :=
    congrArg (Layer.run · B ()) (Dealt.playing_eq ..)
  refine Eq.trans ?_ (chance_on ..).symm
  rw [collision, odds, fixed_map, run, fixed_aside, ← lazy_map, raise, lowRun_via]
  simp only [hashing_via]
  refine congrArg (fun p => (lazy Cell.dist p (fun _ => none) true).toReal) ((play_map ..).symm.trans
    (play_congr rfl rfl (funext fun a => funext fun s => ?_) _))
  obtain ⟨t, _ | _ | _, s⟩ := s <;> exact congrArg Prog.ret (by simp [hit])

/-! ## The wrapper over this game -/
abbrev Upper := (Conf F Z × Crew.Side E) × Bool × List Mask
/-- The wrapper's code for moves, and Graupel's game below it, with no stages. -/
def upper : (x : Move (Crew.scheme F Z)) → Upper F Z → Crew.Below F Z (x.Reply × Upper F Z) :=
  (listing F Z C (α := Unit) fun _ _ => pure ()).host
abbrev ground := beside ownCell (Dealt.kept (hashing F Z C oraCell prfCell) (lowNote F Z))
/-- The wrapper's state after the change. -/
def turned (d : Change) (s : Upper F Z) : Upper F Z :=
  let g : Conf F Z := ⟨{ s.1.1.log with pub := d.table s.1.1.log.pub }, fun i =>
    { d with whole := false, shares := 0 }.state F.toPrimitives (Z.f + 1) Z.N C 0 i (s.1.1.state i), ()⟩
  let l := s.2.2.filter fun q => decide (Hits F C g.state q)
  ((g, { s.1.2 with touched := l.map fun q => (q.session, q.attempt) }), true, l)
/-- Both, with the stages around them. -/
abbrev joint := staged Move.isOracle (dealt F Z C).refusal (Law.nest (upper F Z C) (ground F Z C)) (fun k s => Dealt.law o k s.2)
  (fun k s => (((below F Z C).put k s.2).1, (((dealt F Z C).filled ((below F Z C).put k s.2).1 s.1.1.1, s.1.1.2), s.1.2), ((below F Z C).put k s.2).2))
  fun d s => (((below F Z C).moved (fun _ u => u) d s.2).1, turned F Z C d s.1, ((below F Z C).moved (fun _ u => u) d s.2).2)
abbrev stagedLow := beside ownCell ((below F Z C).hosted o (hashing F Z C oraCell prfCell) (lowNote F Z) fun _ u => u)
variable (last : α → Conf F Z × Crew.Side E → Crew.Below F Z β) (l : β → Ground F Z → Here Bool)
def rightLast (a : α) (s : (Stage × Upper F Z) × Staged (Ground F Z)) : Here Bool :=
  ((wrapping F Z o C last).last a s.1).serve (stagedLow F Z o C) s.2 >>= fun r => ended false l r.1 r.2
def rightRun (A : Player o (Crew.scheme F Z) Change α) : Here Bool :=
  Hop.play ((fun y => (y.1, (.choosing, copyStart F Z C y.1, false, []), y.2)) <$> (below F Z C).begun C oraCell [])
    (Law.nest (wrapping F Z o C last).host (stagedLow F Z o C)) (rightLast F Z o C last l) A
theorem around (l : β → Ground F Z → Prog Cell Cell.Ans Bool) (A) : (lowGame F Z o C l).chance ((wrapping F Z o C last).run A) =
    (lazy Cells.dist (rightRun F Z o C last (fun a s => (l a s).via up) A) (fun _ => none) true).toReal := by
  have under : (fun y t => (Hop.under Private.Ans ((below F Z C).hosted o (hashing F Z C Out.cell Out.tabled) (lowNote F Z) fun _ u => u)
      y t).via Follow.route) = stagedLow F Z o C := by
    funext y t
    rcases y with m | z
    · refine (second_route _).trans ((hosted_via ..).trans ?_)
      simp only [hashing_via]
      rfl
    · rfl
  refine (comp_on ..).trans ((chance_on ..).trans (congrArg (fun p : PMF Bool => (p true).toReal) ((route_keeps _).symm.trans
    (congrArg (lazy Cells.dist · fun _ => none) ((via_play ..).trans ?_)))))
  refine play_congr ?_ (funext fun x => funext fun s => ?_) (funext fun a => funext fun s => ?_) A
  · exact (Hop.via_bind ..).trans ((congrArg (· >>= _) ((second_route _).trans (begun_via ..))).trans rfl)
  · exact (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) under)))
  · refine (Hop.via_bind ..).trans (congrArg₂ _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) under)) ?_)
    funext r
    exact (second_route _).trans (ended_via ..)
theorem calm_answer (z s u) : Only Calm (Crew.answer (F := F) (Z := Z) C z s u) := by
  have valued {γ : Type} (p) (c : Crew.Code E γ) : Only Calm (valued (F := F) (Z := Z) C p c) := (only_true c).via fun x _ => by
    rcases x with (z | x | ⟨j, x⟩) | (q | ⟨j, x⟩)
    · exact calm_ask z
    · trivial
    · refine Only.ite trivial ?_
      cases x <;> first | exact calm_read _ | trivial
    · exact calm_read _
    · exact Only.ite trivial (calm_read _)
  rcases z with z | q
  · exact (calm_ask z).map
  refine Only.ite ((valued ..).bind fun _ => Only.ite ((calm_read _).bind fun _ => ?_) (calm_read _).map) (calm_read _).map
  dsimp only
  split_ifs
  exacts [(calm_ask _).map.bind fun _ => trivial, trivial]
theorem calm_upper (z s) : Only Calm (upper F Z C (.oracle z) s) := by
  obtain ⟨c, b, l⟩ := s
  have rest : Only Calm ((fun r => (r.1, r.2, b, l)) <$> ((Crew.toGraupel F Z C).host (.oracle z) c).via
      fun | .inl y => call (Sum.inl y) | .inr z => moved Crew.read l z) := by
    refine Only.map (Only.via (P := Calm) (calm_answer F Z C ..).map ?_)
    rintro (y | _ | _ | ⟨x, a⟩) h
    exacts [only_call h, calm_read _, calm_read _, by simp only [moved]; cases l.find? _ <;> exact calm_read _]
  rcases z with z | q <;> cases b <;> first | exact rest | exact (calm_read _).map
/-- The last step and the verdict, with no stages. -/
def ending (a : α) (s : Upper F Z × Ground F Z) : Here Bool := (last a s.1.1).serve (ground F Z C) s.2 >>= fun r => l r.1 r.2
theorem joint_le (g) (A) : avg (fixed g ((Tamper.dealer F.toPrimitives (Z.f + 1) Z.N).via oraCell)) (fun y =>
      let v := (below F Z C).hide (y.1.table, fun i => if i ∈ C then some (y.2 i) else none)
      val (fun x s => fixed g (joint F Z o C x s)) (worth fun a s => fixed g (ending F Z C last l a s) true) (A v)
        (some (), none, (copyStart F Z C v, false, []), (y.1, ⟨⟨y.1.table, C.toList.map .corrupt⟩, y.2, ()⟩, []), [])) ≤
    fixed g (rightRun F Z o C last l A) true := by
  rw [rightRun, Hop.play, low_begun, map_twice, map_then, fixed_bind, bind_true]
  refine avg_le_avg fun y _ => le_of_le_of_eq ?_ (fixed_run ..).symm
  refine val_along parted InOrder staged_order (fun x s u => ?_) ?_ _ (some (), none, _, _) fun _ => rfl
  · refine through_staged (own := ownCell) (h := Dealt.kept (hashing F Z C oraCell prfCell) (lowNote F Z)) (listing F Z C last)
      (fill := fun b s => (((dealt F Z C).filled b s.1.1, s.1.2), s.2)) (change := turned F Z C) ?_ ?_ x s u
    · rintro (_ | _) <;> rfl
    rintro (z | _ | _ | _) s h <;> try cases h
    refine (calm_upper F Z C z s).mono ?_
    rintro _ h (_ | _ | _ | _) rfl <;> first | rfl | exact h.elim
  · rintro a ⟨t, _ | _ | _, s⟩ u
    · exact zero_le
    · exact zero_le
    cases t
    swap; · cases u rfl
    refine le_of_eq (congrArg (fixed g · true) (Eq.symm ?_))
    refine (congrArg (· >>= fun r => ended false l r.1 r.2) (serve_lifted (p := last a s.1.1) (t := none) (b := some true) ?_
      ((only_true _).mono fun _ _ _ _ => .inl ⟨rfl, rfl⟩) s.2)).trans ((map_then ..).trans ?_)
    exacts [by rintro (_ | _) <;> rfl, bind_congr fun r => id_map _]
end Graupel.Turns.Keys.FormZero.Wrap
